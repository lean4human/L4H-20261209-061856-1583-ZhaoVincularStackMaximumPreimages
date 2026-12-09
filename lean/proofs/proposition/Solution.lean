-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S1.Words.Patterns.ZhaoVincularPreimageRefutations


open D5.S1.Words.Patterns.ZhaoVincularPreimageRefutations

private theorem zhaoPush_agrees (x : ℕ) (stack : List ℕ) :
    zhaoPush1Dash23 x stack = Push false x stack := by
  induction stack with
  | nil => rfl
  | cons top rest ih =>
    have h' : zhaoContains1Dash23 (x :: top :: rest) =
        Contains false (x :: top :: rest) := rfl
    simp only [zhaoPush1Dash23, Push, h', ih]

private theorem zhaoProcess_agrees (input stack : List ℕ) :
    zhaoProcess1Dash23 input stack = Process false input stack := by
  induction input generalizing stack with
  | nil => rfl
  | cons x rest ih =>
    simp only [zhaoProcess1Dash23, Process, zhaoPush_agrees, ih]

private theorem zhaoFibre_agrees (n : ℕ) (output : List ℕ) :
    zhaoFibre1Dash23 n output = Fibre false n output := by
  simp only [zhaoFibre1Dash23, zhaoStack1Dash23, Fibre, SC, Sn, zhaoProcess_agrees]

/-- On the entries 1 through n, this is the paper's value complement.
Fixing entries above n+1 extends the map to an involution on naturals. -/
private def zhaoComplement (n x : ℕ) : ℕ :=
  if x ≤ n + 1 then n + 1 - x else x

private theorem zhaoComplement_involutive (n : ℕ) :
    Function.Involutive (zhaoComplement n) := by
  intro x
  by_cases h : x ≤ n + 1
  · have hb : n + 1 - x ≤ n + 1 := by omega
    simp only [zhaoComplement, ite_eq_left h, ite_eq_left hb]
    omega
  · simp [zhaoComplement, h]

private theorem zhaoComplement_twice (n : ℕ) (word : List ℕ) :
    (word.map (zhaoComplement n)).map (zhaoComplement n) = word := by
  have h : zhaoComplement n ∘ zhaoComplement n = id :=
    funext (zhaoComplement_involutive n)
  rw [List.map_map, h, List.map_id]

private theorem zhaoComplement_reverses {n x y : ℕ} (hx : x ≤ n + 1) (hy : y ≤ n + 1) :
    zhaoComplement n x < zhaoComplement n y ↔ y < x := by
  simp only [zhaoComplement, ite_eq_left hx, ite_eq_left hy]
  omega

private theorem zhaoContains_iff (descending : Bool) (word : List ℕ) :
    Contains descending word ↔
      ∃ i j : ℕ, i < j ∧ j + 1 < word.length ∧
        if descending then word[i]! > word[j]! ∧ word[j]! > word[j + 1]!
        else word[i]! < word[j]! ∧ word[j]! < word[j + 1]! := by
  constructor
  · rintro ⟨i, j, hij, hj, horder⟩
    exact ⟨i.val, j.val, hij, hj, horder⟩
  · rintro ⟨i, j, hij, hj, horder⟩
    exact ⟨⟨i, by omega⟩, ⟨j, by omega⟩, hij, hj, horder⟩

private theorem zhaoContains_complement (n : ℕ) (descending : Bool) (word : List ℕ)
    (hword : ∀ x ∈ word, x ≤ n + 1) :
    Contains (!descending) (word.map (zhaoComplement n)) ↔ Contains descending word := by
  simp only [zhaoContains_iff, List.length_map]
  refine exists_congr (fun i => exists_congr (fun j => ?_))
  refine and_congr_right (fun hij => and_congr_right (fun hj => ?_))
  have hi : i < word.length := by omega
  have hj' : j < word.length := by omega
  have hmi : i < (word.map (zhaoComplement n)).length := by simpa using hi
  have hmj : j < (word.map (zhaoComplement n)).length := by simpa using hj'
  have hmk : j + 1 < (word.map (zhaoComplement n)).length := by simpa using hj
  have bi := hword _ (List.getElem_mem hi)
  have bj := hword _ (List.getElem_mem hj')
  have bk := hword _ (List.getElem_mem hj)
  let complemented := word.map (zhaoComplement n)
  rw [getElem!_pos complemented i hmi, getElem!_pos complemented j hmj,
    getElem!_pos complemented (j + 1) hmk, getElem!_pos word i hi,
    getElem!_pos word j hj', getElem!_pos word (j + 1) hj]
  dsimp only [complemented]
  simp only [List.getElem_map]
  cases descending
  · change (_ < _ ∧ _ < _) ↔ (_ < _ ∧ _ < _)
    rw [zhaoComplement_reverses bj bi, zhaoComplement_reverses bk bj]
  · change (_ < _ ∧ _ < _) ↔ (_ < _ ∧ _ < _)
    rw [zhaoComplement_reverses bi bj, zhaoComplement_reverses bj bk]

private theorem zhaoPush_complement (n : ℕ) (descending : Bool) (x : ℕ) (stack : List ℕ)
    (hx : x ≤ n + 1) (hstack : ∀ y ∈ stack, y ≤ n + 1) :
    (∀ y ∈ (Push descending x stack).2, y ≤ n + 1) ∧
    Push (!descending) (zhaoComplement n x) (stack.map (zhaoComplement n)) =
      ((Push descending x stack).1.map (zhaoComplement n),
        (Push descending x stack).2.map (zhaoComplement n)) := by
  induction stack with
  | nil => simp [Push, hx]
  | cons top rest ih =>
    have hrest : ∀ y ∈ rest, y ≤ n + 1 :=
      fun y hy => hstack y (List.mem_cons_of_mem _ hy)
    have hnew : ∀ y ∈ x :: top :: rest, y ≤ n + 1 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hstack y hy
    have hc := zhaoContains_complement n descending (x :: top :: rest) hnew
    rw [List.map_cons, List.map_cons] at hc
    obtain ⟨hbound, hpush⟩ := ih hrest
    by_cases h : Contains descending (x :: top :: rest)
    · simp only [List.map_cons, Push, ite_eq_left h, ite_eq_left (hc.mpr h), hpush]
      exact ⟨hbound, trivial⟩
    · have hcomp := mt hc.mp h
      simp only [List.map_cons, Push, ite_eq_right h, ite_eq_right hcomp]
      exact ⟨hnew, rfl⟩

private theorem zhaoProcess_complement (n : ℕ) (descending : Bool) (input stack : List ℕ)
    (hinput : ∀ y ∈ input, y ≤ n + 1) (hstack : ∀ y ∈ stack, y ≤ n + 1) :
    Process (!descending) (input.map (zhaoComplement n)) (stack.map (zhaoComplement n)) =
      (Process descending input stack).map (zhaoComplement n) := by
  induction input generalizing stack with
  | nil => rfl
  | cons x rest ih =>
    have hx := hinput x (List.mem_cons_self)
    have hrest : ∀ y ∈ rest, y ≤ n + 1 :=
      fun y hy => hinput y (List.mem_cons_of_mem _ hy)
    obtain ⟨hbound, hpush⟩ := zhaoPush_complement n descending x stack hx hstack
    simp only [List.map_cons, Process, hpush, List.map_append]
    rw [ih _ hrest hbound]

private theorem zhaoMem_range (n x : ℕ) :
    x ∈ List.range' 1 n ↔ 1 ≤ x ∧ x ≤ n := by
  simp only [List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro hx
    exact ⟨x - 1, by omega, by omega⟩

private theorem zhaoComplement_perm (n : ℕ) (word : List ℕ)
    (hword : IsPerm n word) : IsPerm n (word.map (zhaoComplement n)) := by
  have hn : (List.range' 1 n).Nodup := List.nodup_range'
  have hmap : ((List.range' 1 n).map (zhaoComplement n)).Perm (List.range' 1 n) := by
    apply (List.perm_ext_iff_of_nodup (hn.map (zhaoComplement_involutive n).injective) hn).2
    intro x
    rw [List.mem_map, zhaoMem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hb := (zhaoMem_range n y).1 hy
      have hy' : y ≤ n + 1 := by omega
      simp only [zhaoComplement, ite_eq_left hy']
      omega
    · intro hx
      refine ⟨zhaoComplement n x, (zhaoMem_range n _).2 ?_, zhaoComplement_involutive n x⟩
      have hx' : x ≤ n + 1 := by omega
      simp only [zhaoComplement, ite_eq_left hx']
      omega
  exact (List.Perm.map (zhaoComplement n) hword).trans hmap

private theorem zhaoSC_complement (n : ℕ) (descending : Bool) (input : List ℕ)
    (hinput : IsPerm n input) :
    SC (!descending) (input.map (zhaoComplement n)) =
      (SC descending input).map (zhaoComplement n) := by
  unfold SC
  refine zhaoProcess_complement n descending input [] ?_ ?_
  · intro x hx
    have hb := (zhaoMem_range n x).1 (hinput.mem_iff.1 hx)
    omega
  · simp

private theorem zhaoFibre_mem {descending : Bool} {n : ℕ} {input output : List ℕ} :
    input ∈ Fibre descending n output ↔ IsPerm n input ∧ SC descending input = output := by
  simp only [Fibre, Sn, IsPerm, List.mem_toFinset, List.mem_filter,
    List.mem_permutations', beq_iff_eq]

private theorem zhaoFibre_card_complement (n : ℕ) (output : List ℕ) :
    F false n output = F true n (output.map (zhaoComplement n)) := by
  unfold F
  refine Finset.card_bij' (fun input _ => input.map (zhaoComplement n))
    (fun input _ => input.map (zhaoComplement n)) ?_ ?_ ?_ ?_
  · intro input hi
    obtain ⟨hp, hs⟩ := zhaoFibre_mem.mp hi
    exact zhaoFibre_mem.mpr ⟨zhaoComplement_perm n input hp, by
      simpa only [Bool.not_false, hs] using zhaoSC_complement n false input hp⟩
  · intro input hi
    obtain ⟨hp, hs⟩ := zhaoFibre_mem.mp hi
    exact zhaoFibre_mem.mpr ⟨zhaoComplement_perm n input hp, by
      simpa only [Bool.not_true, hs, zhaoComplement_twice] using
        zhaoSC_complement n true input hp⟩
  · intro input _
    exact zhaoComplement_twice n input
  · intro input _
    exact zhaoComplement_twice n input

private theorem zhaoMaximum_complement (n m : ℕ) :
    MaximumIs false n m ↔ MaximumIs true n m := by
  constructor
  · rintro ⟨⟨witness, hperm, hwitness⟩, hupper⟩
    refine ⟨⟨witness.map (zhaoComplement n), zhaoComplement_perm n witness hperm, ?_⟩, ?_⟩
    · rwa [← zhaoFibre_card_complement]
    · intro output houtput
      have h := hupper (output.map (zhaoComplement n)) (zhaoComplement_perm n output houtput)
      rwa [zhaoFibre_card_complement, zhaoComplement_twice] at h
  · rintro ⟨⟨witness, hperm, hwitness⟩, hupper⟩
    refine ⟨⟨witness.map (zhaoComplement n), zhaoComplement_perm n witness hperm, ?_⟩, ?_⟩
    · rwa [zhaoFibre_card_complement, zhaoComplement_twice]
    · intro output houtput
      rw [zhaoFibre_card_complement]
      exact hupper _ (zhaoComplement_perm n output houtput)

/-- The first maximum claim is equivalent to the paper's two-map claim. -/
private theorem zhaoTarget_iff_claimMaximum : wishpool_target_prop ↔ claimMaximum := by
  have first (n m : ℕ) :
      ((∃ output : List ℕ, output.Perm (List.range' 1 n) ∧
        (zhaoFibre1Dash23 n output).card = m) ∧
        ∀ output : List ℕ, output.Perm (List.range' 1 n) →
          (zhaoFibre1Dash23 n output).card ≤ m) ↔ MaximumIs false n m := by
    simp only [zhaoFibre_agrees, MaximumIs, IsPerm, F]
  constructor
  · intro h n hn
    have hfirst := (first n (2 ^ (n - 2))).mp (h n hn)
    exact ⟨hfirst, (zhaoMaximum_complement n (2 ^ (n - 2))).mp hfirst⟩
  · intro h n hn
    exact (first n (2 ^ (n - 2))).mpr (h n hn).1

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  fun h => resultMaximum (zhaoTarget_iff_claimMaximum.mp h)
