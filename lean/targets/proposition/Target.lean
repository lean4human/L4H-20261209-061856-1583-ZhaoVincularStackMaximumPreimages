import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card

/-- Read the stack from top to bottom. In 1-23 the last two positions are adjacent. -/
def zhaoContains1Dash23 (stack : List ℕ) : Prop :=
  ∃ i : Fin stack.length, ∃ j : Fin stack.length,
    i.val < j.val ∧ j.val + 1 < stack.length ∧
      stack[i.val]! < stack[j.val]! ∧ stack[j.val]! < stack[j.val + 1]!

instance (stack : List ℕ) : Decidable (zhaoContains1Dash23 stack) := by
  unfold zhaoContains1Dash23
  infer_instance

/-- Push if the proposed stack avoids 1-23. Otherwise emit the top and retry. -/
def zhaoPush1Dash23 (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [x])
  | top :: rest =>
    if zhaoContains1Dash23 (x :: top :: rest) then
      let next := zhaoPush1Dash23 x rest
      (top :: next.1, next.2)
    else ([], x :: top :: rest)

/-- Process the remaining input from left to right, then drain the stack. -/
def zhaoProcess1Dash23 : List ℕ → List ℕ → List ℕ
  | [], stack => stack
  | x :: input, stack =>
    let next := zhaoPush1Dash23 x stack
    next.1 ++ zhaoProcess1Dash23 input next.2

def zhaoStack1Dash23 (input : List ℕ) : List ℕ :=
  zhaoProcess1Dash23 input []

/-- The inputs in S_n whose image is the given output. -/
def zhaoFibre1Dash23 (n : ℕ) (output : List ℕ) : Finset (List ℕ) :=
  (((List.range' 1 n).permutations').filter (fun input =>
    zhaoStack1Dash23 input == output)).toFinset

/-- The first map in William Zhao's Conjecture 4.14, arXiv:2410.17057v1. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∃ output : List ℕ, output.Perm (List.range' 1 n) ∧
      (zhaoFibre1Dash23 n output).card = 2 ^ (n - 2)) ∧
    ∀ output : List ℕ, output.Perm (List.range' 1 n) →
      (zhaoFibre1Dash23 n output).card ≤ 2 ^ (n - 2)
