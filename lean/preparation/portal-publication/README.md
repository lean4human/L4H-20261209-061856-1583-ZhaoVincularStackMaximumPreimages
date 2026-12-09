# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Maximum preimage count for 1-23-avoiding stack sorting (Zhao’s Conjecture 4.14)

## Original statement

    Let $\mathfrak{S}_n$ be the permutations of $\{1,\dots,n\}$. Read a stack word $w$ from top to bottom. It contains $1\underline{23}$ if some positions $i<j<j+1\le |w|$ satisfy $w_i<w_j<w_{j+1}$. The underline requires the last two positions of the occurrence to be adjacent.
    
    Process $\tau\in\mathfrak{S}_n$ from left to right with an initially empty stack. Push the next entry if the resulting stack avoids $1\underline{23}$. Otherwise pop the top entry to the output and retry the same input entry. After the input is exhausted, pop the remaining stack to the output. Denote the resulting permutation by $\operatorname{SC}_{1\underline{23}}(\tau)$.
    
    Prove or disprove that for every integer $n\ge 2$,
    $$
    \max_{\pi\in\mathfrak{S}_n}
    \bigl|\{\tau\in\mathfrak{S}_n:\operatorname{SC}_{1\underline{23}}(\tau)=\pi\}\bigr|
    =2^{n-2}.
    $$

## Source or original work

    William Zhao, Stack-Sorting with Stacks Avoiding Vincular Patterns, arXiv:2410.17057v1 (19 October 2024). §4.1.4, Conjecture 4.14, printed and PDF p. 17, the maximum for the first map in the displayed equality. §5, p. 20 restates that maximum.

## Definitions and assumptions

    The length satisfies $n\ge 2$. Both the inputs being counted and the outputs over which the maximum is taken belong to $\mathfrak{S}_n$.
