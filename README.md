# AM–GM inequality

For any n ≥ 1 non-negative real numbers, the geometric mean is at most the arithmetic mean, with equality if and only if all the numbers are equal.

**Source:** Wikipedia, "Inequality of arithmetic and geometric means"; Hardy, Littlewood & Pólya, *Inequalities*, Theorem 9.
**Status:** verified, Tier 1. This one is calibration: Mathlib already has the result, and we re-proved it to test the pipeline.

## What is checked

`Theorems/AmGm/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Proved without Mathlib's AM-GM (no geom_mean_le_arith_mean_weighted). With a = AM > 0: prod(x_i/a) <= exp(sum(x_i/a - 1)) = 1 gives prod <= a^n; strictness via log t < t - 1 for t != 1 (after splitting off a zero entry). Case a = 0 handled separately.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
