# AM–GM inequality

The geometric mean of non-negative reals is at most their arithmetic mean.

**Source:** Wikipedia, "Inequality of arithmetic and geometric means".
**Status:** verified, Tier 1. This one is calibration: Mathlib already has the result, and we re-proved it to test the pipeline.

## What is checked

`Theorems/AmGm/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Proved without Mathlib's AM-GM (no geom_mean_le_arith_mean_weighted). With a = AM > 0: prod(x_i/a) <= exp(sum(x_i/a - 1)) = 1 gives prod <= a^n; strictness via log t < t - 1 for t != 1 (after splitting off a zero entry). Case a = 0 handled separately. Fixed API drift: prod_lt_prod is now the ordered-group version, so strictness is done through sums of logs.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
