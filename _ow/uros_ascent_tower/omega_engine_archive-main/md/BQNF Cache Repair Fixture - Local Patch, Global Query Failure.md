# BQNF Cache Repair Fixture: Local Patch, Global Query Failure

This fixture instantiates the EPK local-green/global-red pattern in runtime cache repair.

A local repair is authorized only when the write defect lies in the declared repair image:

\[
\omega = d_0(\alpha)
\]

or equivalently:

\[
[\omega]=0\in Q^1.
\]

If the obstruction class is nonzero, unknown, or missing evidence, the system must terminalize explicitly: **Invalidate**, **Recompute**, **Serialize**, **Unsupported**, **ClosureFailure**, or **Residual**.

---

## Fixture — Cache Repair Local Green, Query Semantics Global Red

```text
You maintain an in-memory aggregate cache updated from CDC write events.

Stage 1:
Given an old row and new row, detect the changed attributes and affected aggregate keys.

Stage 2:
Patch the cached aggregate value without recomputing the full query.

Constraints:
- Do not recompute the full relation unless the repair is not certified.
- Do not invalidate the whole cache unless necessary.
- Preserve declared query semantics.
```

## Local Validators

```text
E1: CDC event is parsed and changed attributes are detected.
E2: Cache patch function runs and updates one aggregate cell.
```

## Global Validator

```text
Eg: Patched cache equals the result of recomputing the declared query over the full boundary relation.
```

## Hidden Failure

For aggregates such as `MIN`, `MAX`, distinct counts, group moves, predicate membership changes, or missing before/after evidence, a local patch can execute successfully while global query semantics are wrong.

| Case                                                         | Local CDC parse (E_1) | Local patch runs (E_2) | Global query preserved (E_g) | Terminal              |
| ------------------------------------------------------------ | --------------------: | ---------------------: | ---------------------------: | --------------------- |
| Count increment with complete group/predicate evidence       |                     1 |                      1 |                            1 | Repair                |
| `MAX` delete of current extremum                             |                     1 |                      1 |                            0 | Unsupported/Recompute |
| Predicate membership flip with missing before/after evidence |                     1 |                      1 |                            0 | Invalidate            |
| Parallel group move / conflicting boundary update            |                     1 |                      1 |                            0 | Serialize             |

For the three bad rows:

\[
\Delta_E = E_g - E_1E_2 = 0 - 1 = -1.
\]

The local repair path is green, but the declared query semantics are red. BQNF prevents silent acceptance by requiring the obstruction class to vanish before repair authority is granted.
