# WDP product frames

**AuthorityEffect:** None.

Frames for the products drawn from the Witnessed Difference Programme (WDP)
monograph. The source is a model-written review of the monograph that is not
kept in this repository. Its identifiers were checked against the manuscript;
its summaries of each claim were not.

A frame is data, not an implementation: what the product is built from, who
buys it, how it fails, and where it must stop. Each folder holds a
`frame.yaml` (schema `omega.wdp_products.frame.v1`, see `frame_schema.py`) and
a `contracts.py` with typed models and `Protocol` stubs. `base.py` holds the
one frozen, strict pydantic base every model here subclasses.

| Folder | Product | Depends on |
|:---|:---|:---|
| `kernel/` | Witnessed output kernel: typed refusal, receipt, independent checker | — |
| `p1_abstention_governor/` | P1 abstention and impossibility governor (Appendix S) | kernel |
| `p2_provenance_gate/` | Withdrawn. No host action calls the measurement owner. | kernel |
| `p3_guard_transfer/` | Withdrawn. No `guard_transfer` owner. | kernel |
| `p4_observation_budget/` | Withdrawn. No host action calls `observation_cost::solve`. | kernel |
| `p5_claim_certification/` | Withdrawn. No `claim_certification` owner. | kernel, P2 |

Offered products are KERNEL and P1. P2–P5 remain as documents and refusal
adapters. Their `stage` is `withdrawn`. Nothing here builds on the WDP quantum
branch.

## Reference code

Frames point at the sealed WDP package by path and symbol
(`omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_witnessed_difference_programme/code/`).
They do not import or copy it. An adapter that implements a `Protocol` here
must reproduce the reference behaviour, checked by a parity test.

## Checks

```
py -3.12 -m pytest omega_engine_applications/tests/test_wdp_product_frames.py -q
```

The tests fail when any WDP identifier a frame cites, in a mechanism, fence,
obligation or any free-text field, no longer appears in the manuscript; when a
cited heading is gone; or when a reference symbol no longer exists. They also
pin the P1 labels to the WDP-CHS-D03 table rows and reproduce the Q.4 worked
example. The tests need the atlas checkout; without it they fail by name rather
than skip.
