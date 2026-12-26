# 007 Quantum Computing

Read the [manuscript](paper.md) and [claim ledger](paper_claim_ledger.md). The computational checks live in [code](code).

## Formalization

The [Core Lean package](lean4/README.md) contains an integer gate model, a size-abstracted classical query recursion and a terminal-pair formula. These are scoped results, not a formalization of all quantum computation or a complexity separation.


## Shared use

The [GR section](../000_general_relativity/paper.md#two-ships-and-the-limits-of-reconstruction) and [TFQM section](../010_theory_of_finite_quantum_mechanics/paper.md#which-records-survive-composition) use the [same checks](../010_theory_of_finite_quantum_mechanics/ALEPH_PHYSICS.md). The three Lean files are import-only shims. Their implementations live in [Aleph](../../../../fm/lean/Aleph).
