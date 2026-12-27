# Two Ships in the relativity and finite QM papers

The [specification](paper.md) and [claim ledger](paper_claim_ledger.md) retain A-01–30, OP-3.5 and OP-06–10, the stage corrections and the finite countermodels. Read them alongside the [GR manuscript](../../paper.md#two-ships-and-the-limits-of-reconstruction) and [TFQM companion](../../../010_theory_of_finite_quantum_mechanics/ALEPH_PHYSICS.md). All source IDs keep their original scope.

| Source | What the two papers can use | What remains open |
|---|---|---|
| A-01–07, OP-06 | [RelayGauge](../../../../../../fm/lean/Aleph/0.4.1.12.6.RelayGauge.lean) telescopes additive origin changes on closed walks. Individual zero Schur diagonals can hide a joint residual with determinant −1 in the indefinite example. | General graph realization. A PSD residual with zero diagonal cannot have that off-diagonal entry. |
| A-08–19, OP-07 | A bearing distinguishes the specified twirl from the inertial path. Rindler data warn against inferring curvature from coordinate effects. | The Lorentz branch needs additional structure. Null data alone leave the Weyl form undetermined. Global clock integrability requires vanishing periods. |
| A-20–26, OP-08 | [BellPositiveExtension](../../../../../../fm/lean/Aleph/1.1.0.0.206.BellPositiveExtension.lean) distinguishes a full-support CHSH violation from a parity obstruction. [LayerCakeLift](../../../../../../fm/lean/Aleph/0.6.4.2.6.LayerCakeLift.lean) lifts finite integer tables and checks the parallelogram failure. | A unique scalar field, minimal experiment counts and continuum realization. |
| A-27–30, OP-3.5, OP-09–10 | A compatible joint model is an existence witness. Fixed flat transport can fail a loop test even when a phase drift fits the phase alone. | Adjustable transport can fit more data. Unbounded drift defeats the residual test. No inference of backreaction or Einstein dynamics follows. |

## Provenance

The migration starts at `4dced086d8fcb44af3cfa3173a7f76183522cafc`. The [ownership note](masters/ONE_ASCENT.md), [v000](masters/master_v000.md), [v001](masters/master_v001.md), [v002](masters/master_v002.md), [research receipt](nemotron_ultra_op35_op10_receipt.md) and [change log](paper_change_log.md) are historical records. Their paths and version claims describe earlier layouts. The source tree contained no Paper012Claims.lean, Rust verifier, or separate stage audits. Their quoted counts are historical only. The [dynamics package](../../../010_theory_of_finite_quantum_mechanics/docs/dynamics/paper.md) and [IR review](../../../010_theory_of_finite_quantum_mechanics/docs/ir/review.md) now live with TFQM. The [current checks](../../../010_theory_of_finite_quantum_mechanics/ALEPH_PHYSICS.md#replay) supersede the old commands for this checkout.
