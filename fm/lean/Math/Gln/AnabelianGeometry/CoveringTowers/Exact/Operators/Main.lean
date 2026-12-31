import Gln.AnabelianGeometry.CoveringTowers.Exact.Operators.Assembly
import Gln.AnabelianGeometry.CoveringTowers.Exact.Operators.Codimension
import Gln.AnabelianGeometry.CoveringTowers.Exact.Operators.Rigid
import Gln.AnabelianGeometry.CoveringTowers.Exact.Operators.TraceIdeal
import Gln.AnabelianGeometry.CoveringTowers.Exact.Translation.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

open Operators in
theorem operatorsStep (h : Setting ρ Φ) : OperatorsStep Φ :=
  operatorsStep_of_isAlmostCofree (spanStep h) (translationStep h)
    { injective e := (layerAction_bijective Φ e).1
      exists_small := exists_layerAction_mem (two_pos.trans_le h.two_le)
      isRigid := isRigid h
      smooth := isLocallyConstant_translation Φ
      finite := finite_invariants
      traceIdeal := hasOpenTraceIdeal h
      coefficients := hasEnoughCoefficients h
      codimension := hasBoundedCodimension h }

end MainClauses.AnabelianReciprocity.Tower.Exact
