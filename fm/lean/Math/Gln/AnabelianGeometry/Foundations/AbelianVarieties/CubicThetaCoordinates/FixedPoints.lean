import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem thetaPoint_fixed_mono {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
    {L₁ L₂ : IntermediateField K Ω} (hle : L₁ ≤ L₂) {X : T.M} (hX : T.IsFixedOverSubfield L₁ X) : T.IsFixedOverSubfield L₂ X :=
  fun σ hσ => hX σ (fun c hc => hσ c (hle hc))

theorem thetaPoint_fixed_sub {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
    {L : IntermediateField K Ω} {X X' : T.M} (hX : T.IsFixedOverSubfield L X) (hX' : T.IsFixedOverSubfield L X') : T.IsFixedOverSubfield L (X - X') :=
  fun σ hσ => by rw [smul_sub, hX σ hσ, hX' σ hσ]

theorem thetaPoint_fixed_add {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
    {L : IntermediateField K Ω} {X X' : T.M} (hX : T.IsFixedOverSubfield L X) (hX' : T.IsFixedOverSubfield L X') : T.IsFixedOverSubfield L (X + X') :=
  fun σ hσ => by rw [smul_add, hX σ hσ, hX' σ hσ]

theorem thetaPoint_fixed_nsmul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
    {L : IntermediateField K Ω} {X : T.M} (n : ℕ) (hX : T.IsFixedOverSubfield L X) : T.IsFixedOverSubfield L (n • X) :=
  fun σ hσ => by
    have := (DistribSMul.toAddMonoidHom T.M σ).map_nsmul n X
    simp only [DistribSMul.toAddMonoidHom_apply] at this
    rw [this, hX σ hσ]

theorem thetaPoint_fixed_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
    {L : IntermediateField K Ω} : T.IsFixedOverSubfield L (0 : T.M) :=
  fun σ _ => smul_zero σ

end PadicSections.G.Mv
