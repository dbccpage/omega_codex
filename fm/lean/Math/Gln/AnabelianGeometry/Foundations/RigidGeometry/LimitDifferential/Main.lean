import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LimitDifferential.Residues
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem limit_differential_theorem (hN1 : N1) (hL1 : L1) (hL3 : L3) : O3 := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S'
  refine ⟨LimitLogDeriv S.C, ?_, ?_⟩
  · intro z hz n u x hx y hy hu ux uy hc he
    exact isLogDerivLimit_limitLogDeriv S.C hN1 hL1 hL3 z hz n u x y ⟨hx, hy, hu, ux, uy, hc, he⟩
  · intro z z' hz hz'
    exact ⟨limitLogDeriv_add S.C hN1 hL1 hL3 z z' hz hz',
      fun c hc => (limitLogDeriv_smul S.C hN1 hL1 hL3 S.V.md.2.1 z hz c hc).2,
      residue_mul_limitLogDeriv_eq_gapPart S.C hN1 hL1 hL3 z hz⟩

end PadicSections.G.LocalCurveModels
