import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.ConstantTerms
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false

theorem fam_int {P : Places} {U : Type} [MeasurableSpace U] {m : Measure U} {G : U → ℂ} {a : U → P.P → ℂ} {L : ℝ}
    (hF : ArtinGalois.CoefficientwiseIntegralClaims.Fam m G a L) (μ : P.P →₀ ℕ) : Integrable (fun t => G t * mono (a t) μ) m := by
  obtain ⟨hG, hm, ⟨M, hM⟩, -⟩ := hF
  have hmeas : Measurable fun t => mono (a t) μ := by
    unfold mono Finsupp.prod
    exact Finset.measurable_prod _ fun p _ => (hm p).pow_const _
  refine hG.mul_bdd hmeas.aestronglyMeasurable (c := ∏ p ∈ μ.support, (max M 0) ^ μ p)
    (Filter.Eventually.of_forall fun t => ?_)
  unfold mono Finsupp.prod
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p _ => ?_
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((hM t p).trans (le_max_left _ _)) _

section world
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form)
  (η : Fin h → ℝ → ℂ) (j : ℤ) (e₂ e₃ e₄ : ℝ)

def FlatPairingOnBaseLines (u u' : ℂ) (t : LineParameters h × LineParameters h) : ℂ :=
  numReg (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i 0 u t.1) (st (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i 0 u' t.2)) (W.T i ^ e₃) *
  numReg (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i 0 u t.1) (st (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ 0 u' t.2)) (W.T i ^ e₃) *
  numReg (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ 0 u t.1) (st (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i 0 u' t.2)) (W.T i ^ e₃) *
  numReg (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ 0 u t.1) (st (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ 0 u' t.2)) (W.T i ^ e₃)

theorem flat_unfold (u u' : ℂ) (z : W.Pt i) :
    Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z =
      (LineCoefficientwiseIntegral W c i vdm ψ η j e₂ e₄ u z - ηlo W i 0 * ss W.S vdm h ψ η j) *
        conj (LineCoefficientwiseIntegral W c i vdm ψ η j e₂ e₄ u' z - ηlo W i 0 * ss W.S vdm h ψ η j) -
      ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (V0 W c i e₂) (volume.prod volume)
        (fun t => ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t.1 * conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t.2) *
          (D (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t.1) (st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t.2)) - FlatPairingOnBaseLines W i ψ e₃ u u' t))
        (fun t => ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t.1 + st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t.2)) z := by
  unfold Flat CenteredKernelCutoff LowProductTail PairingTail
  rw [QG_eq_QG_zero, QG_eq_QG_zero, Θφ_zero, Θφ_zero, Θψ_zero, Θψ_zero]
  rfl

end world
end ArtinGaloisProofs.A6Flat
