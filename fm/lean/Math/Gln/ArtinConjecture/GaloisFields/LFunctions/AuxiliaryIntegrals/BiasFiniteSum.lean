import Gln.ArtinConjecture.GaloisFields.LFunctions.AuxiliaryIntegrals.Linearity
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Aux
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

def ψ (W : TowerWithFamilies B) (Y : ℝ) (p : B.P) (μ : B.P →₀ ℕ) (cf : List (Ptc B)) : ℂ :=
  W.J cf (bar p) * ((η₀ (Real.log (len μ / Y)) : ℂ) * mono (W.J cf) μ)

theorem psi_line (hMo : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (i : W.Fam) (σ Y : ℝ) (p : B.P) (μ : B.P →₀ ℕ) :
    ArtinGalois.MeanValueSeriesProperties.ContinuousOnLine W c i σ (ψ W Y p μ) := by
  intro k π hπ
  have hJ := fun q => ArtinGaloisProofs.BiasLengthSymmetrySize.J_line hMo ax i σ q k π hπ
  unfold ψ mono Finsupp.prod
  exact (hJ (bar p)).mul (continuous_const.mul (continuous_finsetProd _ fun q _ => (hJ q).pow _))

section
variable (hMo : ArtinGalois.MeanValueSeriesProperties.Mono) (hMx : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hCV : ArtinGalois.MeanValueIntermediateSteps.LengthTruncationCompatibility) (ax : W.Ax c) (i : W.Fam)
  (hι : 0 < W.ι i) (hι' : W.ι i ≤ 2 * c.y) (e₂ : ℝ) (hY : 0 < W.T i ^ e₂)
  (a : B.P → ℂ) (ha : (Function.support a).Finite) (hX : ∀ p, a p ≠ 0 → W.X i ^ (1 / 2 : ℝ) < nm p)
include hMo hMx hCV ax ha hι hι' hY hX

theorem bias_eq (o : W.Ω i) (x : W.K) :
    bias W c i e₂ a (o, x) = ∑ j ∈ ha.toFinset ×ˢ SurvivingMonomials₂ hMo ax (W.T i ^ e₂),
      (a j.1 * W.nu c i (W.ι i) (ψ W (W.T i ^ e₂) j.1 j.2)) * ArtinGaloisProofs.A6Wick.co W i j.2 x := by
  rw [Finset.sum_product, bias, tsum_eq_sum (s := ha.toFinset)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : a p ≠ 0 := by simpa using hp
    rw [β, if_pos (hX p hp')]
    have e : (fun cf => W.J cf (bar p) * lengthTruncationV W i cf (W.T i ^ e₂) (o, x)) =
        fun cf => ∑ μ ∈ SurvivingMonomials₂ hMo ax (W.T i ^ e₂), ArtinGaloisProofs.A6Wick.co W i μ x * ψ W (W.T i ^ e₂) p μ cf := by
      funext cf
      rw [hCV B c W ax i cf _ hY, cut_V_apply_eq_cut_quadraticExpSeries hMo hMx ax i hY,
        cut_quadraticExpSeries_eq_sum hMo hMx ax i hY _ (fun q hq => ArtinGaloisProofs.BiasLengthSymmetrySize.J_S cf q hq)]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ψ]
      exact Finset.sum_congr rfl fun μ _ => by ring
    rw [e, ArtinGaloisProofs.BiasLengthSymmetrySize.nu_sum ax i hι hι' _ _ _ fun μ _ => psi_line hMo ax i _ _ p μ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  · intro p hp
    simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hp
    simp [hp]

theorem bias_mem (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (o : W.Ω i) :
    (fun x => bias W c i e₂ a (o, x)) ∈ W.LenK i (Real.exp 1 * W.T i ^ e₂) := by
  have e : (fun x => bias W c i e₂ a (o, x)) = ∑ j ∈ ha.toFinset ×ˢ SurvivingMonomials₂ hMo ax (W.T i ^ e₂),
      (a j.1 * W.nu c i (W.ι i) (ψ W (W.T i ^ e₂) j.1 j.2)) • ArtinGaloisProofs.A6Wick.co W i j.2 := by
    funext x
    rw [bias_eq hMo hMx hCV ax i hι hι' e₂ hY a ha hX, Finset.sum_apply]
    rfl
  rw [e]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  have hμ := (Finset.mem_product.1 hj).2
  rw [SurvivingMonomials₂, Finset.mem_filter, Set.Finite.mem_toFinset] at hμ
  exact ArtinGaloisProofs.A6Poly.compactLengthSpace_monotone W i hμ.1 (ArtinGaloisProofs.A6Wick.co_mem W i hMo hMx hP ax.a3 ax.pl j.2 hμ.2)

theorem core (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hMe : ArtinGalois.MeanValueSeriesProperties.Mean) (hY1 : 1 ≤ W.T i ^ e₂) (o : W.Ω i) (g : W.K → ℂ) {l : ℝ}
    (hl : 1 ≤ l) (hg : g ∈ W.LenK i l) {M : ℝ} {Θ : B.P → ℂ} (hΘ : ∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) :
    W.placewiseMean i (fun x => g x * bias W c i e₂ a (o, x)) Θ = W.nu c i (W.ι i) (fun cf =>
      pr a (W.J cf) * W.placewiseMean i (g * cut (QuadraticExpSeries fun p g => W.x i p g) (W.J cf) (W.T i ^ e₂)) Θ) := by
  have hmem : ∀ μ ∈ SurvivingMonomials₂ hMo ax (W.T i ^ e₂), g * ArtinGaloisProofs.A6Wick.co W i μ ∈ W.LenK i (l * (Real.exp 1 * W.T i ^ e₂)) := by
    intro μ hμ
    rw [SurvivingMonomials₂, Finset.mem_filter, Set.Finite.mem_toFinset] at hμ
    exact ArtinGaloisProofs.A6Poly.mul_mem_compactLengthSpace W hMo ax.pl i hg
      (ArtinGaloisProofs.A6Poly.compactLengthSpace_monotone W i hμ.1 (ArtinGaloisProofs.A6Wick.co_mem W i hMo hMx hP ax.a3 ax.pl μ hμ.2))
  have hL : 1 ≤ l * (Real.exp 1 * W.T i ^ e₂) :=
    one_le_mul_of_one_le_of_one_le hl (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hY1)
  have e1 : (fun x => g x * bias W c i e₂ a (o, x)) = ∑ j ∈ ha.toFinset ×ˢ SurvivingMonomials₂ hMo ax (W.T i ^ e₂),
      (a j.1 * W.nu c i (W.ι i) (ψ W (W.T i ^ e₂) j.1 j.2)) • (g * ArtinGaloisProofs.A6Wick.co W i j.2) := by
    funext x
    rw [bias_eq hMo hMx hCV ax i hι hι' e₂ hY a ha hX, Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [e1, meanK_sum_smul hMe ax i hL hΘ _ _ _ fun j hj => hmem j.2 (Finset.mem_product.1 hj).2]
  have e2 : ∀ cf, pr a (W.J cf) * W.placewiseMean i (g * cut (QuadraticExpSeries fun p g => W.x i p g) (W.J cf) (W.T i ^ e₂)) Θ =
      ∑ j ∈ ha.toFinset ×ˢ SurvivingMonomials₂ hMo ax (W.T i ^ e₂),
        (a j.1 * W.placewiseMean i (g * ArtinGaloisProofs.A6Wick.co W i j.2) Θ) * ψ W (W.T i ^ e₂) j.1 j.2 cf := by
    intro cf
    rw [cut_quadraticExpSeries_eq_sum hMo hMx ax i hY _ (fun q hq => ArtinGaloisProofs.BiasLengthSymmetrySize.J_S cf q hq), Finset.mul_sum]
    simp only [mul_smul_comm]
    rw [meanK_sum_smul hMe ax i hL hΘ _ _ _ hmem, pr, tsum_eq_sum (s := ha.toFinset), Finset.sum_mul_sum,
      Finset.sum_product]
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun μ _ => ?_
      simp only [ψ]
      ring
    · intro p hp
      simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hp
      simp [hp]
  rw [show (fun cf => pr a (W.J cf) * W.placewiseMean i (g * cut (QuadraticExpSeries fun p g => W.x i p g) (W.J cf) (W.T i ^ e₂)) Θ) =
      _ from funext e2, ArtinGaloisProofs.BiasLengthSymmetrySize.nu_sum ax i hι hι' _ _ _ fun j _ => psi_line hMo ax i _ _ j.1 j.2]
  exact Finset.sum_congr rfl fun j _ => by ring

end

end ArtinGaloisProofs.A6Aux
