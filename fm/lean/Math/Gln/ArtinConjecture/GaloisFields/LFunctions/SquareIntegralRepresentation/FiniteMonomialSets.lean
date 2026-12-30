import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.LeftSideSum
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false

theorem exists_finset_mem_iff_len_le {P : Places} (hfin : ∀ Y : ℝ, {μ : P.P →₀ ℕ | (len μ : ℝ) ≤ Y}.Finite) (L : ℝ) :
    ∃ S : Finset (P.P →₀ ℕ), ∀ μ, μ ∈ S ↔ (len μ : ℝ) ≤ L :=
  ⟨(hfin L).toFinset, fun μ => by simp⟩

theorem η₀_log_zero (Y : ℝ) (hY : 0 < Y) (x : ℝ) (hx : 3 * Y < x) : η₀ (Real.log (x / Y)) = 0 := by
  unfold η₀
  apply Real.smoothTransition.zero_of_nonpos
  have h3 : (3 : ℝ) < x / Y := by rw [lt_div_iff₀ hY]; linarith
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9; linarith
  have : 1 < Real.log (x / Y) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith
  linarith

theorem dg_eq_of_mem_finsuppAntidiag {P : Places} (s : Finset P.P) (k : ℕ) (ν : P.P →₀ ℕ) (h : ν ∈ s.finsuppAntidiag k) :
    dg ν = k := (Finset.mem_finsuppAntidiag'.mp h).1

section world
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form)

theorem Θ_decay (hn : ∀ p : B.P, 2 ≤ nm p) (hι : 0 ≤ W.ι i) (hϑ : 0 ≤ c.ϑ) (K : ℝ) (hK : 0 ≤ K)
    (hFb : ∀ p, PlaceDataMajorant W ψ p ≤ K * (nm p : ℝ) ^ (-c.ϑ)) (y' : ℝ) (hy : 0 ≤ y') (u : ℂ) (t : LineParameters h) (p : B.P) :
    ‖ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t p‖ ≤ (2 * K) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  refine (norm_Θ_le W i ψ hn y' u t p hy hι).trans ?_
  have h1 := rpow_le_one' hn p (x := -(y' + W.ι i)) (by linarith)
  have h4 : (nm p : ℝ) ^ (-c.ϑ) ≤ (nm p : ℝ) ^ (-c.ϑ / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast le_trans one_le_two (hn p)) (by linarith)
  have h5 : 0 ≤ (nm p : ℝ) ^ (-(y' + W.ι i)) := by positivity
  have h6 := majorant_nonneg₅ W ψ p
  have h8 : 0 ≤ (nm p : ℝ) ^ (-c.ϑ) := by positivity
  have : PlaceDataMajorant W ψ p * (nm p : ℝ) ^ (-(y' + W.ι i)) ≤ K * (nm p : ℝ) ^ (-c.ϑ / 2) :=
    calc PlaceDataMajorant W ψ p * (nm p : ℝ) ^ (-(y' + W.ι i)) ≤ PlaceDataMajorant W ψ p * 1 := mul_le_mul_of_nonneg_left h1 h6
      _ ≤ K * (nm p : ℝ) ^ (-c.ϑ) := by linarith [hFb p]
      _ ≤ K * (nm p : ℝ) ^ (-c.ϑ / 2) := mul_le_mul_of_nonneg_left h4 hK
  linarith

theorem prod_major (hn : ∀ p : B.P, 2 ≤ nm p) (hι : 0 ≤ W.ι i) (u u' : ℂ) (t t' : LineParameters h) (p : B.P) :
    ‖ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t p * st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t') (bar p)‖ ≤
      4 * (PlaceDataMajorant W ψ p * (nm p : ℝ) ^ (-W.ι i)) ^ 2 := by
  rw [norm_mul]
  have e : ‖st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t') (bar p)‖ = ‖ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t' p‖ := by
    simp [st, ArtinGaloisProofs.A6Flat.bar_bar]
  rw [e]
  have h1 := norm_Θ_le W i ψ hn 0 u t p le_rfl hι
  have h2 := norm_Θ_le W i ψ hn 0 u' t' p le_rfl hι
  simp only [zero_add] at h1 h2
  have h0 : 0 ≤ PlaceDataMajorant W ψ p * (nm p : ℝ) ^ (-W.ι i) := mul_nonneg (majorant_nonneg₅ W ψ p) (by positivity)
  calc ‖ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t p‖ * ‖ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t' p‖
      ≤ (2 * (PlaceDataMajorant W ψ p * (nm p : ℝ) ^ (-W.ι i))) * (2 * (PlaceDataMajorant W ψ p * (nm p : ℝ) ^ (-W.ι i))) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
    _ = 4 * (PlaceDataMajorant W ψ p * (nm p : ℝ) ^ (-W.ι i)) ^ 2 := by ring

end world
end ArtinGaloisProofs.A6Flat
