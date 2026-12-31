import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialFamilies.AdmissibleData
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialIntegralShiftProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

section
variable {B : Base} {c : Consts} (W : TowerWithFamilies B) (i : W.Fam) {n₀ : ℕ} {e₄ : ℝ} {ψ : Fin (hh B n₀) → Option B.Form}
  {η : Fin (hh B n₀) → ℝ → ℂ} {j : ℤ} (G : Good c W i n₀ e₄ ψ η j) (vdm : Bool) (u : ℂ)
include G

theorem lines (y' : ℝ) (hy0 : 0 ≤ y') (hy1 : y' ≤ c.y) :
    cl W i u y' ∈ {c : LineParameters (hh B n₀) | ∀ k, W.ι i ≤ c.2.1 k} ∧
      (∀ k, 0 ≤ (cl (h := hh B n₀) W i u y').2.1 k ∧ (cl (h := hh B n₀) W i u y').2.1 k ≤ 1) ∧
      0 < (cl (h := hh B n₀) W i u y').2.2 := by
  have := G.hι; have := G.hι4; have := G.hy
  refine ⟨fun k => ?_, fun k => ⟨?_, ?_⟩, ?_⟩ <;> simp only [cl] <;> linarith

theorem hηz : ∀ (k : Fin (hh B n₀)) (x : ℝ), ((hh B n₀ : ℕ) : ℝ) < x → η k x = 0 :=
  fun k x hx => test_zero (G.hT k) x hx

theorem isSummableExponentialFamily_Bs_mul_Mx (κ μ₁ μ₂ : B.P →₀ ℕ) :
    IsSummableExponentialFamily (fun s => WeightedDirichletFactor W i ψ vdm j e₄ s * Mx W ψ u κ μ₁ μ₂ s) {c : LineParameters (hh B n₀) | ∀ k, W.ι i ≤ c.2.1 k}
      (InShiftedFrequencyCone (Real.log (W.T i ^ e₄)) j (Real.log (len (κ + μ₁ + μ₂)))) :=
  fam_X W i ψ u G.hM G.hAx vdm j e₄ G.hτ (W.ι i) G.hφ2 G.hg2 κ μ₁ μ₂

variable {N : Type} [Countable N] (cf : N → ℂ) (fr : N → LineParameters (hh B n₀)) (X : Pt (hh B n₀) → ℂ)
  (hs : ∀ c ∈ {c : LineParameters (hh B n₀) | ∀ k, W.ι i ≤ c.2.1 k}, Summable (fun n => ‖cf n‖ * Real.exp (ex (fr n) c)) ∧
      ∀ t, WeightedDirichletFactor W i ψ vdm j e₄ (ln c t) * X (ln c t) = ∑' n, cf n * E (fr n) (ln c t))

include hs in
theorem integral_full_tuple_eq_slice_tsum (ℓ : ℝ) (hq : ∀ n, InShiftedFrequencyCone (Real.log (W.T i ^ e₄)) j ℓ (fr n)) (ν : B.P →₀ ℕ)
    (hsupp : ∀ p ∈ ν.support, lX W i / 2 < Real.log (nm p)) (f : LineParameters (hh B n₀) → ℂ)
    (hf : ∀ t, f t = ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t * (mono (Θs W ψ u (ln (cl W i u 0) t)) ν * X (ln (cl W i u 0) t))) :
    ∫ t, f t = ∑' n, pc₀ W ψ u ν * cf n * S (ηlo W i) η (pf₀ ν + fr n) := by
  obtain ⟨hc, hcz, hcα⟩ := lines W i G u 0 le_rfl (by have := G.hy; simp only [Consts.y, Consts.ϑ]; positivity)
  obtain ⟨hsum, hrep⟩ := hs _ hc
  have fin := fin_rep (fun g : MonomialFactorIndex ν → Bool × Option (Fin (hh B n₀)) => ∏ x, cfL W ψ u 1 1 x.1.1 (g x))
    (fun g => ∑ x, frL x.1.1 (g x)) (cl W i u 0)
  obtain ⟨m1, m2⟩ := mul_rep fin.1 hsum
  rw [integral_eq_tsum_coeff_mul_selection (ηlo W i) η (cl W i u 0) f (fun s => mono (Θs W ψ u s) ν * (WeightedDirichletFactor W i ψ vdm j e₄ s * X s)) _ _ le_rfl (ηlo_smooth W i)
    (ηlo_cpt W i) G.hT hcz hcα m1 (fun t => by
      show mono (Θs W ψ u (ln (cl W i u 0) t)) ν * (WeightedDirichletFactor W i ψ vdm j e₄ (ln (cl W i u 0) t) * X (ln (cl W i u 0) t)) = _
      rw [fam_Θν W ψ u G.hn, fin.2 t, hrep t, m2 t]) (fun t => by rw [hf, QG_eq_hat_mul_Bs]; ring)]
  have hz : ∀ g : MonomialFactorIndex ν → Bool × Option (Fin (hh B n₀)), g ≠ (fun _ => (false, none)) → ∀ n,
      S (ηlo W i) η ((∑ x, frL x.1.1 (g x)) + fr n) = 0 := fun g hg n =>
    S_bad (ηlo W i) η _ (hηz W i G) _ j ℓ (lX W i / 2) _ _ (hq n) (lt_sum_frL_of_ne G.hn ν _ hsupp g hg) G.n1 G.n2
  have hsl := @slice (hh B n₀) (MonomialFactorIndex ν → Bool × Option (Fin (hh B n₀))) N
    (fun g => ∏ x, cfL W ψ u 1 1 x.1.1 (g x)) (fun g => ∑ x, frL x.1.1 (g x)) cf fr (S (ηlo W i) η)
    (fun _ => (false, none))
  have hsl2 := hsl (fun g hg n => hz g hg n)
  simp only [pc₀, pf₀]
  exact hsl2

include hs in
theorem integral_partial_tuple_eq_slice_tsum (ν : B.P →₀ ℕ) (y' : ℝ) (hy0 : 0 ≤ y') (hy1 : y' ≤ c.y) (f : LineParameters (hh B n₀) → ℂ)
    (hf : ∀ t, f t = ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t * (mono (φs W u (ln (cl W i u y') t)) ν * X (ln (cl W i u y') t))) :
    ∫ t, f t = ∑' n, pc₀ W ψ u ν * cf n * S (ηlo W i) η (pf₀ ν + fr n) := by
  obtain ⟨hc, hcz, hcα⟩ := lines W i G u y' hy0 hy1
  obtain ⟨hsum, hrep⟩ := hs _ hc
  have fin := fin_rep (h := hh B n₀) (fun _ : MonomialFactorIndex ν → Unit => pc₀ W ψ u ν) (fun _ => pf₀ ν) (cl W i u y')
  obtain ⟨m1, m2⟩ := mul_rep fin.1 hsum
  rw [integral_eq_tsum_coeff_mul_selection (ηlo W i) η (cl W i u y') f (fun s => mono (φs W u s) ν * (WeightedDirichletFactor W i ψ vdm j e₄ s * X s)) _ _ le_rfl (ηlo_smooth W i)
    (ηlo_cpt W i) G.hT hcz hcα m1 (fun t => by
      show mono (φs W u (ln (cl W i u y') t)) ν * (WeightedDirichletFactor W i ψ vdm j e₄ (ln (cl W i u y') t) * X (ln (cl W i u y') t)) = _
      rw [fam_φν W ψ u G.hn, fin.2 t, hrep t, m2 t]) (fun t => by rw [hf, QG_eq_hat_mul_Bs]; ring)]
  exact slice (fun _ : MonomialFactorIndex ν → Unit => pc₀ W ψ u ν) (fun _ => pf₀ ν) cf fr (S (ηlo W i) η) (fun _ => ())
    fun g hg _ => absurd (Subsingleton.elim _ _) hg

theorem slice_zero (ℓ : ℝ) (hq : ∀ n, InShiftedFrequencyCone (Real.log (W.T i ^ e₄)) j ℓ (fr n)) (ν : B.P →₀ ℕ)
    (hlong : (c.A : ℝ) * lX W i < Real.log (len ν)) (n : N) : S (ηlo W i) η (pf₀ ν + fr n) = 0 := by
  rw [pf₀_eq (h := hh B n₀) G.hn ν]
  exact S_long (ηlo W i) η _ (lX W i) (hηz W i G) (ηlo_zero W i) _ j ℓ _ _ (hq n) (G.n4 _ hlong)
end
end ArtinGaloisProofs.MonomialIntegralShiftProof
