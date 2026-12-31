import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.PolynomialEvaluation
import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.InverseApproximation
import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.SourceFactor
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.RegularSingularParts
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6
variable {B : Base}

lemma sum_norm_mono_div_fact_le_pow_five (hM : MeanValueSeriesProperties.Mono) (hTr : MeanValueSeriesProperties.Triv) (hB : B.toPlaces.HasBoundedNormMultiplicity) (M : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (l : B.P → ℂ) (Y : ℝ) (S : Finset (B.P →₀ ℕ)), 1 ≤ Y →
      (∀ p, ‖l p‖ ≤ M * (nm p : ℝ) ^ (3 : ℝ)) → (∀ μ ∈ S, (len μ : ℝ) ≤ 3 * Y) →
      ∑ μ ∈ S, ‖mono l μ‖ / fact μ ≤ K * Y ^ 5 := by
  obtain ⟨K, hK⟩ := hTr B.toPlaces hB (max M 0) 3 1 (by norm_num) one_pos
  refine ⟨|K| * 243 + 1, by linarith [abs_nonneg K], fun l Y S hY hl hS => ?_⟩
  have h := (hK (fun _ => 0) l (3 * Y) S (by linarith) (fun p => ⟨by simp,
    (hl p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) hS).2
  rw [show (1 : ℝ) + 3 + 1 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_right (le_abs_self K) (show 0 ≤ Y ^ 5 by positivity)
  have : 0 ≤ Y ^ 5 := by positivity
  nlinarith

lemma norm_cutExp_le_of_sum_le (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (l : B.P → ℂ) {Y K : ℝ} (hY : 1 ≤ Y)
    (h : ∀ S : Finset (B.P →₀ ℕ), (∀ μ ∈ S, (len μ : ℝ) ≤ 3 * Y) → ∑ μ ∈ S, ‖mono l μ‖ / fact μ ≤ K) :
    ‖lengthTruncatedExponential l Y‖ ≤ K := by
  have hf := ((hM B.toPlaces hB).2.1 (3 * Y)).2
  rw [ArtinGaloisProofs.DenominatorFactorBound.cutE_eq_sum l (by linarith) hf.toFinset fun μ hμ => hf.mem_toFinset.2 hμ]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun μ _ => ?_) (h hf.toFinset fun μ hμ => hf.mem_toFinset.1 hμ))
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
    abs_of_nonneg (ArtinGaloisProofs.DenominatorFactorBound.cE_nonneg_and_le_one Y μ).1]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (ArtinGaloisProofs.DenominatorFactorBound.cE_nonneg_and_le_one Y μ).2) (Nat.cast_nonneg _)

lemma norm_denReg_le (a a₁ : B.P → ℂ) {Y K : ℝ} (hK : 1 ≤ K) (h₁ : ‖lengthTruncatedExponential (-pw a a₁) Y‖ ≤ K)
    (h₂ : ‖lengthTruncatedExponential (pw a a₁) Y‖ ≤ K) : ‖denReg a a₁ Y‖ ≤ 3 * K ^ 3 :=
  (ArtinGaloisProofs.DenominatorFactorBound.point 0 _ _ K hK h₁ h₂ (by simp; linarith)).1

lemma norm_sReg_le_two_mul_cube (E : ArtinGaloisProofs.SourceFactorBound.Env B) {l : B.P → ℂ} (hl : E.Supp l) {K : ℝ} (hK : 1 ≤ K)
    (h : ∀ S : Finset (B.P →₀ ℕ), (∀ μ ∈ S, (len μ : ℝ) ≤ E.Y) → ∑ μ ∈ S, ‖mono l μ‖ / fact μ ≤ K) :
    ‖A6.sReg l E.Y‖ ≤ 2 * K ^ 3 := by
  have hS := h E.S fun μ hμ => E.mem_iff_len_le_cutoff.1 hμ
  have h1 : ∀ t : ℂ, ‖t‖ ≤ 1 → ‖A6.eT l E.Y t‖ ≤ K := fun t ht => by
    rw [E.eT_eq]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun μ _ => ?_) hS)
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) ht)
  have hP : E.L1 l ≤ K := by
    refine le_trans (le_of_eq ?_) (h (E.P.image ArtinGaloisProofs.SourceFactorBound.e1) fun μ hμ => ?_)
    · rw [Finset.sum_image fun p _ q _ e => Finsupp.single_left_injective one_ne_zero e]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [mono, fact, ArtinGaloisProofs.SourceFactorBound.e1]
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hμ
      rw [ArtinGaloisProofs.SourceFactorBound.len_e1]
      exact E.mem_iff_norm_le_cutoff.1 hp
  have h2 : ∀ t : ℂ, ‖t‖ ≤ 1 → ‖A6.gT l E.Y t‖ ≤ K * K := fun t ht => by
    rw [E.gT_eq_sum_term hl]
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum (g := fun x => ‖l x.1‖ * (‖mono l x.2‖ / (fact x.2 : ℝ))) fun x _ => ?_) ?_
    · rw [ArtinGaloisProofs.SourceFactorBound.Env.term, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast, mul_div_assoc]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) ht)
    · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity) ?_
      rw [Finset.sum_product]
      simp only [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      exact mul_le_mul hP hS (Finset.sum_nonneg fun _ _ => by positivity) (by linarith)
  have h3 : ‖∫ t in (0 : ℝ)..1, A6.eT l E.Y (1 - t) * A6.gT l E.Y t‖ ≤ K * (K * K) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul]
    have := h1 _ (ArtinGaloisProofs.SourceFactorBound.Env.norm_unit (t := 1 - t) (by linarith [ht.2]) (by linarith [ht.1]))
    rw [Complex.ofReal_sub, Complex.ofReal_one] at this
    exact mul_le_mul this (h2 _ (ArtinGaloisProofs.SourceFactorBound.Env.norm_unit ht.1.le ht.2)) (norm_nonneg _) (by linarith)
  refine (norm_add_le _ _).trans ?_
  have h4 := h1 1 (by simp)
  have : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  rw [sub_zero, abs_one, mul_one] at h3
  nlinarith

lemma norm_sh_le (hn : ∀ p : B.P, 2 ≤ nm p) (f : B.P → ℂ) (u : ℂ) (h : -1 ≤ u.re) (p : B.P) :
    ‖sh f u p‖ ≤ ‖f p‖ * (nm p : ℝ) := by
  have h2 : 0 < nm p := by have := hn p; omega
  rw [ArtinGaloisProofs.SourceFactorBound.norm_sh f u h2]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc (nm p : ℝ) ^ (-u.re) ≤ (nm p : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h2) (by linarith)
    _ = _ := Real.rpow_one _

lemma norm_listDatum_le_length_mul (W : TowerWithFamilies B) (hn : ∀ p : B.P, 2 ≤ nm p) {D : ℝ} : ∀ r : List (Ptc B),
    (∀ e ∈ r, |e.2.re| ≤ 1 ∧ ∀ p, ‖W.dat e.1 p‖ ≤ D) → ∀ p, ‖hv W r p‖ ≤ r.length * (D * (nm p : ℝ))
  | [], _, p => by simp [hv]
  | e :: r, h, p => by
    obtain ⟨h1, h2⟩ := h e (by simp)
    have ih := norm_listDatum_le_length_mul W hn r (fun e' he' => h e' (by simp [he'])) p
    rw [ArtinGaloisProofs.SourceFactorBound.shiftedDataSum_cons]
    refine (norm_add_le _ _).trans ?_
    have := (norm_sh_le hn (W.dat e.1) e.2 (abs_le.1 h1).1 p).trans
      (mul_le_mul_of_nonneg_right (h2 p) (Nat.cast_nonneg _))
    simp only [List.length_cons, Nat.cast_succ]
    linarith

lemma norm_pointwise_shift_le_rpow_three (hn : ∀ p : B.P, 2 ≤ nm p) (hb : ∀ p : B.P, nm (bar p) = nm p) (f g : B.P → ℂ) (α : ℂ)
    (hα : -1 ≤ α.re) {F G : ℝ} (hf : ∀ p, ‖f p‖ ≤ F * (nm p : ℝ)) (hg : ∀ p, ‖g p‖ ≤ G * (nm p : ℝ)) (p : B.P) :
    ‖pw (sh f α) g p‖ ≤ F * G * (nm p : ℝ) ^ (3 : ℝ) := by
  have h1 := (norm_sh_le hn f α hα p).trans (mul_le_mul_of_nonneg_right (hf p) (Nat.cast_nonneg _))
  have h2 := hg (bar p)
  rw [hb] at h2
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pw, norm_mul]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)).trans (le_of_eq ?_)
  ring

lemma cutExp_comp_bar (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (l : B.P → ℂ) (Y : ℝ) :
    lengthTruncatedExponential (fun p => l (bar p)) Y = lengthTruncatedExponential l Y := by
  let e : (B.P →₀ ℕ) ≃ (B.P →₀ ℕ) := ⟨ArtinGaloisProofs.DenominatorFactorBound.mapDomainBar, ArtinGaloisProofs.DenominatorFactorBound.mapDomainBar,
    ArtinGaloisProofs.DenominatorFactorBound.bmap_bmap_eq_self hM hB, ArtinGaloisProofs.DenominatorFactorBound.bmap_bmap_eq_self hM hB⟩
  unfold lengthTruncatedExponential
  refine finsum_eq_of_bijective e e.bijective fun μ => ?_
  simp [e, ArtinGaloisProofs.DenominatorFactorBound.len_bmap_eq hM hB, ArtinGaloisProofs.DenominatorFactorBound.fact_bmap_eq hM hB, ArtinGaloisProofs.DenominatorFactorBound.mono_bmap_eq_mono_comp_bar hM hB]

lemma pw_sh_swap_bar (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (a a₁ : B.P → ℂ) (α : ℂ) :
    pw (sh a₁ α) a = fun p => pw (sh a α) a₁ (bar p) := by
  funext p
  obtain ⟨h1, h2, -, -⟩ := (hM B.toPlaces hB).1 p
  simp only [pw, sh, h1, h2]
  ring

lemma numReg_swap (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (a a₁ : B.P → ℂ) (α : ℂ) (Y : ℝ) :
    numReg (sh a₁ α) a Y = numReg (sh a α) a₁ Y := by
  rw [numReg, numReg, pw_sh_swap_bar hM hB a a₁, cutExp_comp_bar hM hB]

lemma denReg_swap (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (a a₁ : B.P → ℂ) (α : ℂ) (Y : ℝ) :
    denReg (sh a₁ α) a Y = denReg (sh a α) a₁ Y := by
  rw [denReg, denReg, pw_sh_swap_bar hM hB a a₁, cutExp_comp_bar hM hB]
  rw [show (-fun p => pw (sh a α) a₁ (bar p)) = fun p => (-pw (sh a α) a₁) (bar p) from rfl, cutExp_comp_bar hM hB]

lemma regularPairFactor_swap (W : TowerWithFamilies B) (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (Y : ℝ) (α : ℂ) (ξ ξ₁ : KindPoint B) :
    regularPairFactor W Y α ξ₁ ξ = regularPairFactor W Y α ξ ξ₁ := by
  simp only [regularPairFactor]
  rw [numReg_swap hM hB (hv W (hmL ξ)) (hv W (hmL ξ₁)), numReg_swap hM hB (hv W (kindPointMembers ξ)) (hv W (kindPointMembers ξ₁)),
    denReg_swap hM hB (hv W (hmL ξ)) (hv W (kindPointMembers ξ₁)), denReg_swap hM hB (hv W (kindPointMembers ξ)) (hv W (hmL ξ₁))]
  ring

end ArtinGaloisProofs.RegularSingularParts
