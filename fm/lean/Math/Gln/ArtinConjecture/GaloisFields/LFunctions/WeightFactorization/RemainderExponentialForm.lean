import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.GlobalExponentSum
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WeightFactorizationAssembly
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

section summ
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {Y : Set (Option B.Form)} (i : W.Fam) {h : ℕ}
  {ψ : Fin h → Option B.Form} (hM : MeanValueSeriesProperties.Mono) (hW : W.Ax c) (hY : IsFormClass₂ B c.R Y) (hψ : ∀ k, ψ k ∈ Y)

include hM hW hY hψ in
theorem summable_phi_mul_az (hι : 0 < W.ι i) (t : LineParameters h) : Summable fun p => W.φ p * az W ψ (lz W i t) (bar p) := by
  have hP := hW.pl
  have e : ∀ p, W.φ p * az W ψ (lz W i t) (bar p) = ∑ k, sh (ArtinGaloisProofs.WeightFamilyTotal.ak W ψ k) (lz W i t k) p := fun p => by
    simp only [az, Finset.sum_apply, Finset.mul_sum, sh, ((hM _ hP).1 p).2.1, ArtinGaloisProofs.WeightFamilyTotal.ak]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  refine summable_sum fun k _ => Summable.of_norm ?_
  refine (ArtinGaloisProofs.WeightFamilyTotal.summable_norm_sh_ak hM hW hY hψ k (by positivity : (0 : ℝ) < 2 * W.ι i)).congr fun p => ?_
  rw [ArtinGaloisProofs.WeightFamilyTotal.sh_norm hM hP _ (lz W i t k) p]
  simp [lz]

include hM hW hY hψ in
theorem summable_norm_cc_mul_ev (hι : 0 < W.ι i) (e₂ s : ℝ) (z : W.Pt i) (u : ℂ) (t : LineParameters h) :
    Summable fun e : B.P × ElementaryTermShape h × Fin 3 => ‖cc W c i ψ e₂ s z e * ev W i (fr e) u t‖ := by
  have hP := hW.pl
  set G : B.P → ℝ := fun p => ∑ k, ‖sh (ArtinGaloisProofs.WeightFamilyTotal.ak W ψ k) ((2 * W.ι i : ℝ) : ℂ) p‖ with hGdef
  have hG : Summable G := summable_sum fun k _ => ArtinGaloisProofs.WeightFamilyTotal.summable_norm_sh_ak hM hW hY hψ k (by positivity)
  have hG0 : ∀ p, 0 ≤ G p := fun p => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hG2 : Summable fun e : B.P × ElementaryTermShape h × Fin 3 => G e.1 := by
    have := summable_mul_of_summable_norm (f := G) (g := fun _ : ElementaryTermShape h × Fin 3 => (1 : ℝ))
      (hG.congr fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hG0 p)]) Summable.of_finite
    simpa using this
  have hF : Summable fun e : B.P × ElementaryTermShape h × Fin 3 =>
      if (nm e.1 : ℝ) ≤ s then ‖cc W c i ψ e₂ s z e * ev W i (fr e) u t‖ else 0 := by
    refine summable_of_ne_finset_zero (s := cut hM hP s ×ˢ Finset.univ) fun e he => ?_
    rw [if_neg]
    intro hle
    exact he (Finset.mem_product.2 ⟨(mem_cut hM hP s e.1).2 hle, Finset.mem_univ _⟩)
  refine (hF.add hG2).of_nonneg_of_le (fun _ => norm_nonneg _) fun e => ?_
  obtain ⟨p, q, j⟩ := e
  have hn1 : 1 ≤ nm p := by have := ((hM _ hP).1 p).2.2.2; omega
  by_cases hs : (nm p : ℝ) ≤ s
  · simp only [hs, if_true]; exact le_add_of_nonneg_right (hG0 p)
  · simp only [hs, if_false, zero_add]
    rcases q with k | q
    · refine le_trans ?_ (Finset.single_le_sum (f := fun k => ‖sh (ArtinGaloisProofs.WeightFamilyTotal.ak W ψ k) ((2 * W.ι i : ℝ) : ℂ) p‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ k))
      fin_cases j
      · simp only [shift_eq_mul_exp _ _ p hn1, cc, ind, bs, pc, ev1, lt_of_not_ge hs, if_true, ArtinGaloisProofs.WeightFamilyTotal.ak, norm_mul,
          Complex.norm_exp]
        have him : (Complex.log ((nm p : ℕ) : ℂ)).im = 0 := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_im]
        simp [lz, him]
      · simp [cc, ind, bs, pc, lt_of_not_ge hs]
      · simp [cc, ind, bs, pc, lt_of_not_ge hs]
    · have : cc W c i ψ e₂ s z (p, Sum.inr q, j) = 0 := by simp [cc, ind, hs]
      rw [this, zero_mul, norm_zero]; exact hG0 p
end summ


section fam
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form)

theorem tsum_cc (hM : MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (e₂ s : ℝ) (z : W.Pt i) (u : ℂ) (t : LineParameters h)
    (hsum : Summable fun e : B.P × ElementaryTermShape h × Fin 3 => ‖cc W c i ψ e₂ s z e * ev W i (fr e) u t‖) :
    ∑' e : B.P × ElementaryTermShape h × Fin 3, cc W c i ψ e₂ s z e * ev W i (fr e) u t = ∑' p, LocalExponent W c i ψ e₂ s z u t p := by
  rw [hsum.of_norm.tsum_prod' fun p => Summable.of_finite]
  refine tsum_congr fun p => ?_
  rw [tsum_fintype]
  exact place_sum W c i ψ p u t e₂ s z ((hM _ hP).1 p).2.2.2 ((hM _ hP).1 p).2.1

theorem pre_eq (hT : 0 < W.T i) (vdm : Bool) (j : ℤ) (e₄ : ℝ) (u : ℂ) (t : LineParameters h) :
    ((if vdm then (Matrix.vandermonde fun a => exp (lz W i t a)).det else 1) * ∏ a, exp (j * lz W i t a)) *
      ((W.T i ^ e₄ : ℝ) : ℂ) ^ lα W i t =
        ∑ σ, ArtinGaloisProofs.WeightFamilyTotal.cs vdm σ * ev W i (ArtinGaloisProofs.WeightFamilyTotal.ew W i vdm j e₄ σ) u t := by
  have hsw : ∀ σ, ev W i (ArtinGaloisProofs.WeightFamilyTotal.ew W i vdm j e₄ σ) u t =
      (∏ k, exp ((j : ℂ) * lz W i t k)) * (∏ k, exp (lz W i t k) ^ ArtinGaloisProofs.WeightFamilyTotal.es vdm σ k) *
        ((W.T i ^ e₄ : ℝ) : ℂ) ^ lα W i t := fun σ => by
    rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos hT e₄).ne'),
      ← Complex.ofReal_log (Real.rpow_pos_of_pos hT e₄).le, Real.log_rpow hT]
    simp only [← Complex.exp_nat_mul, ← Finset.prod_mul_distrib, ← Complex.exp_add, ← Complex.exp_sum, ev,
      ArtinGaloisProofs.WeightFamilyTotal.ew]
    congr 1
    push_cast
    simp only [neg_mul, Finset.sum_neg_distrib, zero_mul, neg_zero, add_mul, Finset.sum_add_distrib]
    ring
  rw [ArtinGaloisProofs.WeightFamilyTotal.vandermonde_det_exp_eq_sum_prod vdm, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hsw]; ring

theorem wt_eq (hM : MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (hT : 0 < W.T i) (vdm : Bool) (j : ℤ) (e₂ e₄ s : ℝ)
    (z : W.Pt i) (u : ℂ) (t : LineParameters h) (hs : Summable fun p => W.φ p * az W ψ (lz W i t) (bar p))
    (hsum : Summable fun e : B.P × ElementaryTermShape h × Fin 3 => ‖cc W c i ψ e₂ s z e * ev W i (fr e) u t‖) :
    WeightExpansionGrouping.RemainingWeight₂ W c i vdm ψ j e₂ e₄ s z u t =
      (∑ σ, ArtinGaloisProofs.WeightFamilyTotal.cs vdm σ * ev W i (ArtinGaloisProofs.WeightFamilyTotal.ew W i vdm j e₄ σ) u t) *
        exp (∑' e : B.P × ElementaryTermShape h × Fin 3, cc W c i ψ e₂ s z e * ev W i (fr e) u t) := by
  rw [tsum_cc W c i ψ hM hP e₂ s z u t hsum, ← expo W c i ψ hM hP e₂ s z u t hs, ← pre_eq W i hT vdm j e₄ u t,
    add_sub_assoc, Complex.exp_add]
  simp only [WeightExpansionGrouping.RemainingWeight₂, D]
  ring
end fam

end ArtinGaloisProofs.WeightFactorizationAssembly
