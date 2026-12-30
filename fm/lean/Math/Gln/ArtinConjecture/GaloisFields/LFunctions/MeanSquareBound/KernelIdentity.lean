import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanSquareBound.PolynomialGrowth
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal Topology
noncomputable section
namespace ArtinGaloisProofs.MeanSquareLineBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

lemma prod_exp {α P : Type} (F : α → P → ℂ) (l : List α) (h : ∀ a ∈ l, Summable (F a)) :
    (Summable fun p => (l.map fun a => F a p).sum) ∧
    (l.map fun a => exp (∑' p, F a p)).prod = exp (∑' p, (l.map fun a => F a p).sum) := by
  induction l with
  | nil => simp [summable_zero]
  | cons a l ih =>
    obtain ⟨s, e⟩ := ih fun b hb => h b (by simp [hb])
    have ha := h a (by simp)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact ⟨ha.add s, by rw [e, ← exp_add, ha.tsum_add s]⟩

variable {B : Base} (W : TowerWithFamilies B)

def pl2 (l l₁ : List (Ptc B)) : B.P → ℂ := fun p => hv W l p * conj (hv W l₁ p)

variable {W} {c : Consts} {i : W.Fam}

lemma placeNorm_pos_kernel (hp : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) : 0 < nm p := pow_pos (by linarith [hp.1 (pl p)]) _

lemma summable_norm_dat_mul_conj_dat (hA : W.Ax c) {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R) {x : ℂ} (hx : 0 < x.re) :
    Summable fun p : B.P => ‖W.dat π p * conj (W.dat π' p) * (nm p : ℂ) ^ (-x)‖ := by
  have e1 := hA.a4.summ π h (x.re / 2) (by linarith)
  have e2 := hA.a4.summ π' h' (x.re / 2) (by linarith)
  refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_) (e1.add e2)
  have hn := placeNorm_pos_kernel hA.pl p
  simp only [sh, norm_mul, Complex.norm_conj, Complex.norm_natCast_cpow_of_pos hn, neg_re, ofReal_re]
  have : (nm p : ℝ) ^ (-x.re) = (nm p : ℝ) ^ (-(x.re / 2)) * (nm p : ℝ) ^ (-(x.re / 2)) := by
    rw [← Real.rpow_add (by exact_mod_cast hn)]; ring_nf
  rw [this]
  nlinarith [sq_nonneg (‖W.dat π p‖ * (nm p : ℝ) ^ (-(x.re / 2)) - ‖W.dat π' p‖ * (nm p : ℝ) ^ (-(x.re / 2))),
    mul_nonneg (mul_nonneg (norm_nonneg (W.dat π p)) (norm_nonneg (W.dat π' p))) (sq_nonneg ((nm p : ℝ) ^ (-(x.re / 2))))]

lemma DH_cjL_eq_exp_tsum (hA : W.Ax c) (hM : MeanValueSeriesProperties.Mono) {l l₁ : List (Ptc B)} (hl : ∀ a ∈ l, B.rank a.1 ≤ c.R)
    (hl₁ : ∀ a ∈ l₁, B.rank a.1 ≤ c.R) {z : ℂ} (h : ∀ a ∈ l, ∀ b ∈ l₁, 0 < (z + a.2 + conj b.2).re) :
    Summable (fun p => ‖sh (pl2 W l l₁) z p‖) ∧ ContinuedListDirichletProduct W l (cjL l₁) z = exp (∑' p, sh (pl2 W l l₁) z p) := by
  set S : Ptc B → Ptc B → B.P → ℂ := fun a b p => W.dat a.1 p * conj (W.dat b.1 p) * (nm p : ℂ) ^ (-(z + a.2 + conj b.2))
  have hS : ∀ a ∈ l, ∀ b ∈ l₁, Summable (S a b) := fun a ha b hb =>
    (summable_norm_dat_mul_conj_dat hA (hl a ha) (hl₁ b hb) (h a ha b hb)).of_norm
  have hf : ∀ a ∈ l, ∀ b ∈ l₁, W.DL a.1 (B.star (B.star b.1)) (z + a.2 + conj b.2) = exp (∑' p, S a b p) := by
    intro a ha b hb
    rw [(hA.a4.star b.1).1, hA.a4.eq _ _ (hl a ha) (hl₁ b hb) _ (h a ha b hb), Places.D, pr]
    congr 1
    refine tsum_congr fun p => ?_
    simp only [sh, st, ((hM _ hA.pl).1 p).1, S]
    ring
  have h1 : ContinuedListDirichletProduct W l (cjL l₁) z = (l.map fun a => exp (∑' p, (l₁.map fun b => S a b p).sum)).prod := by
    unfold ContinuedListDirichletProduct
    congr 1
    refine List.map_congr_left fun a ha => ?_
    rw [← (prod_exp (S a) l₁ (hS a ha)).2]
    simp only [cjL, List.map_map]
    congr 1
    exact List.map_congr_left fun b hb => hf a ha b hb
  obtain ⟨s, e⟩ := prod_exp (fun a p => (l₁.map fun b => S a b p).sum) l fun a ha => (prod_exp (S a) l₁ (hS a ha)).1
  have hpt : ∀ p, (l.map fun a => (l₁.map fun b => S a b p).sum).sum = sh (pl2 W l l₁) z p := by
    intro p
    have hn : (nm p : ℂ) ≠ 0 := by exact_mod_cast (placeNorm_pos_kernel hA.pl p).ne'
    have harg : (nm p : ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; exact Real.pi_pos.ne
    have hS' : ∀ a b, S a b p = (W.dat a.1 p * (nm p : ℂ) ^ (-a.2) * (nm p : ℂ) ^ (-z)) * conj (W.dat b.1 p * (nm p : ℂ) ^ (-b.2)) := by
      intro a b
      have hc : conj ((nm p : ℂ) ^ (-b.2)) = (nm p : ℂ) ^ (-conj b.2) := by
        rw [← map_neg, Complex.cpow_conj _ _ harg, map_natCast]
      simp only [S, map_mul, hc, neg_add, Complex.cpow_add _ _ hn]
      ring
    simp only [sh, pl2, hv, Pi.list_sum_apply, List.map_map, Function.comp_def, hS', List.sum_map_mul_left, map_list_sum]
    rw [List.sum_map_mul_right, List.sum_map_mul_right]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  constructor
  · exact summable_norm_iff.2 (s.congr hpt)
  · rw [h1, e]; exact congrArg exp (tsum_congr hpt)

def logLengthCutoffWeight (L : ℝ) (μ : B.P →₀ ℕ) : ℝ := η₀ (Real.log (len μ) - L)

def GBd (G : ℂ → ℂ) : Prop := Differentiable ℂ G ∧ (∀ α : ℂ, 0 < α.re → kk α = G α / α) ∧
  ∀ (r : ℕ) (b : ℝ), ∃ K, ∀ α : ℂ, |α.re| ≤ b → ‖G α‖ ≤ K * (1 + ‖α‖) ^ (-(r : ℝ))

lemma norm_line (a t : ℝ) : |t| ≤ ‖(a : ℂ) + t * I‖ := by simpa using Complex.abs_im_le_norm ((a : ℂ) + t * I)

lemma int_G {G : ℂ → ℂ} (hG : GBd G) (σ : ℝ) (hσ : σ ≠ 0) :
    Integrable fun t : ℝ => G (σ + t * I) / ((σ : ℂ) + t * I) := by
  obtain ⟨K, hK⟩ := hG.2.2 2 |σ|
  have hne : ∀ t : ℝ, (σ : ℂ) + t * I ≠ 0 := fun t e => hσ (by simpa using congrArg Complex.re e)
  refine Integrable.mono' (int_f.const_mul (max K 0 / |σ|))
    ((hG.1.continuous.comp (by fun_prop)).div (by fun_prop) hne).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have h1 : |σ| ≤ ‖(σ : ℂ) + t * I‖ := by simpa using Complex.abs_re_le_norm ((σ : ℂ) + t * I)
  have h2 := hK ((σ : ℂ) + t * I) (by simp)
  have h3 := rpow_le_f ((σ : ℂ) + t * I) (k := -((2 : ℕ) : ℝ)) (by norm_num)
  simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_add, mul_one, mul_zero, add_zero] at h3
  rw [norm_div, div_mul_eq_mul_div]
  refine div_le_div₀ (mul_nonneg (le_max_right _ _) (f_pos t).le) ?_ (abs_pos.2 hσ) h1
  exact (h2.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity))).trans
    (mul_le_mul_of_nonneg_left h3 (le_max_right _ _))

lemma kernel_id (hA : W.Ax c) (hM : MeanValueSeriesProperties.Mono) (hcut : ∀ m σ : ℝ, 0 < m → 0 < σ →
      (η₀ (-Real.log m) : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, (m : ℂ) ^ ((σ : ℂ) + t * I) * kk (σ + t * I))
    {G : ℂ → ℂ} (hG : GBd G) {l l₁ : List (Ptc B)} (hl : ∀ a ∈ l, B.rank a.1 ≤ c.R) (hl₁ : ∀ a ∈ l₁, B.rank a.1 ≤ c.R)
    (h : ∀ a ∈ l, ∀ b ∈ l₁, 0 < (1 + a.2 + conj b.2).re) {L₀ L₁ : ℝ} (hL : L₀ ≤ L₁) (J : Finset (B.P →₀ ℕ))
    (hJ : ∀ μ : B.P →₀ ℕ, Real.log (len μ) < L₁ + 1 → μ ∈ J) :
    ∑ μ ∈ J, ((logLengthCutoffWeight L₁ μ - logLengthCutoffWeight L₀ μ : ℝ) : ℂ) * mono (pl2 W l l₁) μ / fact μ =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, ExpSlopeProduct G L₀ L₁ ((1 : ℝ) + t * I) * ContinuedListDirichletProduct W l (cjL l₁) ((1 : ℝ) + t * I) := by
  obtain ⟨-, -, -, hlen, hsh, -, -, hexp⟩ := hM _ hA.pl
  have hre : ∀ t : ℝ, ∀ a ∈ l, ∀ b ∈ l₁, 0 < (((1 : ℝ) : ℂ) + t * I + a.2 + conj b.2).re := by
    intro t a ha b hb; simpa using h a ha b hb
  set zz : ℝ → ℂ := fun t => ((1 : ℝ) : ℂ) + t * I with hzz
  set kG : ℝ → ℂ := fun t => ExponentialDifference L₀ L₁ (zz t) * (G (zz t) / zz t)
  set F : (B.P →₀ ℕ) → ℝ → ℂ := fun μ t => kG t * (mono (sh (pl2 W l l₁) (zz t)) μ / fact μ)
  have hn : ∀ μ : B.P →₀ ℕ, (0 : ℝ) < len μ := fun μ => by
    have := (hlen μ μ).2.1; exact_mod_cast this
  have hEm : ∀ t, ‖ExponentialDifference L₀ L₁ (zz t)‖ ≤ Real.exp L₁ + Real.exp L₀ := by
    intro t; refine (norm_sub_le _ _).trans (le_of_eq ?_)
    simp [hzz, norm_exp]
  have hEc : Continuous (ExponentialDifference L₀ L₁) := by unfold ExponentialDifference; fun_prop
  have hzc : Continuous zz := by fun_prop
  have hkG : Integrable kG := (int_G hG 1 one_ne_zero).bdd_mul
    (hEc.comp hzc).aestronglyMeasurable (Eventually.of_forall hEm)
  have hnorm : ∀ μ t, ‖F μ t‖ = ‖kG t‖ * (‖mono (sh (pl2 W l l₁) 1) μ‖ / (fact μ : ℝ)) := by
    intro μ t
    simp only [F, hsh, norm_mul, norm_div, Complex.norm_natCast]
    rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hn μ), Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hn μ)]
    simp [hzz]
  have hFm : ∀ μ, Integrable (F μ) := by
    intro μ
    refine Integrable.mono' (hkG.norm.mul_const (‖mono (sh (pl2 W l l₁) 1) μ‖ / (fact μ : ℝ))) ?_
      (Eventually.of_forall fun t => (hnorm μ t).le)
    refine hkG.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
    simp only [hsh]
    refine (continuous_const.mul (Continuous.const_cpow hzc.neg ?_)).div_const _
    exact Or.inl (by exact_mod_cast (hn μ).ne')
  have hsum : Summable fun μ => ∫ t, ‖F μ t‖ := by
    simp only [hnorm, integral_const_mul, integral_mul_const]
    exact ((hexp _ (DH_cjL_eq_exp_tsum hA hM hl hl₁ h).1).2.summable).mul_left _
  have hw : ∀ μ : B.P →₀ ℕ, ((logLengthCutoffWeight L₁ μ - logLengthCutoffWeight L₀ μ : ℝ) : ℂ) * mono (pl2 W l l₁) μ / fact μ =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t, F μ t := by
    intro μ
    have hc : ∀ L : ℝ, (logLengthCutoffWeight L μ : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, exp (L * zz t) * (len μ : ℂ) ^ (-zz t) * (G (zz t) / zz t) := by
      intro L
      have h1 := hcut (Real.exp L / len μ) 1 (div_pos (Real.exp_pos _) (hn μ)) one_pos
      rw [show -Real.log (Real.exp L / len μ) = Real.log (len μ) - L by
        rw [Real.log_div (Real.exp_pos _).ne' (hn μ).ne', Real.log_exp]; ring] at h1
      rw [logLengthCutoffWeight, h1]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [hG.2.1 _ (by simp), Complex.cpow_def_of_ne_zero (by exact_mod_cast (div_pos (Real.exp_pos _) (hn μ)).ne'),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast (hn μ).ne'), ← Complex.ofReal_log (div_pos (Real.exp_pos _) (hn μ)).le,
        Real.log_div (Real.exp_pos _).ne' (hn μ).ne', Real.log_exp, show ((len μ : ℕ) : ℂ) = (((len μ : ℕ) : ℝ) : ℂ) by simp,
        ← Complex.ofReal_log (hn μ).le, ← Complex.exp_add]
      congr 2
      simp only [zz, push_cast]
      ring
    have hi : ∀ L : ℝ, Integrable fun t : ℝ => exp (L * zz t) * (len μ : ℂ) ^ (-zz t) * (G (zz t) / zz t) := by
      intro L
      refine (int_G hG 1 one_ne_zero).bdd_mul (c := Real.exp L * (len μ : ℝ) ^ (-1 : ℝ)) ?_ (Eventually.of_forall fun t => ?_)
      · exact ((Continuous.cexp (by fun_prop)).mul (Continuous.const_cpow hzc.neg (Or.inl (by exact_mod_cast (hn μ).ne')))).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hn μ), norm_exp]; simp [hzz]
    rw [ofReal_sub, hc, hc, ← mul_sub, ← integral_sub (hi L₁) (hi L₀), mul_div_assoc, mul_assoc, ← integral_mul_const]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [F, kG, hsh, ExponentialDifference]
    ring
  haveI hcP : Countable B.P := by
    rw [← Set.countable_univ_iff]
    obtain ⟨M, hM'⟩ := hA.pl.2
    have : (Set.univ : Set B.P) = ⋃ m : ℕ, {p | nm p = m} := by ext p; simp
    rw [this]
    exact Set.countable_iUnion fun m => (hM' m).1.countable
  rw [← tsum_eq_sum (L := SummationFilter.unconditional _) (f := fun μ : B.P →₀ ℕ => ((logLengthCutoffWeight L₁ μ - logLengthCutoffWeight L₀ μ : ℝ) : ℂ) * mono (pl2 W l l₁) μ / fact μ) (s := J)]
  · simp only [hw, tsum_mul_left]
    rw [integral_tsum_of_summable_integral_norm hFm hsum]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have hh := DH_cjL_eq_exp_tsum hA hM hl hl₁ (hre t)
    simp only [F, kG, tsum_mul_left]
    rw [(hexp _ hh.1).1.tsum_eq, hh.2, Ph_eq_of_ne_zero G L₀ L₁ (z := zz t) (fun e => by simpa [hzz] using congrArg Complex.re e)]
  · intro μ hμ
    have : L₁ + 1 ≤ Real.log (len μ) := not_lt.1 fun hlt => hμ (hJ μ hlt)
    simp [logLengthCutoffWeight, eta_zero (show 1 ≤ Real.log (len μ) - L₁ by linarith), eta_zero (show 1 ≤ Real.log (len μ) - L₀ by linarith)]

end ArtinGaloisProofs.MeanSquareLineBound
