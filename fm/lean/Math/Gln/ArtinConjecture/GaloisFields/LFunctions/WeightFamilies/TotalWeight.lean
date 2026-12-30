import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFamilies.ExponentialSums
import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.Selection
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ContDiff
noncomputable section
namespace ArtinGaloisProofs.WeightFamilyTotal
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

variable {h : ℕ} {B : Base} {c : Consts} {W : TowerWithFamilies B} {Y : Set (Option B.Form)} {i : W.Fam}

theorem lines (hT : Real.exp 8 ≤ W.T i) {y' : ℝ} (hy : 0 ≤ y') (hy' : y' ≤ c.y) :
    0 < W.ι i ∧ 0 ≤ 2 * y' + 2 * W.ι i ∧ 2 * y' + 2 * W.ι i ≤ 1 ∧ 0 < 3 * y' + W.ι i := by
  have hL : (8 : ℝ) ≤ W.𝓛 i := by
    have h := Real.log_le_log (Real.exp_pos 8) hT
    rwa [Real.log_exp] at h
  have hι : 0 < W.ι i := one_div_pos.2 (by linarith)
  have hι' : W.ι i ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hL
  have hϑ : c.ϑ ≤ 1 := by
    rw [Consts.ϑ, div_le_one (by positivity)]
    nlinarith [sq_nonneg (c.R : ℝ)]
  have : y' ≤ 1 / 20 := hy'.trans (by rw [Consts.y]; linarith)
  exact ⟨hι, by linarith, by linarith, by linarith⟩

theorem summable_norm_sq_sh_off_dt (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hW : W.Ax c) (hY : IsFormClass₂ B c.R Y) {o : Option B.Form} (ho : o ∈ Y) {x : ℝ} (hx : 0 < x) :
    Summable fun p => ‖sh (off W.S (dt B o)) x p‖ ^ 2 := by
  rcases hY with rfl | rfl
  · obtain ⟨π, rfl, hπ⟩ := ho
    exact hW.a4.summ π hπ x hx
  · rw [Set.mem_singleton_iff.1 ho]
    exact ArtinGaloisProofs.A6Triv.summable_norm_sh_phi_sq hW x hx fun p => ((hM _ hW.pl).1 p).2.2.2

theorem exists_bound_phi_and_off_dt (hW : W.Ax c) (hY : IsFormClass₂ B c.R Y) (hM : ArtinGalois.MeanValueSeriesProperties.Mono) :
    ∃ K, (∀ p, ‖W.φ p‖ ≤ K) ∧ ∀ o ∈ Y, ∀ p, ‖off W.S (dt B o) p‖ ≤ K := by
  obtain ⟨K, hK, hKφ⟩ := hW.a4.b41
  have hoff : ∀ (f : B.P → ℂ) p, ‖f p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ) → ‖off W.S f p‖ ≤ |K| := fun f p hp => by
    have h2 : (1 : ℝ) ≤ nm p := by exact_mod_cast le_trans one_le_two ((hM _ hW.pl).1 p).2.2.2
    have hϑ : -c.ϑ ≤ 0 := by rw [Consts.ϑ, neg_nonpos]; positivity
    unfold off; split
    · simp
    · refine hp.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans ?_)
      exact mul_le_of_le_one_right (abs_nonneg K) (Real.rpow_le_one_of_one_le_of_nonpos h2 hϑ)
  refine ⟨|K|, fun p => hoff _ p (hKφ p), fun o ho p => ?_⟩
  rcases hY with rfl | rfl
  · obtain ⟨π, rfl, hπ⟩ := ho
    exact hoff _ p (hK π hπ p)
  · rw [Set.mem_singleton_iff.1 ho]
    exact hoff _ p (hKφ p)

theorem summable_norm_sh_ak (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hW : W.Ax c) (hY : IsFormClass₂ B c.R Y) {ψ : Fin h → Option B.Form} (hψ : ∀ k, ψ k ∈ Y)
    (k : Fin h) {x : ℝ} (hx : 0 < x) : Summable fun p => ‖sh (ak W ψ k) (x : ℂ) p‖ := by
  have h1 := ArtinGaloisProofs.A6Triv.summable_norm_sh_phi_sq hW (x / 2) (half_pos hx) fun p => ((hM _ hW.pl).1 p).2.2.2
  have h2 := summable_norm_sq_sh_off_dt hM hW hY (hψ k) (half_pos hx)
  refine (h1.add h2).of_nonneg_of_le (fun p => norm_nonneg _) fun p => ?_
  obtain ⟨hbar, -, -, hp⟩ := (hM _ hW.pl).1 p
  have hn : (0 : ℝ) < nm p := by exact_mod_cast (by omega : 0 < nm p)
  have e : ((nm p : ℝ) ^ (-x)) = (nm p : ℝ) ^ (-(x / 2)) * (nm p : ℝ) ^ (-(x / 2)) := by
    rw [← Real.rpow_add hn]; congr 1; ring
  simp only [sh, ak, st, hbar, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega : 0 < nm p), Complex.neg_re,
    Complex.ofReal_re, RCLike.norm_conj, e]
  nlinarith [sq_nonneg (‖W.φ p‖ * (nm p : ℝ) ^ (-(x / 2)) - ‖off W.S (dt B (ψ k)) p‖ * (nm p : ℝ) ^ (-(x / 2))),
    sq_nonneg (‖W.φ p‖ * (nm p : ℝ) ^ (-(x / 2))), sq_nonneg (‖off W.S (dt B (ψ k)) p‖ * (nm p : ℝ) ^ (-(x / 2)))]

theorem theta_reg (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hW : W.Ax c) (hY : IsFormClass₂ B c.R Y) {ψ : Fin h → Option B.Form} (hψ : ∀ k, ψ k ∈ Y)
    {y' : ℝ} (u : ℂ) (hι : 0 < W.ι i) (hy : 0 ≤ y') :
    (∀ p, Measurable fun t => ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t p) ∧ ∃ M, ∀ t p, ‖ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t p‖ ≤ M := by
  obtain ⟨K, hKφ, hKψ⟩ := exists_bound_phi_and_off_dt hW hY hM
  refine ⟨fun p => ?_, (K + h * K) * 2, fun t p => ?_⟩
  · have h0 : (nm p : ℂ) ≠ 0 := by
      have := ((hM _ hW.pl).1 p).2.2.2
      exact_mod_cast (by omega : nm p ≠ 0)
    simp only [ArtinGalois.CoefficientwiseIntegralClaims.Θ, ArtinGalois.CoefficientwiseIntegralClaims.Θφ, ArtinGalois.CoefficientwiseIntegralClaims.Θψ, Pi.add_apply, Pi.sub_apply, sh, az, Finset.sum_apply, ArtinGalois.CoefficientwiseIntegralClaims.lυ,
      ArtinGalois.CoefficientwiseIntegralClaims.lz, ArtinGalois.CoefficientwiseIntegralClaims.lα, nm_cpow_neg_eq_exp hM hW.pl]
    exact Continuous.measurable (by fun_prop)
  · obtain ⟨-, -, -, h2⟩ := (hM _ hW.pl).1 p
    have h0 : 0 < nm p := by omega
    have h1 : (1 : ℝ) ≤ nm p := by exact_mod_cast h0
    have hn : ∀ z : ℂ, 0 ≤ z.re → ‖(nm p : ℂ) ^ (-z)‖ ≤ 1 := fun z hz => by
      rw [Complex.norm_natCast_cpow_of_pos h0]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by simpa using hz)
    have hA : ‖sh W.φ (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t) p‖ ≤ K := by
      rw [sh, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hn _ (by simp [ArtinGalois.CoefficientwiseIntegralClaims.lυ]; linarith))).trans (hKφ p)
    have hB : ‖sh (az W ψ (ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t)) (-(u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t)) p‖ ≤ h * K := by
      have hcard : (h : ℝ) * K = ∑ _k : Fin h, K := by simp
      simp only [sh, az, Finset.sum_apply, Finset.sum_mul]
      rw [hcard]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [mul_assoc, ← cpow_add _ _ (by exact_mod_cast h0.ne'), norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_
      · rw [← neg_add]
        exact hn _ (by simp [ArtinGalois.CoefficientwiseIntegralClaims.lυ, ArtinGalois.CoefficientwiseIntegralClaims.lz]; linarith)
      · simpa [st] using hKψ _ (hψ k) (bar p)
    have hC : ‖1 - (nm p : ℂ) ^ (-ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hn (ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t) (by simp [ArtinGalois.CoefficientwiseIntegralClaims.lα]; linarith)])
    have e : ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t p = (sh W.φ (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t) p +
        sh (az W ψ (ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t)) (-(u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t)) p) * (1 - (nm p : ℂ) ^ (-ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t)) := by
      simp only [ArtinGalois.CoefficientwiseIntegralClaims.Θ, ArtinGalois.CoefficientwiseIntegralClaims.Θφ, ArtinGalois.CoefficientwiseIntegralClaims.Θψ, Pi.add_apply, Pi.sub_apply, sh]
      ring
    rw [e, norm_mul]
    exact mul_le_mul ((norm_add_le _ _).trans (add_le_add hA hB)) hC (norm_nonneg _)
      (by linarith [norm_nonneg (sh W.φ (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t) p),
        norm_nonneg (sh (az W ψ (ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t)) (-(u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t)) p)])

section main
variable (hS : ArtinGalois.SelectionFamilyTruncation.Select) (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hW : W.Ax c) (hY : IsFormClass₂ B c.R Y)
include hS hM hW hY

theorem integral_weight_sum_exp_eq_sum_prod_sel1 {H : ℕ} (hT : Real.exp 8 ≤ W.T i) (vdm : Bool) {ψ : Fin h → Option B.Form} (hψ : ∀ k, ψ k ∈ Y)
    {η : Fin h → ℝ → ℂ} (hη : ∀ k, Test H 2 1 (η k)) (j : ℤ) (e₄ : ℝ) {ζ : ℝ → ℂ} (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) {y' : ℝ} (hy : 0 ≤ y') (hy' : y' ≤ c.y) (u : ℂ) {F : LineParameters h → ℂ} {N : Type} [Fintype N]
    (cx : N → ℂ) (ex : N → LineParameters h) (hF : ∀ t, WeightFinitePart W i vdm j e₄ y' u t * F t = ∑ x, cx x * E (cl W i y' u) (ex x) t) :
    Integrable (fun t => ArtinGalois.SelectionFamilyTruncation.QGz W i vdm ψ η j y' e₄ ζ u t * F t) ∧
    ∫ t, ArtinGalois.SelectionFamilyTruncation.QGz W i vdm ψ η j y' e₄ ζ u t * F t =
      ∑ x, cx x * ζ (ex x).1 * (η₀ (ex x).2.2 : ℂ) * ∏ k, selectedCoordinateValue (ak W ψ k) (η k) ((ex x).2.1 k) := by
  obtain ⟨hι, hz0, hz1, hα⟩ := lines (c := c) hT hy hy'
  have ha := fun k => summable_norm_sh_ak hM hW hY hψ k (x := 2 * y' + 2 * W.ι i) (by linarith)
  have e : ∀ t, ArtinGalois.SelectionFamilyTruncation.QGz W i vdm ψ η j y' e₄ ζ u t * F t = ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ *
      (wt (cl W i y' u) ζ η t * ((∑ x, cx x * E (cl W i y' u) (ex x) t) * DirichletSeriesProduct (cl W i y' u) (ak W ψ) t)) := fun t => by
    rw [QGz_eq W i vdm ψ η j hM hW.pl ((Real.exp_pos 8).trans_le hT) e₄ y' ζ u ha t, ← hF t]
    ring
  obtain ⟨hI, hE⟩ := sel hS hM hW.pl (cl W i y' u) hζ hζc le_rfl hη (fun _ => ⟨hz0, hz1⟩) hα (ak W ψ) ha cx ex
  refine ⟨(hI.const_mul _).congr (ae_of_all _ fun t => (e t).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, hE, inv_mul_cancel_left₀]
  exact pow_ne_zero _ (by simp [Real.pi_ne_zero])

theorem fam_gen {H : ℕ} (hT : Real.exp 8 ≤ W.T i) (vdm : Bool) {ψ : Fin h → Option B.Form} (hψ : ∀ k, ψ k ∈ Y)
    {η : Fin h → ℝ → ℂ} (hη : ∀ k, Test H 2 1 (η k)) (j : ℤ) (e₄ : ℝ) {ζ : ℝ → ℂ} (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) {M : ℝ} (hM' : ∀ ν, M < ν → ζ ν = 0) {y' : ℝ} (hy : 0 ≤ y') (hy' : y' ≤ c.y) (u : ℂ)
    {L : ℝ} (hL : Real.exp (M + 2 * (h * ((j : ℝ) + h)) + 2 * (h * H)) ≤ L) :
    ArtinGalois.CoefficientwiseIntegralClaims.Fam volume (ArtinGalois.SelectionFamilyTruncation.QGz W i vdm ψ η j y' e₄ ζ u) (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u) L := by
  obtain ⟨hm, hb⟩ := theta_reg hM hW hY hψ u (lines (c := c) hT hy hy').1 hy
  refine ⟨?_, hm, hb, fun μ hμ => ?_⟩
  · simpa using (integral_weight_sum_exp_eq_sum_prod_sel1 hS hM hW hY hT vdm hψ hη j e₄ hζ hζc hy hy' u (F := fun _ => 1) (cs vdm)
      (ew W i vdm j e₄) fun t => mul_one _).1
  obtain ⟨N, _, cx, ex, hlen, hF⟩ := (Sw_is_exponential_sum W i vdm j e₄ y' u).mul (mono_ex W i ψ hM hW.pl y' u μ)
  rw [(integral_weight_sum_exp_eq_sum_prod_sel1 hS hM hW hY hT vdm hψ hη j e₄ hζ hζc hy hy' u cx ex hF).2]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_contra hne
  simp only [mul_eq_zero, not_or, Finset.prod_eq_zero_iff, not_exists, not_and] at hne
  obtain ⟨⟨⟨-, hζne⟩, -⟩, hk⟩ := hne
  have h1 : (ex x).1 ≤ M := le_of_not_gt fun hlt => hζne (hM' _ hlt)
  have h2 : ∀ k, (ex x).2.1 k ≤ H := fun k => by
    refine le_of_not_gt fun hlt => hk k (Finset.mem_univ k) ?_
    refine (tsum_congr fun ν => ?_).trans tsum_zero
    have h5 : (1 : ℝ) ≤ len ν := by exact_mod_cast ((hM _ hW.pl).2.2.2.1 ν ν).2.1
    rw [test_out (hη k) (by linarith [Real.log_nonneg h5]), mul_zero]
  have h3 : ∑ k, (ex x).2.1 k ≤ h * (H : ℝ) := (Finset.sum_le_sum fun k _ => h2 k).trans_eq (by simp)
  have h4 : M + 2 * (h * ((j : ℝ) + h)) + 2 * (h * H) < Real.log (len μ) := by
    have hpos : (0 : ℝ) < len μ := by linarith [Real.exp_pos (M + 2 * (h * ((j : ℝ) + h)) + 2 * (h * H))]
    rw [Real.lt_log_iff_exp_lt hpos]
    linarith
  linarith [hlen x]

theorem qg0 {H : ℕ} (hT : Real.exp 8 ≤ W.T i) (vdm : Bool) {ψ : Fin h → Option B.Form} (hψ : ∀ k, ψ k ∈ Y)
    {η : Fin h → ℝ → ℂ} (hη : ∀ k, Test H 2 1 (η k)) (j : ℤ) {e₄ : ℝ} (he : 0 ≤ e₄) {ζ : ℝ → ℂ} (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) {y' : ℝ} (hy : 0 ≤ y') (hy' : y' ≤ c.y) (u : ℂ) :
    Integrable (ArtinGalois.SelectionFamilyTruncation.QGz W i vdm ψ η j y' e₄ ζ u) ∧
      ∫ t, ArtinGalois.SelectionFamilyTruncation.QGz W i vdm ψ η j y' e₄ ζ u t = ζ 0 * ss W.S vdm h ψ η j := by
  obtain ⟨hI, hE⟩ := integral_weight_sum_exp_eq_sum_prod_sel1 hS hM hW hY hT vdm hψ hη j e₄ hζ hζc hy hy' u (F := fun _ => 1) (cs vdm)
    (ew W i vdm j e₄) fun t => mul_one _
  simp only [mul_one] at hI hE
  refine ⟨hI, hE.trans ?_⟩
  have hlog : 0 ≤ Real.log (W.T i) := Real.log_nonneg ((Real.one_le_exp (by norm_num)).trans hT)
  have h0 : η₀ (-(e₄ * Real.log (W.T i))) = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith [mul_nonneg he hlog])
  have hFs : ∀ k (b : ℕ), selectedCoordinateValue (ak W ψ k) (η k) (-((j : ℝ) + b)) =
      SmoothedCoefficientSum (off W.S B.φ) (off W.S (dt B (ψ k))) (η k) ((j : ℝ) + b) := fun k b => by
    have ea : ak W ψ k = fun p => off W.S B.φ p * conj (off W.S (dt B (ψ k)) p) := funext fun p => by
      simp [ak, st, ((hM _ hW.pl).1 p).1, TowerWithFamilies.φ]
    rw [selectedCoordinateValue, SmoothedCoefficientSum, ← ea, tsum_eq_finsum (finite_support_mono_div_fact_mul hM hW.pl _ (fun y hy => test_out (hη k) hy) _)]
    exact finsum_congr fun μ => by rw [neg_add_eq_sub]
  simp only [ew, hFs, h0, Complex.ofReal_one, mul_one]
  rw [ss]
  cases vdm
  · simp [cs, es, mul_comm]
  · rw [if_pos rfl, Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Equiv.prod_comp σ (fun k => SmoothedCoefficientSum (off W.S B.φ) (off W.S (dt B (ψ k))) (η k) ((j : ℝ) + (es true σ k : ℕ)))]
    simp [cs, es]
    ring

end main

theorem len_sharp {n₀ r : ℕ} (hW : W.Ax c) (hT : Real.exp (8 * (hh B n₀ : ℝ) ^ 2) ≤ W.T i) {vdm : Bool}
    {ψ : Fin (hh B n₀) → Option B.Form} {η : Fin (hh B n₀) → ℝ → ℂ} {j : ℤ} (ha : Adm W i Y n₀ r vdm ψ η j) (M : ℝ) :
    Real.exp (M + 2 * (hh B n₀ * ((j : ℝ) + hh B n₀)) + 2 * (hh B n₀ * hh B n₀)) ≤
      Real.exp M * W.X i ^ (4 * (aa B : ℝ) + 9 / 2) := by
  obtain ⟨-, -, hj, -⟩ := ha
  have hT0 : 0 < W.T i := (Real.exp_pos _).trans_le hT
  have hL : 8 * (hh B n₀ : ℝ) ^ 2 ≤ Real.log (W.T i) := (Real.le_log_iff_exp_le hT0).2 hT
  have hX : 0 < W.X i := pow_pos hT0 _
  have hN : Real.log (W.T i) ≤ Real.log (W.X i) := by
    rw [TowerWithFamilies.X, Real.log_pow]
    refine le_mul_of_one_le_left (by linarith [sq_nonneg (hh B n₀ : ℝ)]) ?_
    exact_mod_cast (by unfold TowerWithFamilies.N; omega : 1 ≤ W.N)
  have hj' : (hh B n₀ : ℝ) * j ≤ 2 * ((aa B : ℝ) + 1) * Real.log (W.X i) := by
    have := mul_le_mul_of_nonneg_left hj (show (0 : ℝ) ≤ 40 * ((aa B : ℝ) + 1) by positivity)
    push_cast [hh] at this ⊢
    nlinarith
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add, Real.exp_le_exp]
  nlinarith

theorem len_le {n₀ r : ℕ} (hW : W.Ax c) (hT : Real.exp (8 * (hh B n₀ : ℝ) ^ 2) ≤ W.T i) {vdm : Bool}
    {ψ : Fin (hh B n₀) → Option B.Form} {η : Fin (hh B n₀) → ℝ → ℂ} {j : ℤ} (ha : Adm W i Y n₀ r vdm ψ η j) (M : ℝ) :
    Real.exp (M + 2 * (hh B n₀ * ((j : ℝ) + hh B n₀)) + 2 * (hh B n₀ * hh B n₀)) ≤ Real.exp M * W.X i ^ (A₁ B) := by
  refine (len_sharp hW hT ha M).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos M).le)
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by linarith [hW.T1 i])) ?_
  push_cast [A₁]
  linarith [(Nat.cast_nonneg (aa B) : (0 : ℝ) ≤ aa B)]

theorem weightFamilyBoundClaim_of_select (hS : ArtinGalois.SelectionFamilyTruncation.Select) : ArtinGalois.SelectionFamilyTruncation.WeightFamilyBoundClaim := fun hTo B c Y p _ hY _ => by
  refine ⟨0, fun e₂ _ => ⟨0, fun e₃ _ => ⟨0, fun e₄ _ => ⟨2, 0, fun W _ hW => ?_⟩⟩⟩⟩
  refine ⟨1, max (Real.exp 8) (Real.exp (8 * (hh B p.natDegree : ℝ) ^ 2)), one_pos, fun i hi vdm ψ η j ha ζ M y' u
    hζ hζc hM' _ hy hy' => ?_⟩
  exact fam_gen hS hTo.1.1 hW hY ((le_max_left _ _).trans hi) vdm (fun k => (ha.2.2.2 k).1)
    (fun k => (ha.2.2.2 k).2.2) j e₄ hζ hζc hM' hy hy' u (len_le hW ((le_max_right _ _).trans hi) ha M)

end ArtinGaloisProofs.WeightFamilyTotal

namespace ArtinGalois.SelectionFamilyTruncation

theorem weightFamilyBoundClaim_holds : WeightFamilyBoundClaim := ArtinGaloisProofs.WeightFamilyTotal.weightFamilyBoundClaim_of_select selectN_holds

theorem weightIntegralOfSelection_holds : WeightIntegralOfSelection := fun hTo hS B c Y p _ hY _ => by
  refine ⟨0, fun e₂ _ => ⟨0, fun e₃ _ => ⟨0, fun e₄ he => ⟨2, 0, fun W _ hW => ?_⟩⟩⟩⟩
  refine ⟨1, Real.exp 8, one_pos, fun i hi vdm ψ η j ha ζ y' u hζ hζc _ hy hy' => ?_⟩
  exact ArtinGaloisProofs.WeightFamilyTotal.qg0 hS hTo.1.1 hW hY hi vdm (fun k => (ha.2.2.2 k).1)
    (fun k => (ha.2.2.2 k).2.2) j he hζ hζc hy hy' u

end ArtinGalois.SelectionFamilyTruncation
