import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.FactorizationPieces
import Gln.ArtinConjecture.GaloisFields.Analysis.ContourShifts.CutoffContourIntegral
import Gln.ArtinConjecture.GaloisFields.Analysis.IntegralEstimates.LineShift
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ContDiff
noncomputable section
namespace ArtinGaloisProofs.WeightFamilyTotal
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.A9

variable {h : ℕ}

def E (c e t : LineParameters h) : ℂ := exp (-((e.1 : ℂ) * ((c.1 : ℂ) + t.1 * I)) -
  ∑ k, (e.2.1 k : ℂ) * ((c.2.1 k : ℂ) + t.2.1 k * I) - (e.2.2 : ℂ) * ((c.2.2 : ℂ) + t.2.2 * I))

theorem E_add (c e e' t : LineParameters h) : E c (e + e') t = E c e t * E c e' t := by
  simp only [E, ← Complex.exp_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, ofReal_add, add_mul,
    Finset.sum_add_distrib]
  congr 1
  ring

theorem E_zero (c t : LineParameters h) : E c 0 t = 1 := by simp [E]

theorem E_norm (c e t : LineParameters h) :
    ‖E c e t‖ = Real.exp (-(e.1 * c.1) - ∑ k, e.2.1 k * c.2.1 k - e.2.2 * c.2.2) := by
  simp [E, Complex.norm_exp, Complex.sub_re, Complex.re_sum]

theorem E_continuous (c e : LineParameters h) : Continuous (E c e) := by unfold E; fun_prop

def wt (c : LineParameters h) (ζ : ℝ → ℂ) (η : Fin h → ℝ → ℂ) (t : LineParameters h) : ℂ :=
  hat ζ ((c.1 : ℂ) + t.1 * I) * (∏ k, hat (η k) ((c.2.1 k : ℂ) + t.2.1 k * I)) * kk ((c.2.2 : ℂ) + t.2.2 * I)

theorem line_dec {f : ℝ → ℂ} (hc : Continuous f) (K : ℝ) (hK : ∀ t, ‖f t‖ ≤ K * (1 + t ^ 2)⁻¹) : Integrable f :=
  (integrable_inv_one_add_sq.const_mul K).mono' hc.aestronglyMeasurable (ae_of_all _ hK)

theorem sq_le_norm (x t : ℝ) : (1 + ‖(x : ℂ) + t * I‖) ^ (-2 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
  have h1 : |t| ≤ ‖(x : ℂ) + t * I‖ := by simpa using Complex.abs_im_le_norm ((x : ℂ) + t * I)
  rw [Real.rpow_neg (by positivity), Real.rpow_two]
  refine inv_anti₀ (by positivity) ?_
  nlinarith [sq_abs t, abs_nonneg t]

theorem hat_line {f : ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) (x : ℝ) :
    Integrable fun t : ℝ => hat f ((x : ℂ) + t * I) := by
  obtain ⟨K, hK⟩ := ArtinGaloisProofs.A6Cut.decay' hf hc 2 |x|
  have hK' := fun t : ℝ => hK ((x : ℂ) + t * I) (by simp)
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hK' 0)) (by positivity)
  refine line_dec ((ArtinGaloisProofs.A6Cut.hat_diff hf.continuous hc).continuous.comp (by fun_prop)) K fun t => ?_
  refine (hK' t).trans (mul_le_mul_of_nonneg_left ?_ hK0)
  exact_mod_cast sq_le_norm x t

theorem test_line {H r : ℕ} {f : ℝ → ℂ} (hT : ArtinGalois.HankelTransformContinuation.Test H r 1 f) (hr : 2 ≤ r) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Integrable fun t : ℝ => hat f ((x : ℂ) + t * I) := by
  have hs : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport f).trans hT.2.1)
  refine line_dec ((ArtinGaloisProofs.DeterminantLineShift.hat_differentiable hT.1.continuous hs).continuous.comp (by fun_prop))
    (ArtinGaloisProofs.DeterminantLineShift.LineShiftDecayConstant H r) fun t => ?_
  have h := ArtinGaloisProofs.DeterminantLineShift.hat_decay hT ((x : ℂ) + t * I) (by simpa using hx0) (by simpa using hx1)
  have h1 : |t| ≤ ‖(x : ℂ) + t * I‖ := by simpa using Complex.abs_im_le_norm ((x : ℂ) + t * I)
  have h2 : 1 + t ^ 2 ≤ (1 + ‖(x : ℂ) + t * I‖) ^ r := le_trans (by nlinarith [sq_abs t, abs_nonneg t])
    (pow_le_pow_right₀ (by linarith [norm_nonneg ((x : ℂ) + t * I)]) hr)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans h

theorem integrable_kk_line {x : ℝ} (hx : 0 < x) : Integrable fun t : ℝ => kk ((x : ℂ) + t * I) := by
  have e : (fun t : ℝ => kk ((x : ℂ) + t * I)) =
      fun t : ℝ => (-((x : ℂ) + t * I)⁻¹) * hat ArtinGaloisProofs.A6Cut.e₁ ((x : ℂ) + t * I) := by
    funext t
    rw [ArtinGaloisProofs.A6Cut.kk_eq_neg_hat_div (by simpa using hx)]
    ring
  rw [e]
  refine (hat_line ArtinGaloisProofs.A6Cut.e₁_smooth ArtinGaloisProofs.A6Cut.e₁_supp x).bdd_mul (c := x⁻¹) ?_ (ae_of_all _ fun t => ?_)
  · refine (Continuous.neg (Continuous.inv₀ (by fun_prop) fun t h => ?_)).aestronglyMeasurable
    have := congrArg Complex.re h
    simp at this
    linarith
  · rw [norm_neg, norm_inv]
    refine inv_anti₀ hx ?_
    simpa [abs_of_pos hx] using Complex.abs_re_le_norm ((x : ℂ) + t * I)

theorem wt_int {H r : ℕ} (c : LineParameters h) {ζ : ℝ → ℂ} {η : Fin h → ℝ → ℂ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hr : 2 ≤ r) (hη : ∀ k, ArtinGalois.HankelTransformContinuation.Test H r 1 (η k)) (hc : ∀ k, 0 ≤ c.2.1 k ∧ c.2.1 k ≤ 1) (hα : 0 < c.2.2) :
    Integrable (wt c ζ η) := by
  have h := ((Integrable.fintype_prod fun k => test_line (hη k) hr (hc k).1 (hc k).2)).mul_prod (integrable_kk_line hα)
  have h1 := (hat_line hζ hζc c.1).mul_prod h
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod, volume_pi]
  exact h1.congr (ae_of_all _ fun t => by simp only [wt]; ring)

theorem pi_tsum {ι : Type} : ∀ {h : ℕ} (f : Fin h → ι → ℂ), (∀ k, Summable fun n => ‖f k n‖) →
    Summable (fun n : Fin h → ι => ‖∏ k, f k (n k)‖) ∧ ∑' n : Fin h → ι, ∏ k, f k (n k) = ∏ k, ∑' n, f k n
  | 0, f, _ => ⟨Summable.of_finite, by simp⟩
  | h + 1, f, hf => by
    obtain ⟨hs, he⟩ := pi_tsum (fun k => f k.succ) fun k => hf k.succ
    let e := Fin.consEquiv fun _ : Fin (h + 1) => ι
    have eq : ∀ x : ι × (Fin h → ι), ∏ k, f k (e x k) = f 0 x.1 * ∏ k : Fin h, f k.succ (x.2 k) := fun x => by
      simp [e, Fin.prod_univ_succ]
    constructor
    · rw [← e.summable_iff]
      refine ((hf 0).mul_norm hs).congr fun x => ?_
      simp only [Function.comp_apply, eq]
    · rw [← e.tsum_eq, Fin.prod_univ_succ, ← he, tsum_mul_tsum_of_summable_norm (hf 0) hs]
      exact tsum_congr eq

variable {P : Places}

theorem countable_P (hP : P.HasBoundedNormMultiplicity) : Countable P.P := by
  obtain ⟨-, M, hM⟩ := hP
  refine Set.countable_univ_iff.1 (Set.Countable.mono (fun p _ => Set.mem_iUnion.2 ⟨nm p, rfl⟩)
    (Set.countable_iUnion fun m => (hM m).1.countable))

theorem cpow_exp (n : ℕ) (hn : 1 ≤ n) (z : ℂ) : (n : ℂ) ^ (-z) = exp (-((Real.log n : ℂ) * z)) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast (by omega : n ≠ 0)), Complex.natCast_log]
  congr 1
  ring

def DirichletSeriesProduct (c : LineParameters h) (a : Fin h → P.P → ℂ) (t : LineParameters h) : ℂ :=
  exp (∑ k, ∑' p, sh (a k) ((c.2.1 k : ℂ) + t.2.1 k * I) p)

theorem sh_norm (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) (a : P.P → ℂ) (z : ℂ) (p : P.P) :
    ‖sh a z p‖ = ‖sh a (z.re : ℂ) p‖ := by
  have h2 := ((hM P hP).1 p).2.2.2
  have h0 : 0 < nm p := by omega
  simp [sh, Complex.norm_natCast_cpow_of_pos h0]

theorem test_out {H : ℝ} {r : ℕ} {f : ℝ → ℂ} (hf : ArtinGalois.HankelTransformContinuation.Test H r 1 f) {y : ℝ} (hy : H < y) : f y = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm => absurd (hf.2.1 hm).2 (not_le.2 hy)

def selectedCoordinateValue (a : P.P → ℂ) (f : ℝ → ℂ) (m : ℝ) : ℂ :=
  ∑' μ : P.P →₀ ℕ, mono a μ / (fact μ : ℂ) * f (m + Real.log (len μ))

theorem finite_support_mono_div_fact_mul (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) (a : P.P → ℂ) {f : ℝ → ℂ} {H : ℝ} (hf : ∀ ν, H < ν → f ν = 0) (m : ℝ) :
    (Function.support fun μ : P.P →₀ ℕ => mono a μ / (fact μ : ℂ) * f (m + Real.log (len μ))).Finite := by
  refine ((hM P hP).2.1 (Real.exp (H - m))).2.subset fun μ hμ => ?_
  by_contra hn
  have h1 : (1 : ℝ) ≤ len μ := by exact_mod_cast ((hM P hP).2.2.2.1 μ μ).2.1
  have h2 : H - m < Real.log (len μ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact not_le.1 hn
  exact hμ (by simp [hf _ (by linarith : H < m + Real.log (len μ))])

set_option maxHeartbeats 800000 in
theorem sel (hS : ArtinGalois.SelectionFamilyTruncation.Select) (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) {H r : ℕ} (c : LineParameters h) {ζ : ℝ → ℂ} {η : Fin h → ℝ → ℂ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hr : 2 ≤ r) (hη : ∀ k, ArtinGalois.HankelTransformContinuation.Test H r 1 (η k))
    (hc : ∀ k, 0 ≤ c.2.1 k ∧ c.2.1 k ≤ 1) (hα : 0 < c.2.2) (a : Fin h → P.P → ℂ)
    (ha : ∀ k, Summable fun p => ‖sh (a k) (c.2.1 k : ℂ) p‖) {N : Type} [Fintype N] (cx : N → ℂ) (ex : N → LineParameters h) :
    Integrable (fun t => wt c ζ η t * ((∑ x, cx x * E c (ex x) t) * DirichletSeriesProduct c a t)) ∧
    ∫ t, wt c ζ η t * ((∑ x, cx x * E c (ex x) t) * DirichletSeriesProduct c a t) = (2 * Real.pi : ℂ) ^ (h + 2) *
      ∑ x, cx x * ζ (ex x).1 * (η₀ (ex x).2.2 : ℂ) * ∏ k, selectedCoordinateValue (a k) (η k) ((ex x).2.1 k) := by
  have := countable_P hP
  obtain ⟨-, -, -, hadd, hsh, -, -, hexp⟩ := hM P hP
  have hl : ∀ (t : LineParameters h) k, Summable fun p => ‖sh (a k) ((c.2.1 k : ℂ) + t.2.1 k * I) p‖ := fun t k =>
    (ha k).congr fun p => by rw [sh_norm hM hP _ ((c.2.1 k : ℂ) + t.2.1 k * I) p]; simp
  refine ⟨?_, ?_⟩
  · refine (wt_int c hζ hζc hr hη hc hα).mul_bdd
      (c := (∑ x, ‖cx x‖ * Real.exp (-((ex x).1 * c.1) - ∑ k, (ex x).2.1 k * c.2.1 k - (ex x).2.2 * c.2.2)) *
        Real.exp (∑ k, ∑' p, ‖sh (a k) (c.2.1 k : ℂ) p‖)) ?_ (ae_of_all _ fun t => ?_)
    · refine ((continuous_finsetSum _ fun x _ => (E_continuous c _).const_mul _).mul ?_).aestronglyMeasurable
      refine Complex.continuous_exp.comp (continuous_finsetSum _ fun k _ => continuous_tsum (fun p => ?_) (ha k)
        fun p t => le_of_eq (by rw [sh_norm hM hP _ ((c.2.1 k : ℂ) + t.2.1 k * I) p]; simp))
      have h0 : (nm p : ℂ) ≠ 0 := by
        have := ((hM P hP).1 p).2.2.2
        exact_mod_cast (by omega : nm p ≠ 0)
      exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl h0))
    · rw [norm_mul]
      refine mul_le_mul ((norm_sum_le _ _).trans_eq (by simp [E_norm])) ?_ (norm_nonneg _) (by positivity)
      rw [DirichletSeriesProduct, Complex.norm_exp, Real.exp_le_exp]
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
      refine (norm_tsum_le_tsum_norm (hl t k)).trans_eq (tsum_congr fun p => ?_)
      rw [sh_norm hM hP _ ((c.2.1 k : ℂ) + t.2.1 k * I) p]; simp
  · let cf : N × (Fin h → P.P →₀ ℕ) → ℂ := fun n => cx n.1 * ∏ k, (mono (a k) (n.2 k) / (fact (n.2 k) : ℂ))
    let ν : N × (Fin h → P.P →₀ ℕ) → ℝ := fun n => (ex n.1).1
    let m : N × (Fin h → P.P →₀ ℕ) → Fin h → ℝ := fun n k => (ex n.1).2.1 k + Real.log (len (n.2 k))
    let b : N × (Fin h → P.P →₀ ℕ) → ℝ := fun n => (ex n.1).2.2
    let fk : LineParameters h → Fin h → (P.P →₀ ℕ) → ℂ := fun t k μ => mono (sh (a k) ((c.2.1 k : ℂ) + t.2.1 k * I)) μ / (fact μ : ℂ)
    have hterm : ∀ t n, cf n * E c (ν n, m n, b n) t = cx n.1 * E c (ex n.1) t * ∏ k, fk t k (n.2 k) := fun t n => by
      have e : ((ν n, m n, b n) : LineParameters h) = ex n.1 + (0, (fun k => Real.log (len (n.2 k))), 0) := by
        ext <;> simp [ν, m, b]
      have e2 : E c (0, (fun k => Real.log (len (n.2 k))), 0) t =
          ∏ k, (len (n.2 k) : ℂ) ^ (-((c.2.1 k : ℂ) + t.2.1 k * I)) := by
        rw [Finset.prod_congr rfl fun k _ => cpow_exp _ (hadd (n.2 k) (n.2 k)).2.1 _, ← Complex.exp_sum]
        simp [E, Finset.sum_neg_distrib]
      simp only [e, E_add, e2, cf, fk, hsh, Finset.prod_div_distrib, Finset.prod_mul_distrib]
      ring
    have hfk : ∀ t k, Summable fun μ => ‖fk t k μ‖ := fun t k => by
      simpa [fk] using (hexp _ (hl t k)).2.summable
    have hn : ∀ t, Summable fun n => ‖cf n * E c (ν n, m n, b n) t‖ := fun t => by
      have h2 := (summable_prod_of_nonneg (f := fun n : N × (Fin h → P.P →₀ ℕ) =>
        ‖cx n.1 * E c (ex n.1) t‖ * ‖∏ k, fk t k (n.2 k)‖)
        (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
        ⟨fun x => by
          have h3 : Summable fun y : Fin h → P.P →₀ ℕ => ‖∏ k, fk t k (y k)‖ := (pi_tsum (fk t) (hfk t)).1
          have h4 := h3.mul_left ‖cx x * E c (ex x) t‖
          exact h4, Summable.of_finite⟩
      refine h2.congr fun n => ?_
      rw [hterm, norm_mul (cx n.1 * E c (ex n.1) t)]
    have hsum : ∀ t, ∑' n, cf n * E c (ν n, m n, b n) t = (∑ x, cx x * E c (ex x) t) * DirichletSeriesProduct c a t := fun t => by
      rw [(hn t).of_norm.tsum_prod, tsum_fintype, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [tsum_congr fun y => hterm t (x, y)]
      dsimp only
      rw [tsum_mul_left, (pi_tsum (fk t) (hfk t)).2, DirichletSeriesProduct, Complex.exp_sum]
      congr 1
      exact Finset.prod_congr rfl fun k _ => (hexp _ (hl t k)).1.tsum_eq
    have hs : Summable fun n => ‖cf n‖ * Real.exp (-(ν n * c.1) - ∑ k, m n k * c.2.1 k - b n * c.2.2) :=
      (hn 0).congr fun n => by rw [norm_mul, E_norm]
    have key := hS H r h ζ η c.1 c.2.2 c.2.1 _ cf ν b m hr hζ hζc hη hc hα hs
    have hLHS : ∀ t : LineParameters h, wt c ζ η t * ((∑ x, cx x * E c (ex x) t) * DirichletSeriesProduct c a t) =
        hat ζ ((c.1 : ℂ) + t.1 * I) * (∏ k, hat (η k) ((c.2.1 k : ℂ) + t.2.1 k * I)) * kk ((c.2.2 : ℂ) + t.2.2 * I) *
          ∑' n, cf n * exp (-((ν n : ℂ) * ((c.1 : ℂ) + t.1 * I)) -
            ∑ k, (m n k : ℂ) * ((c.2.1 k : ℂ) + t.2.1 k * I) - (b n : ℂ) * ((c.2.2 : ℂ) + t.2.2 * I)) := fun t => by
      rw [← hsum t]; rfl
    rw [integral_congr_ae (ae_of_all _ hLHS), key]
    congr 1
    let gk : N → Fin h → (P.P →₀ ℕ) → ℂ := fun x k μ =>
      mono (a k) μ / (fact μ : ℂ) * η k ((ex x).2.1 k + Real.log (len μ))
    have hgk : ∀ x k, Summable fun μ => ‖gk x k μ‖ := fun x k =>
      summable_of_hasFiniteSupport <| by
        refine (finite_support_mono_div_fact_mul hM hP (a k) (fun y hy => test_out (hη k) hy) ((ex x).2.1 k)).subset fun μ hμ => ?_
        simpa [gk] using hμ
    have hr' : ∀ n, cf n * ζ (ν n) * (∏ k, η k (m n k)) * (η₀ (b n) : ℂ) =
        cx n.1 * ζ (ex n.1).1 * (η₀ (ex n.1).2.2 : ℂ) * ∏ k, gk n.1 k (n.2 k) := fun n => by
      simp only [cf, ν, m, b, gk, Finset.prod_mul_distrib]
      ring
    have hrs : Summable fun n => ‖cf n * ζ (ν n) * (∏ k, η k (m n k)) * (η₀ (b n) : ℂ)‖ := by
      have h2 := (summable_prod_of_nonneg (f := fun n : N × (Fin h → P.P →₀ ℕ) =>
        ‖cx n.1 * ζ (ex n.1).1 * (η₀ (ex n.1).2.2 : ℂ)‖ * ‖∏ k, gk n.1 k (n.2 k)‖)
        (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
        ⟨fun x => by
          have h3 : Summable fun y : Fin h → P.P →₀ ℕ => ‖∏ k, gk x k (y k)‖ := (pi_tsum (gk x) (hgk x)).1
          have h4 := h3.mul_left ‖cx x * ζ (ex x).1 * (η₀ (ex x).2.2 : ℂ)‖
          exact h4, Summable.of_finite⟩
      exact h2.congr fun n => by rw [hr', norm_mul (cx n.1 * ζ (ex n.1).1 * (η₀ (ex n.1).2.2 : ℂ))]
    rw [hrs.of_norm.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [tsum_congr fun y => hr' (x, y)]
    dsimp only
    rw [tsum_mul_left, (pi_tsum (gk x) (hgk x)).2]
    rfl

end ArtinGaloisProofs.WeightFamilyTotal
