import Gln.ForMathlib.Algebra.RealProducts
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Density.PrimeSums
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.RayGroups
import Gln.ForMathlib.NumberTheory.LSeries.EulerProductMonomials

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory AnalyticNumberTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def rayLSeries (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) (s : ℝ) : ℂ :=
  ∑' d : {d : IdealGroup K // d ∈ coprimeIdeals m ∧ IsIntegralIdeal d}, ((idealLift χ d.1 : ℂˣ) : ℂ) * ((idealAbsNorm d.1 ^ (-s) : ℝ) : ℂ)

def zeroExtension (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) (v : NonzeroPrime K) : ℂ := if v.asIdeal ∣ m then 0 else (χ v : ℂ)

def eulerTerm (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) (s : ℝ) (v : NonzeroPrime K) : ℂ := zeroExtension m χ v * ((primeNorm v ^ (-s) : ℝ) : ℂ)

theorem norm_zeroExtension_le (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ)
    (hχ : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → ‖(χ v : ℂ)‖ = 1) (v : NonzeroPrime K) : ‖zeroExtension m χ v‖ ≤ 1 := by
  unfold zeroExtension; split <;> simp [*]

theorem zeroExtension_one (m : Ideal (𝓞 K)) : zeroExtension m 1 = primeIndicator fun v => ¬ v.asIdeal ∣ m := by
  funext v; by_cases h : v.asIdeal ∣ m <;> simp [zeroExtension, primeIndicator_apply, h]

theorem expMonomial_primeNorm_rpow (s : ℝ) (f : NonzeroPrime K →₀ ℕ) :
    expMonomial (fun v => ((primeNorm v ^ (-s) : ℝ) : ℂ)) f = ((idealAbsNorm (ofExponents f) ^ (-s) : ℝ) : ℂ) := by
  rw [idealAbsNorm_ofExponents, expMonomial, Finsupp.prod, Finsupp.prod,
    ← Real.finsetProd_rpow _ _ fun v _ => pow_nonneg (primeNorm_pos v).le _, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (primeNorm_pos v).le,
    ← Real.rpow_mul (primeNorm_pos v).le, mul_comm]

theorem norm_eulerTerm_le (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) (hχ : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → ‖(χ v : ℂ)‖ = 1)
    (s : ℝ) (v : NonzeroPrime K) : ‖eulerTerm m χ s v‖ ≤ primeNorm v ^ (-s) := by
  have h0 : 0 ≤ primeNorm v ^ (-s) := Real.rpow_nonneg (primeNorm_pos v).le _
  rw [eulerTerm, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_left h0 (norm_zeroExtension_le m χ hχ v)

theorem summable_norm_expMonomial_eulerTerm (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) (hχ : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → ‖(χ v : ℂ)‖ = 1)
    (s : ℝ) (hs : 1 < s) : Summable fun f : NonzeroPrime K →₀ ℕ => ‖expMonomial (eulerTerm m χ s) f‖ := by
  have hS : Summable fun f : NonzeroPrime K →₀ ℕ => idealAbsNorm (ofExponents f) ^ (-s) :=
    (summable_idealAbsNorm_rpow s hs).comp_injective (i := fun f : NonzeroPrime K →₀ ℕ => (⟨ofExponents f, isIntegralIdeal_ofExponents f⟩ : {d : IdealGroup K // IsIntegralIdeal d}))
      fun f g h => by
        rw [← toExponents_ofExponents f, ← toExponents_ofExponents g]
        exact congrArg (fun d : {d : IdealGroup K // IsIntegralIdeal d} => toExponents d.1) h
  refine hS.of_nonneg_of_le (fun _ => norm_nonneg _) fun f => ?_
  have h1 : idealAbsNorm (ofExponents f) ^ (-s) = ∏ v ∈ f.support, (primeNorm v ^ (-s)) ^ f v := by
    have := congrArg Complex.re (expMonomial_primeNorm_rpow s f)
    simpa [expMonomial, Finsupp.prod, ← Complex.ofReal_pow, ← Complex.ofReal_prod] using this.symm
  rw [h1, expMonomial, Finsupp.prod, norm_prod]
  refine prod_le_prod_of_nonneg (fun v _ => norm_nonneg _) fun v _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_eulerTerm_le m χ hχ s v) _

theorem tsum_expMonomial_eulerTerm (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) (s : ℝ) :
    ∑' f, expMonomial (eulerTerm m χ s) f = rayLSeries m χ s := by
  let g : {d : IdealGroup K // d ∈ coprimeIdeals m ∧ IsIntegralIdeal d} → (NonzeroPrime K →₀ ℕ) := fun d => toExponents d.1
  have hg : Function.Injective g := fun d e h => Subtype.ext <| by
    rw [← ofExponents_toExponents d.1 d.2.2, ← ofExponents_toExponents e.1 e.2.2]; exact congrArg ofExponents h
  have hr : Function.support (expMonomial (eulerTerm m χ s)) ⊆ Set.range g := fun f hf => by
    refine ⟨⟨ofExponents f, (mem_coprimeIdeals m _).2 fun v hv => ?_, isIntegralIdeal_ofExponents f⟩, toExponents_ofExponents f⟩
    rw [ord_ofExponents]
    by_contra hne
    refine hf (Finset.prod_eq_zero (i := v) (Finsupp.mem_support_iff.2 fun h => hne (by simp [h])) ?_)
    simp only [eulerTerm, zeroExtension, if_pos hv, zero_mul]
    exact zero_pow fun h => hne (by simp [h])
  rw [← hg.tsum_eq hr, rayLSeries]
  refine tsum_congr fun d => ?_
  have hd : ofExponents (g d) = d.1 := ofExponents_toExponents d.1 d.2.2
  rw [← hd, ← expMonomial_primeNorm_rpow, coe_idealLift_ofExponents]
  simp only [expMonomial, Finsupp.prod, ← Finset.prod_mul_distrib, ← mul_pow]
  refine Finset.prod_congr rfl fun v hv => ?_
  have hv' : ¬ v.asIdeal ∣ m := fun h => by
    have h0 := (mem_coprimeIdeals m _).1 d.2.1 v h
    rw [← hd, ord_ofExponents] at h0
    exact Finsupp.mem_support_iff.1 hv (by exact_mod_cast h0)
  simp [eulerTerm, zeroExtension, hv']

def logRayLSeries (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) (s : ℝ) : ℂ := ∑' v, -Complex.log (1 - eulerTerm m χ s v)

theorem exp_logRayLSeries (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) (hχ : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → ‖(χ v : ℂ)‖ = 1)
    (s : ℝ) (hs : 1 < s) : Complex.exp (logRayLSeries m χ s) = rayLSeries m χ s :=
  (exp_tsum_neg_log_eq_tsum_expMonomial _ (summable_norm_expMonomial_eulerTerm m χ hχ s hs)).trans (tsum_expMonomial_eulerTerm m χ s)

theorem continuousOn_logRayLSeries (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ)
    (hχ : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → ‖(χ v : ℂ)‖ = 1) : ContinuousOn (logRayLSeries m χ) (Set.Ioi 1) := by
  intro s hs
  have hs' : 1 < s := hs
  let t := (1 + s) / 2
  have ht : 1 < t := by simp only [t]; linarith
  have hts : t < s := by simp only [t]; linarith
  refine ((ContinuousOn.continuousAt ?_ (Ioi_mem_nhds hts))).continuousWithinAt
  refine continuousOn_tsum (fun v => ?_) ((summable_primeNorm_rpow t ht).mul_left (3 / 2)) fun v x hx => ?_
  · refine ContinuousOn.neg ?_
    refine ContinuousOn.clog ?_ fun x hx => ?_
    · refine continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_))
      exact continuousOn_const.rpow continuousOn_id.neg fun x _ => Or.inl (primeNorm_pos v).ne'
    · refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
      have := (Complex.re_le_norm (eulerTerm m χ x v)).trans ((norm_eulerTerm_le m χ hχ x v).trans
        (primeNorm_rpow_neg_le_half v x (ht.trans hx)))
      simp only [Complex.sub_re, Complex.one_re]
      linarith
  · have h1 := norm_eulerTerm_le m χ hχ x v
    have h2 := h1.trans (primeNorm_rpow_neg_le_half v x (ht.trans hx))
    have h3 := Complex.norm_log_one_add_half_le_self (z := -eulerTerm m χ x v) (by simpa using h2)
    rw [norm_neg, ← sub_eq_add_neg] at h3
    rw [norm_neg]
    linarith [h1.trans (primeNorm_rpow_neg_anti v (le_of_lt hx))]

theorem boundedNearOne_logRayLSeries_sub (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ)
    (hχ : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → ‖(χ v : ℂ)‖ = 1) :
    BoundedNearOne fun s => logRayLSeries m χ s - primeSum (zeroExtension m χ) s := by
  refine ⟨∑' v : NonzeroPrime K, primeNorm v ^ (-(2 : ℝ)), eventually_mem_nhdsWithin.mono fun s (hs : 1 < s) => ?_⟩
  have hf : Summable fun v => eulerTerm m χ s v :=
    .of_norm ((summable_primeNorm_rpow s hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun v => norm_eulerTerm_le m χ hχ s v)
  show ‖logRayLSeries m χ s - ∑' v, eulerTerm m χ s v‖ ≤ _
  rw [logRayLSeries, ← (hf.clog_one_sub.neg).tsum_sub hf]
  refine tsum_of_norm_bounded (summable_primeNorm_rpow 2 one_lt_two).hasSum fun v => ?_
  have h1 := norm_eulerTerm_le m χ hχ s v
  have h2 := h1.trans (primeNorm_rpow_neg_le_half v s hs)
  have h3 := Complex.norm_log_one_add_sub_self_le (z := -eulerTerm m χ s v) (by rw [norm_neg]; linarith)
  rw [← norm_neg, norm_neg (eulerTerm m χ s v), ← sub_eq_add_neg] at h3
  have h4 : (1 - ‖eulerTerm m χ s v‖)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by norm_num; linarith)
  have h5 : ‖eulerTerm m χ s v‖ ^ 2 ≤ primeNorm v ^ (-(2 : ℝ)) := by
    rw [show -(2 : ℝ) = -1 * (2 : ℕ) by norm_num, Real.rpow_mul (primeNorm_pos v).le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans (primeNorm_rpow_neg_anti v hs.le)) 2
  calc ‖-Complex.log (1 - eulerTerm m χ s v) - eulerTerm m χ s v‖
      = ‖-(Complex.log (1 - eulerTerm m χ s v) - -eulerTerm m χ s v)‖ := by congr 1; ring
    _ ≤ ‖eulerTerm m χ s v‖ ^ 2 * (1 - ‖eulerTerm m χ s v‖)⁻¹ / 2 := h3
    _ ≤ primeNorm v ^ (-(2 : ℝ)) := by nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg ‖eulerTerm m χ s v‖)]

theorem exists_log_rayLSeries (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) (hχ : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → ‖(χ v : ℂ)‖ = 1) :
    ∃ G : ℝ → ℂ, ContinuousOn G (Set.Ioi 1) ∧ (∀ s, 1 < s → Complex.exp (G s) = rayLSeries m χ s) ∧
      BoundedNearOne fun s => G s - primeSum (zeroExtension m χ) s :=
  ⟨logRayLSeries m χ, continuousOn_logRayLSeries m χ hχ, fun s hs => exp_logRayLSeries m χ hχ s hs,
    boundedNearOne_logRayLSeries_sub m χ hχ⟩

end ClassFieldTheory
