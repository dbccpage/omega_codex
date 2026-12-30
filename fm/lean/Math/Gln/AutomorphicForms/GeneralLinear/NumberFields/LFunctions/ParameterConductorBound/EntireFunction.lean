import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.EulerFactors.LFunctions.SparseMultiplicities

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms QuaternionForms.Cone LanglandsGroupTheory
open GaussianFoundations.SlidingFunctions.Consequences (transform)
open scoped Classical ComplexConjugate ContDiff

noncomputable section
namespace GeneralLinearForms.B
open GeneralLinearForms.SatakeSystemBackground LFun
namespace xi

theorem re_logElem (γ t : ℝ) {y : ℝ} (hy : y ≠ 0) : (logElem γ (t - y * I)).re =
    Real.log (y ^ 2 + (γ - t) ^ 2) / 2 + (t / γ - Real.log |γ|) := by
  have n : Real.log ‖(γ : ℂ) - (t - y * I)‖ = Real.log (y ^ 2 + (γ - t) ^ 2) / 2 := by
    rw [norm_eq_sqrt_sq_add_sq, Real.log_sqrt (by positivity)]
    simp [add_comm]
  rw [logElem, add_re, log_re, div_ofReal_re, ← n, lin]
  split_ifs with h
  · simp [h, norm_sub_rev]
  · have h' : (γ : ℂ) ≠ 0 := by exact_mod_cast h
    rw [one_sub_div h', norm_div, Real.log_div (norm_ne_zero_iff.2 fun e => hy (by simpa using congrArg im e)) (norm_ne_zero_iff.2 h')]
    simp; ring

theorem logKernel_eq_logElem_re_sub (γ t : ℝ) : lk (γ - t) = (logElem γ (up (4 + t * I))).re - (logElem γ (up (2 + t * I))).re := by
  have u (y : ℝ) (σ : ℂ) (h : σ = y + 1 / 2) : up (σ + t * I) = t - y * I := by
    rw [up, h]; linear_combination (-t : ℂ) * I_mul_I
  rw [u (7 / 2) 4 (by norm_num), u (3 / 2) 2 (by norm_num), re_logElem _ _ (by norm_num), re_logElem _ _ (by norm_num), lk,
    Real.log_div (by positivity) (by positivity)]
  norm_num; ring

end xi

theorem s_xi : St_xi := by
  intro b D r n μ β F hr ⟨_, _, B', A', hA⟩ hμ hβ hb
  obtain ⟨B, A, h⟩ := F.second
  have sp : Sparse fun γ => (((n γ : ℕ) : ℤ) : ℂ) := by simpa using F.sparse
  have pe {s : ℂ} (hs : s.re ≠ 1 / 2) : product (fun γ => n γ) (up s) = exp (logProd (fun γ => n γ) (up s)) := by
    simpa using sp.product_eq_exp (up_im hs)
  obtain ⟨x, y, c⟩ : ∃ x y : ℝ, B - B' = x + y * I := ⟨_, _, (re_add_im _).symm⟩
  refine ⟨Real.exp x, _, hβ, hμ, by simpa using hr, Real.exp_pos x, F.orderOne (A' - A) (-(y * I)), fun s hs => ?_,
    ⟨exp (-(y * I) + ((A' - A) - conj (A' - A))), by simp [norm_exp], fun s => ?_⟩, fun s hs => ?_, fun t => ?_, fun t => ?_⟩
  · by_contra k
    simp [pe k] at hs
  · have u : conj (up (1 - conj s)) = up s := by simp [up, map_ofNat]; ring
    simp only [map_mul, conj_product, u, ← exp_conj]
    rw [mul_left_comm, ← exp_add]
    congr 2; simp; ring
  · have s0 := slitPlane_ne_zero (slit hs).1
    have s1 := slitPlane_ne_zero (slit hs).2
    convert (hasSum_loc F.bound hs).cexp using 1
    · exact funext fun p => by rw [← hb p s (by linarith), factorAt_eq]; rfl
    · simp only [LFunctionData.L, SelbergMembership.ig, Multiset.prod_map_inv, Multiset.map_replicate, Multiset.prod_replicate]
      have q : ((Real.exp x : ℝ) : ℂ) ^ s = exp (x * s) := by
        rw [cpow_def_of_ne_zero (by simp), ← ofReal_log (Real.exp_pos x).le, Real.log_exp]
      have p : (s * (s - 1)) ^ r = exp (r * (log s + log (s - 1))) := by rw [exp_nat_mul, exp_add, exp_log s0, exp_log s1]
      simp only [ofReal_zero, zero_mul, sub_zero]
      rw [pe (by linarith), h s hs, hA s (by linarith), q, p, ← exp_neg]
      simp only [← exp_add, ← exp_sub]
      congr 1; linear_combination s * c
  · rw [← (Equiv.addRight t).summable_iff]
    simpa [Function.comp_def] using (F.sparse.shift (-t)).summable
  · have H (s : ℂ) := hasSum_re (F.sparse.summable_mul small_logElem (up s)).hasSum
    convert (H (4 + t * I)).sub (H (2 + t * I)) using 1
    · simp [xi.logKernel_eq_logElem_re_sub, mul_sub]
    · simp only
      rw [pe (by norm_num), pe (by norm_num)]
      simp [← exp_add, norm_exp, logProd]

end GeneralLinearForms.B
