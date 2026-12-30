import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.EntireFunction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.AnalyticConductorRatio

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms QuaternionForms.Cone LanglandsGroupTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground LFun GeneralLinearForms.B.euler GeneralLinearForms.SelbergMembership
namespace xi

theorem logKernel_eq_re_logElem_sub (γ : ℝ) {σ : ℝ} (h : 2 ≤ σ) : lk σ γ = (logElem γ (up (σ + 2))).re - (logElem γ (up σ)).re := by
  have u (y : ℝ) (s : ℂ) (h : s = y + 1 / 2) : up s = (0 : ℝ) - y * I := by
    rw [up, h]; simp; ring
  have : 0 < σ - 1 / 2 := by linarith
  rw [u (σ + 3 / 2) _ (by push_cast; ring), u (σ - 1 / 2) σ (by simp), B.xi.re_logElem _ _ (by positivity), B.xi.re_logElem _ _ this.ne', lk,
    Real.log_div (by positivity) (by positivity)]
  norm_num; ring

theorem euler {β : Nat.Primes → Multiset ℂ} {D : ℕ} {L : ℝ → ℂ} (hβ : ∀ p, (β p).card ≤ D ∧ ∀ z ∈ β p, z ≠ 0 ∧ ‖z‖ ≤ 1)
    (h : ∀ σ ≥ (2 : ℝ), HasProd (fun p : Nat.Primes => (eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-σ : ℂ)))⁻¹) (L σ)) : Tendsto (fun σ => ‖L σ‖) atTop (𝓝 1) := by
  have S : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-2 : ℝ) := Nat.Primes.summable_rpow.2 (by norm_num)
  have t : Tendsto (fun σ : ℝ => 2 * ((∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-2 : ℝ)) * 2 ^ (2 - σ)) * D) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using ((((tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_atBot_add_const_left _ 2 tendsto_neg_atTop_atBot)).const_mul _).const_mul 2).mul_const (D : ℝ)
  have k (σ) (hs : σ ≥ 2) : HasAbsLogNormLe (2 * ((∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-2 : ℝ)) * 2 ^ (2 - σ)) * D) (L σ) := by
    refine (isClosed_Icc.preimage continuous_norm).mem_of_tendsto (h σ hs) (.of_forall fun T => ?_)
    refine HasAbsLogNormLe.mono (c := 2 * ((∑ p ∈ T, ((p : ℕ) : ℝ) ^ (-2 : ℝ)) * 2 ^ (2 - σ)) * D) ?_ (by gcongr; exact S.sum_le_tsum T fun _ _ => by positivity)
    induction T using Finset.induction_on with
    | empty => simp [HasAbsLogNormLe]
    | insert p T hp ih =>
      have p2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
      rw [Finset.sum_insert hp, Finset.prod_insert hp, add_mul, mul_add, add_mul]
      refine (HasAbsLogNormLe.prod (by positivity) (hβ p).1 fun z hz => HasAbsLogNormLe.one_sub ?_ ?_).inv.mul ih
      · rw [norm_mul, norm_natCast_cpow_of_pos p.2.pos, show (-σ : ℂ).re = -2 + (2 - σ) by simp; ring, Real.rpow_add (by linarith)]
        exact (mul_le_of_le_one_left (by positivity) ((hβ p).2 z hz).2).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos two_pos p2 (by linarith)) (by positivity))
      · refine (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))).trans ?_
        exact (Real.rpow_le_rpow_of_nonpos two_pos p2 (by norm_num)).trans (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using t.neg.rexp) (by simpa using t.rexp)
    ((eventually_ge_atTop 2).mono fun σ hs => (k σ hs).1) ((eventually_ge_atTop 2).mono fun σ hs => (k σ hs).2)

theorem step (m : ℂ) : Tendsto (fun σ : ℝ => (σ + m) / σ) atTop (𝓝 1) := by
  have := (((continuous_ofReal.tendsto _).comp tendsto_inv_atTop_zero).const_mul m).const_add 1
  simp only [ofReal_zero, mul_zero, add_zero] at this
  refine this.congr' ((eventually_gt_atTop 0).mono fun σ h => ?_)
  have : (σ : ℂ) ≠ 0 := ofReal_ne_zero.2 h.ne'
  simp; field_simp

theorem ratio {μ : Multiset ℂ} {Ξ : ℂ → ℂ} {N : ℝ} {r : ℕ} (hN : 0 < N)
    (h : Tendsto (fun σ : ℝ => ‖Ξ σ * ig μ σ / ((N : ℂ) ^ (σ / 2 : ℂ) * (σ * (σ - 1)) ^ r)‖) atTop (𝓝 1)) :
    Tendsto (fun σ : ℝ => Real.log ‖Ξ (σ + 2)‖ - Real.log ‖Ξ σ‖ - μ.card * Real.log (σ / (2 * Real.pi))) atTop (𝓝 (Real.log N)) := by
  have h2 := h.comp (tendsto_atTop_add_const_right _ 2 tendsto_id)
  have t := ((h2.div h one_ne_zero).mul (((tendsto_multiset_prod μ fun m _ => step m).mul ((((step 2).mul (step 1)).div (step (-1)) one_ne_zero).pow r)).const_mul (N : ℂ)).norm).log (by simpa using hN.ne')
  simp only [Multiset.map_const', Multiset.prod_replicate, one_pow, mul_one, div_one, one_mul, norm_real, Real.norm_of_nonneg hN.le] at t
  refine t.congr' ?_
  filter_upwards [h.eventually_ne one_ne_zero, h2.eventually_ne one_ne_zero, eventually_gt_atTop 1] with σ a b c
  have N0 : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
  have s0 : (σ : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have s1 : (σ + -1 : ℂ) ≠ 0 := by exact_mod_cast (by linarith : σ + -1 ≠ 0)
  have s2 : (σ + 1 : ℂ) ≠ 0 := by exact_mod_cast (by linarith : σ + 1 ≠ 0)
  have s3 : (σ + 2 : ℂ) ≠ 0 := by exact_mod_cast (by linarith : σ + 2 ≠ 0)
  have := Real.pi_pos
  have e : (σ / (2 * Real.pi)) ^ μ.card = ‖((σ : ℂ) / (2 * Real.pi)) ^ μ.card‖ := by simp [abs_of_pos, this, show 0 < σ by linarith]
  simp only [Function.comp, id, Pi.div_apply, ofReal_add, ofReal_ofNat, add_div _ _ (2 : ℂ), div_self (two_ne_zero' ℂ), cpow_add _ _ N0, cpow_one, B.ratio.ig_eq_prod_mul_ig_add_two μ σ,
    Multiset.prod_map_div, Multiset.map_const', Multiset.prod_replicate, show (σ + 2 - 1 : ℂ) = σ + 1 by ring, sub_eq_add_neg (σ : ℂ) 1] at a b ⊢
  simp only [ne_eq, norm_eq_zero, div_eq_zero_iff, mul_eq_zero, not_or] at a b
  obtain ⟨⟨a1, ⟨a2, a3⟩, a4⟩, a5, -⟩ := a
  rw [← Real.log_pow, e, ← Real.log_div (by simpa using b.1.1) (by simpa), ← norm_div, ← norm_div, ← Real.log_div (by simp [a1, b.1.1]) (by rw [← e]; positivity), ← norm_div, ← norm_mul]
  congr 2
  simp only [div_pow, mul_pow]
  field_simp

end xi

theorem s_xi : St_xi := by
  intro b D r n μ β F hr ⟨_, _, B', A', hA⟩ hμ hβ hb
  obtain ⟨B, A, h⟩ := F.second
  have sp : Sparse fun γ => (((n γ : ℕ) : ℤ) : ℂ) := by simpa using F.sparse
  have pe {s : ℂ} (hs : s.re ≠ 1 / 2) : product (fun γ => n γ) (up s) = exp (logProd (fun γ => n γ) (up s)) := by
    simpa using sp.product_eq_exp (up_im hs)
  obtain ⟨x, y, c⟩ : ∃ x y : ℝ, B - B' = x + y * I := ⟨_, _, (re_add_im _).symm⟩
  obtain ⟨Ξ, hΞ, o⟩ : ∃ Ξ, Ξ = _ ∧ IsEntireOfOrderOne Ξ := ⟨_, rfl, F.orderOne (A' - A) (-(y * I))⟩
  have E (s : ℂ) (hs : 1 < s.re) : HasProd (fun p : Nat.Primes => (eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s)))⁻¹)
      (Ξ s * ig μ s / ((Real.exp (2 * x) : ℝ) ^ (s / 2) * (s * (s - 1)) ^ r)) := by
    have s0 := slitPlane_ne_zero (slit hs).1
    have s1 := slitPlane_ne_zero (slit hs).2
    convert (hasSum_loc F.bound hs).cexp using 1
    · exact funext fun p => by rw [← hb p s (by linarith), factorAt_eq]; rfl
    · simp only [hΞ, ig, Multiset.prod_map_inv]
      have q : ((Real.exp (2 * x) : ℝ) : ℂ) ^ (s / 2) = exp (x * s) := by
        rw [cpow_def_of_ne_zero (by simp), ← ofReal_log (Real.exp_pos _).le, Real.log_exp]; congr 1; push_cast; ring
      have p : (s * (s - 1)) ^ r = exp (r * (log s + log (s - 1))) := by rw [exp_nat_mul, exp_add, exp_log s0, exp_log s1]
      rw [pe (by linarith), h s hs, hA s (by linarith), q, p, ← exp_neg]
      simp only [← exp_add, ← exp_sub]
      congr 1; linear_combination s * c
  have R (σ : ℝ) (hs : σ ≥ 2) : HasSum (fun γ => n γ * lk σ γ) (Real.log ‖Ξ (σ + 2)‖ - Real.log ‖Ξ σ‖) := by
    have H (s : ℂ) := hasSum_re (F.sparse.summable_mul small_logElem (up s)).hasSum
    convert (H (σ + 2)).sub (H σ) using 1
    · simp [xi.logKernel_eq_re_logElem_sub _ hs, mul_sub]
    · simp only [hΞ]
      rw [pe (by simp; linarith), pe (by simp; linarith)]
      simp [← exp_add, norm_exp, logProd]
  refine ⟨Real.exp (2 * x), exp (-(y * I) + ((A' - A) - conj (A' - A))), ⟨⟨D, hβ⟩, hμ.2, Real.exp_pos _, by simp [norm_exp], .replicate r 0, Ξ, o.1, fun s => ?_,
    fun s hs => by simpa using E s (by linarith)⟩, by simpa using F.sparse.summable, fun σ hs => (R σ hs).summable, ?_⟩
  · have u : conj (up (1 - conj s)) = up s := by simp [up, map_ofNat]; ring
    simp only [hΞ, map_mul, conj_product, u, ← exp_conj]
    rw [mul_left_comm, ← exp_add]
    congr 2; simp; ring
  · exact (xi.ratio (Real.exp_pos _) (xi.euler hβ fun σ hs => E σ (by simp; linarith))).congr' ((eventually_ge_atTop 2).mono fun σ hs => by simp only [(R σ hs).tsum_eq, hμ.1])

end GeneralLinearForms.EpsilonFactors₂
