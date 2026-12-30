import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Gaussian

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
open Matrix Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem analyticAt_tsum_exp {α : Type*} {a : α → ℂ} {L : α → E →L[ℂ] ℂ} {r : ℝ} (hr : 0 < r)
    (h : Summable fun i => ‖a i‖ * Real.exp (‖L i‖ * r)) :
    AnalyticAt ℂ (fun z => ∑' i, a i * Complex.exp (L i z)) 0 := by
  lift r to NNReal using hr.le
  let q (i : α) (k : ℕ) := (a i / k.factorial) •
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap fun _ => L i
  have hq (i k) (z : E) : q i k (fun _ => z) = a i * (L i z ^ k / k.factorial) := by simp [q]; ring
  have hb (i k) : ‖q i k‖ ≤ ‖a i‖ * Real.exp (‖L i‖ * r) / r ^ k := by
    have := (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).norm_compContinuousLinearMap_le fun _ => L i
    grw [le_div_iff₀ (by positivity), norm_smul, this, ← Real.pow_div_factorial_le_exp _ (by positivity) k]
    exact le_of_eq (by simp; ring)
  refine ⟨fun k => ∑' i, q i k, r, FormalMultilinearSeries.le_radius_of_bound _ _ fun k =>
    (le_div_iff₀ (by positivity)).1 (tsum_of_norm_bounded (h.hasSum.div_const _) (hb · k)),
    mod_cast hr, fun {z} hz => ?_⟩
  have hs : Summable fun x : α × ℕ => q x.1 x.2 fun _ => z := by
    refine (h.mul_of_nonneg (summable_geometric_of_lt_one (r := ‖z‖ / r) (by positivity)
      ((div_lt_one hr).2 (by simpa using hz))) (fun _ => by dsimp; positivity)
      fun _ => by dsimp; positivity).of_norm_bounded fun x => ?_
    exact (ContinuousMultilinearMap.le_of_opNorm_le (hb _ _) _).trans_eq (by simp [div_pow]; ring)
  have := hs.hasSum.prod_fiberwise (g := fun i => a i * Complex.exp (L i z)) fun i => by
    simpa only [hq, Complex.exp_eq_exp_ℂ] using (NormedSpace.expSeries_div_hasSum_exp (L i z)).mul_left (a i)
  rw [zero_add, this.tsum_eq]
  refine ((Equiv.prodComm ℕ α).hasSum_iff.2 hs.hasSum).prod_fiberwise fun k => ?_
  have hk : Summable fun i => q i k := (h.div_const _).of_norm_bounded (hb · k)
  exact (ContinuousMultilinearMap.hasSum_eval hk.hasSum fun _ => z :)

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n]

theorem IsPositive.eventually {M : Matrix n n ℝ} (h : IsPositive M) : ∀ᶠ M' in 𝓝 M, IsPositive M' :=
  let ⟨_, hc, H⟩ := h.eventually_le
  H.mono fun _ H x hx => (mul_pos hc (dotProduct_star_self_pos_iff.2 hx)).trans_le (H x)

variable {τ : E → Matrix n n ℂ} {z : E}

theorem analyticAt_thetaSeries (hτ : ∀ i j, AnalyticAt ℂ (τ · i j) z)
    (h : IsPositive ((τ z).map Complex.im)) (a : n → ℝ) {c : (n → ℤ) → ℂ} (hc : ∀ m, ‖c m‖ ≤ 1) :
    AnalyticAt ℂ (fun z => ∑' m : n → ℤ,
      e ((fun i => (m i + a i : ℂ)) ⬝ᵥ τ z *ᵥ (fun i => (m i + a i : ℂ)) / 2) * c m) z := by
  classical
  let L (v : n → ℝ) : (n × n → ℂ) →L[ℂ] ℂ :=
    ∑ q : n × n, (Real.pi * Complex.I * (v q.1 * v q.2)) • .proj q
  have hL (v) : ‖L v‖ ≤ Fintype.card (n × n) * (Real.pi * v ⬝ᵥ v) := by
    have hv (i) : |v i| ^ 2 ≤ v ⬝ᵥ v := by
      simpa [sq] using! Finset.single_le_sum (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ i)
    refine (norm_sum_le_of_le (n := fun _ => Real.pi * v ⬝ᵥ v) _ fun q _ => ?_).trans_eq (by simp)
    grw [norm_smul, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa using norm_le_pi_norm x q]
    have : |v q.1| * |v q.2| ≤ v ⬝ᵥ v := by nlinarith [hv q.1, hv q.2, sq_nonneg (|v q.1| - |v q.2|)]
    simpa [abs_of_pos, Real.pi_pos]
  obtain ⟨r, hr, H⟩ := ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)
    (f := fun r : ℝ => (τ z).map Complex.im - (Fintype.card (n × n) * r) • 1)).eventually h.eventually).exists_gt
  have := analyticAt_tsum_exp (L := fun m : n → ℤ => L (Int.cast ∘ m + a)) (a := fun m =>
    letI v : n → ℝ := Int.cast ∘ m + a; e ((fun i => (v i : ℂ)) ⬝ᵥ τ z *ᵥ (fun i => (v i : ℂ)) / 2) * c m) hr
    ((H.summable a).of_nonneg_of_le (fun _ => by positivity) fun m => by
      generalize Int.cast ∘ m + a = v
      grw [norm_mul, hc, hL, mul_one, norm_e_quadratic]
      simp only [gaussian, ← Real.exp_add, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      exact le_of_eq (by ring_nf))
  refine (this.comp_of_eq (f := fun w (q : n × n) => τ w q.1 q.2 - τ z q.1 q.2)
    (.pi fun q => (hτ _ _).sub analyticAt_const) (by ext; simp)).congr
    (.of_forall fun w => tsum_congr fun m => ?_)
  rw [mul_right_comm, e, e, ← Complex.exp_add]
  congr 2
  simp only [L, _root_.sum_apply, Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum,
    Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp; ring

theorem analyticAt_theta (hτ : ∀ i j, AnalyticAt ℂ (τ · i j) z) (h : IsPositive ((τ z).map Complex.im))
    (y : n ⊕ n → ℚ_[p]) : AnalyticAt ℂ (fun z => theta (τ z) y) z := by
  simpa [theta, sub_eq_add_neg] using analyticAt_thetaSeries hτ h (fun i => -fract (y (.inr i))) fun m =>
    (norm_stdChar (p := p) (∑ i, (m i - fract (y (.inr i)) + y (.inr i) / 2) * y (.inl i))).le

theorem analyticAt_realTheta (hτ : ∀ i j, AnalyticAt ℂ (τ · i j) z) (h : IsPositive ((τ z).map Complex.im))
    (y : n ⊕ n → ℝ) : AnalyticAt ℂ (fun z => realTheta (τ z) y) z := by
  simpa [realTheta, e_add, sub_eq_add_neg] using analyticAt_thetaSeries hτ h (fun i => -y (.inr i)) fun m =>
    (norm_e_ofReal (∑ i, (m i - y (.inr i) + y (.inr i) / 2) * y (.inl i))).le

theorem continuousAt_realTheta {τ : Matrix n n ℂ} (h : IsPositive (τ.map Complex.im)) (y : n ⊕ n → ℝ) :
    ContinuousAt (fun q : Matrix n n ℂ × (n ⊕ n → ℝ) => realTheta q.1 q.2) (τ, y) := by
  refine continuousAt_tsum_of_gaussian (M := fun q : Matrix n n ℂ × (n ⊕ n → ℝ) => q.1.map Complex.im)
    (a := fun q i => -q.2 (.inr i)) h (by fun_prop) (by fun_prop) (fun m => by fun_prop) fun m q => ?_
  simp [← norm_e_quadratic, norm_e, sub_eq_add_neg]

theorem continuous_realTheta {τ : Matrix n n ℂ} (hτ : τ ∈ upperHalfSpace n) : Continuous (realTheta τ) :=
  continuous_iff_continuousAt.2 fun y =>
    (continuousAt_realTheta (isPositive_of_posDef hτ.2) y).comp (continuousAt_const.prodMk continuousAt_id)

theorem continuousAt_theta {τ : Matrix n n ℂ} (h : IsPositive (τ.map Complex.im)) (y : n ⊕ n → ℚ_[p]) :
    ContinuousAt (theta · y) τ := by
  refine continuousAt_tsum_of_gaussian (M := fun τ : Matrix n n ℂ => τ.map Complex.im)
    (a := fun _ i => -fract (y (.inr i))) h (by fun_prop) (by fun_prop) (fun m => by fun_prop) fun m q => ?_
  simp [← norm_e_quadratic, sub_eq_add_neg]

end MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
