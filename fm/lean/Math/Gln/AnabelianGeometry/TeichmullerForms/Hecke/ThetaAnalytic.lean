import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Gaussian

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open Filter Topology Matrix Siegel
open scoped Matrix.Norms.Elementwise NNReal Nat

theorem analyticAt_tsum_exp {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : I → ℂ}
    {L : I → E →L[ℂ] ℂ} {x : E} {r : ℝ≥0} (hr : 0 < r)
    (h : Summable fun i => ‖Complex.exp (L i x) * c i‖ * Real.exp (‖L i‖ * r)) :
    AnalyticAt ℂ (fun z => ∑' i, Complex.exp (L i z) * c i) x := by
  let a (i : I) := Complex.exp (L i x) * c i
  let m (n : ℕ) (i : I) : E [×n]→L[ℂ] ℂ :=
    (ContinuousMultilinearMap.mkPiRing ℂ _ (a i / n !)).compContinuousLinearMap fun _ => L i
  have he (i : I) : HasSum (fun n => ‖a i‖ * ((‖L i‖ * r) ^ n / n !)) (‖a i‖ * Real.exp (‖L i‖ * r)) :=
    (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp _).mul_left _
  have hs : Summable fun q : I × ℕ => ‖a q.1‖ * ((‖L q.1‖ * r) ^ q.2 / q.2 !) := by
    rw [summable_prod_of_nonneg fun _ => by dsimp; positivity]
    simp only [fun i => (he i).summable, fun i => (he i).tsum_eq]
    exact ⟨fun _ => trivial, h⟩
  replace hs : Summable fun q : I × ℕ => ‖m q.2 q.1‖ * r ^ q.2 := by
    refine hs.of_nonneg_of_le (fun _ => by positivity) fun q => ?_
    refine (mul_le_mul_of_nonneg_right (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..)
      (by positivity)).trans_eq ?_
    simp
    ring
  have hm (n : ℕ) : Summable fun i => ‖m n i‖ :=
    (summable_mul_right_iff (a := (r : ℝ) ^ n) (by positivity)).1 (hs.prod_symm.prod_factor n)
  refine ⟨fun n => ∑' i, m n i, r, FormalMultilinearSeries.le_radius_of_summable _
    (hs.prod_symm.prod.of_nonneg_of_le (fun _ => by positivity) fun n => ?_), mod_cast hr, fun {y} hy => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hm n)) (by positivity)).trans_eq
      tsum_mul_right.symm
  have hy : ‖y‖ < r := by simpa using hy
  obtain ⟨S, hS⟩ : Summable fun q : I × ℕ => m q.2 q.1 fun _ => y :=
    hs.of_norm_bounded fun q => (m q.2 q.1).le_opNorm_mul_pow_of_le ((pi_norm_const_le y).trans hy.le)
  rw [(hS.prod_fiberwise (g := fun i => Complex.exp (L i (x + y)) * c i) fun i => ?_).tsum_eq]
  · replace hS : HasSum (fun q : ℕ × I => m q.1 q.2 fun _ => y) S := (Equiv.prodComm ℕ I).hasSum_iff.2 hS
    refine hS.prod_fiberwise fun n => ?_
    exact ContinuousMultilinearMap.hasSum_eval (hm n).of_norm.hasSum fun _ => y
  rw [map_add, Complex.exp_add, mul_right_comm, congrFun Complex.exp_eq_exp_ℂ (L i y)]
  exact ((NormedSpace.expSeries_div_hasSum_exp (L i y)).mul_left (a i)).congr_fun fun n => by
    simp [m]
    ring

variable {n : Type} [Fintype n]

theorem exists_exponent (v : n → ℝ) : ∃ L : (n → n → ℂ) →L[ℂ] ℂ, ‖L‖ ≤ Real.pi * (Fintype.card n * v ⬝ᵥ v) ∧
    ∀ τ : Matrix n n ℂ, Complex.exp (L τ) = e ((fun i => (v i : ℂ)) ⬝ᵥ τ *ᵥ (fun i => (v i : ℂ)) / 2) := by
  let L : (n → n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun τ => ∑ i, v i * ∑ j, τ i j * v j
      map_add' := by simp [add_mul, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c τ => by simp [Finset.mul_sum, mul_assoc, mul_left_comm] }
  have hL (τ : n → n → ℂ) : ‖L τ‖ ≤ (∑ i, |v i|) ^ 2 * ‖τ‖ := by
    rw [sq, mul_assoc, Finset.sum_mul, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (by simp) (norm_sum_le_of_le _ fun j _ => ?_)
    rw [mul_comm]
    exact norm_mul_le_of_le (by simp) ((norm_le_pi_norm _ j).trans (norm_le_pi_norm τ i))
  refine ⟨(Real.pi * Complex.I) • L.mkContinuous _ hL, ?_, fun τ => congrArg Complex.exp ?_⟩
  · have := (L.mkContinuous_norm_le (sq_nonneg _) hL).trans sq_sum_le_card_mul_sum_sq
    refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left this Real.pi_nonneg).trans_eq ?_)
    · simp [norm_smul, abs_of_pos Real.pi_pos]
    · simp [dotProduct, sq]
  · change Real.pi * Complex.I * L τ = _ * (L τ / 2)
    ring

theorem analyticAt_thetaSeries {τ : Matrix n n ℂ} (hτ : τ ∈ upperHalfSpace n) (a : n → ℝ) {c : (n → ℤ) → ℂ}
    (hc : ∀ m, ‖c m‖ ≤ 1) : AnalyticAt ℂ (fun τ : Matrix n n ℂ =>
      ∑' m : n → ℤ, e ((fun i => (m i + a i : ℂ)) ⬝ᵥ τ *ᵥ (fun i => (m i + a i : ℂ)) / 2) * c m) τ := by
  choose L hL he using fun m : n → ℤ => exists_exponent (Int.cast ∘ m + a)
  obtain ⟨b, hb, hco⟩ := (Theta.isPositive_of_posDef hτ.2).eventually_le
  obtain ⟨r, hr, hrb⟩ := exists_pos_mul_lt (half_pos hb) (Fintype.card n : ℝ)
  lift r to ℝ≥0 using hr.le
  refine (analyticAt_tsum_exp (c := c) (L := L) (x := τ) (r := r) hr ?_).congr
    (.of_forall fun τ => tsum_congr fun m => (congrArg (· * c m) (he m τ)).trans (by simp))
  refine ((Theta.isPositive_of_posDef (hτ.2.smul (one_half_pos (α := ℝ)))).summable a).of_nonneg_of_le
    (fun _ => by positivity) fun m => ?_
  grw [norm_mul, hc, hL]
  rw [he, Theta.norm_e_quadratic, mul_one, Theta.gaussian, Theta.gaussian, ← Real.exp_add, Real.exp_le_exp]
  generalize Int.cast ∘ m + a = v
  have h₀ : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hco.self_of_nhds v) Real.pi_nonneg,
    mul_le_mul_of_nonneg_left hrb.le (mul_nonneg Real.pi_nonneg h₀)]

theorem analyticAt_theta {p : ℕ} [Fact p.Prime] {τ : Matrix n n ℂ} (hτ : τ ∈ upperHalfSpace n)
    (y : n ⊕ n → ℚ_[p]) : AnalyticAt ℂ (theta · y) τ := by
  refine (analyticAt_thetaSeries hτ (fun i => -fract (y (.inr i))) fun m =>
    (Theta.norm_stdChar (p := p) (∑ i : n, ((m i : ℚ_[p]) - fract (y (.inr i)) + y (.inr i) / 2) * y (.inl i))).le).congr
    (.of_forall fun τ => ?_)
  simp [theta, sub_eq_add_neg]

end MainClauses.AnabelianReciprocity.Forms.Hecke
