import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Product
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Means

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
open Matrix Filter Topology

variable {p : ℕ} [hp : Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

section adjoint
variable {R : Type*} [CommRing R] {u : Matrix (n ⊕ n) (n ⊕ n) R}

theorem adjoint_mul (u v : Matrix (n ⊕ n) (n ⊕ n) R) : adjoint (u * v) = adjoint v * adjoint u :=
  ext_iff_mulVec.2 fun y => pairing_injective fun z => by simp only [← mulVec_mulVec, pairing_adjoint]

theorem self_mul_adjoint (h : IsSimilitude 1 u) : u * adjoint u = 1 := mul_eq_one_comm.1 (adjoint_mul_self h)

theorem isSimilitude_adjoint (h : IsSimilitude 1 u) : IsSimilitude 1 (adjoint u) := by
  simpa [inv_eq_left_inv (adjoint_mul_self h)] using h.inv

end adjoint

@[simp] theorem act_one (y : n ⊕ n → ℚ_[p]) : act 1 y = y :=
  (congrArg (· *ᵥ y) (PadicInt.Coe.ringHom (p := p)).mapMatrix.map_one).trans (one_mulVec y)

variable {τ : Matrix n n ℂ} {v : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]} {κ : ℂ}

def frequency (v : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) : (n ⊕ n → ℤ) →+ n ⊕ n → ℚ_[p] :=
  .mk' (fun m => act (adjoint v) (Int.cast ∘ m)) fun a b => by
    simp only [act, ← mulVec_add]
    exact congrArg _ (by ext; simp)

theorem act_frequency (hv : IsSimilitude 1 v) (m : n ⊕ n → ℤ) : act v (frequency v m) = Int.cast ∘ m := by
  simp [frequency, ← act_mul, self_mul_adjoint hv]

theorem norm_frequency (hv : IsSimilitude 1 v) (m : n ⊕ n → ℤ) :
    ‖frequency v m‖ = ‖(Int.cast ∘ m : _ → ℚ_[p])‖ :=
  (norm_act_le _ _).antisymm (by simpa only [act_frequency hv] using! norm_act_le v (frequency v m))

theorem pairing_frequency (hv : IsSimilitude 1 v) (m : n ⊕ n → ℤ) (y : n ⊕ n → ℚ_[p]) :
    pairing (frequency v m) y = pairing (Int.cast ∘ m) (act v y) := by
  simp [← act_frequency hv, pairing_act hv]

def length (τ : Matrix n n ℂ) (m : n ⊕ n → ℤ) : ℝ := √(lengthSq τ (Int.cast ∘ m))

theorem length_nonneg (m : n ⊕ n → ℤ) : 0 ≤ length τ m := Real.sqrt_nonneg _

theorem sq_length (hτ : τ ∈ upperHalfSpace n) (m : n ⊕ n → ℤ) : length τ m ^ 2 = lengthSq τ (Int.cast ∘ m) :=
  Real.sq_sqrt (lengthSq_nonneg hτ _)

theorem length_zsmul (N : ℤ) (m : n ⊕ n → ℤ) : length τ (N • m) = |(N : ℝ)| * length τ m := by
  rw [length, lengthSq_zsmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, length]

theorem length_add_le (hτ : τ ∈ upperHalfSpace n) (a b : n ⊕ n → ℤ) :
    length τ (a + b) ≤ length τ a + length τ b := by
  obtain ⟨B, -, hB⟩ := exists_eq_transpose_mul (posDef_metric hτ)
  have (m : n ⊕ n → ℤ) : length τ m = ‖WithLp.toLp 2 (B *ᵥ (Int.cast ∘ m))‖ := by
    rw [length, lengthSq, hB, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, EuclideanSpace.norm_eq]
    simp [dotProduct, sq]
  rw [this, this, this, show (Int.cast ∘ (a + b) : _ → ℝ) = Int.cast ∘ a + Int.cast ∘ b by ext; simp,
    mulVec_add, WithLp.toLp_add]
  exact norm_add_le _ _

theorem length_sub_le (hτ : τ ∈ upperHalfSpace n) (a b : n ⊕ n → ℤ) :
    length τ (a - b) ≤ length τ a + length τ b := by
  have := length_add_le hτ a ((-1 : ℤ) • b)
  rw [length_zsmul] at this
  simpa [sub_eq_add_neg] using this

def bell (r : ℝ) : ℝ := Real.exp (-(Real.pi * 4⁻¹ * r ^ 2))

theorem bell_pos (r : ℝ) : 0 < bell r := Real.exp_pos _

theorem bell_mul_le (r : ℝ) : bell r * (Real.pi / 2 * |r|) ≤ 1 := by
  rw [bell, Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _), ← sq_abs]
  nlinarith [Real.add_one_le_exp (Real.pi * 4⁻¹ * |r| ^ 2), Real.pi_le_four,
    mul_nonneg Real.pi_pos.le (sq_nonneg (|r| - 1))]

theorem bell_le_inv {R r : ℝ} (hR : 0 < R) (h : R ≤ r) : bell r ≤ R⁻¹ := by
  rw [← one_div, le_div_iff₀ hR]
  exact (mul_le_mul_of_nonneg_left (by nlinarith [Real.two_le_pi, le_abs_self r]) (bell_pos r).le).trans
    (bell_mul_le r)

theorem abs_bell_sub_le (r s : ℝ) : |bell r - bell s| ≤ |r - s| := by
  have hd (r) : HasDerivAt bell (-(bell r * (Real.pi / 2 * r))) r :=
    ((hasDerivAt_pow 2 r).const_mul (Real.pi * 4⁻¹)).fun_neg.exp.congr_deriv (by simp [bell]; ring)
  simpa using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun r _ => (hd r).hasDerivWithinAt)
    (fun r _ => by simpa [abs_of_pos, bell_pos, Real.pi_pos] using bell_mul_le r) (Set.mem_univ s) (Set.mem_univ r)

theorem weight_eq_bell_sq (hτ : τ ∈ upperHalfSpace n) (m : n ⊕ n → ℤ) :
    weight τ (Int.cast ∘ m) = bell (length τ m) ^ 2 := by
  rw [bell, sq_length hτ, sq, ← Real.exp_add, weight]
  ring_nf

def mass (τ : Matrix n n ℂ) (κ : ℂ) : ℝ :=
  ‖κ‖ ^ 2 * meanSquare τ * ∑' m : n ⊕ n → ℤ, gaussian ((4⁻¹ : ℝ) • metric τ) (Int.cast ∘ m)

theorem hasSum_mass (hτ : τ ∈ upperHalfSpace n) (κ : ℂ) :
    HasSum (fun m => ‖κ‖ ^ 2 * meanSquare τ * bell (length τ m)) (mass τ κ) :=
  .mul_left _ <| (summable_of_posDef ((posDef_metric hτ).smul (a := (4⁻¹ : ℝ)) (by simp))).hasSum.congr_fun
    fun m => by rw [gaussian_smul_metric, bell, sq_length hτ]

theorem mass_le (hτ : τ ∈ upperHalfSpace n) {C : ℝ} (h : ∀ y : n ⊕ n → ℚ_[p], ‖κ * theta τ y‖ ≤ C) :
    mass τ κ ≤ (√(4⁻¹ ^ Fintype.card (n ⊕ n)))⁻¹ * C ^ 2 := by
  have H := tsum_sq_le (hasSum_norm_theta_sq hτ κ) Int.cast_injective.comp_left (fun _ => sq_nonneg _)
    (fun y => pow_le_pow_left₀ (norm_nonneg _) (h y) 2) (i₀ := 0) (by simp)
  have hc : 0 ≤ ‖κ‖ ^ 2 * meanSquare τ := mul_nonneg (sq_nonneg _) (meanSquare_pos hτ).le
  have hw (m) : signedWeight τ m ^ 2 = gaussian (metric τ) (Int.cast ∘ m) := by
    rw [← sq_abs, abs_signedWeight, weight, sq, ← Real.exp_add, gaussian, lengthSq]
    ring_nf
  rw [mass]
  generalize ‖κ‖ ^ 2 * meanSquare τ = c at *
  simp only [mul_pow, hw, tsum_mul_left, signedWeight_zero] at H
  grw [tsum_gaussian_smul_le (posDef_metric hτ) (by simp) (by norm_num), mul_left_comm]
  gcongr
  rcases hc.eq_or_lt with rfl | hc
  · simp [sq_nonneg]
  · exact le_of_mul_le_mul_left (by linarith) hc

theorem norm_sq_mul_le (hτ : τ ∈ upperHalfSpace n) (κ : ℂ) (t : n ⊕ n → ℤ) (y : n ⊕ n → ℚ_[p]) :
    ‖κ * theta τ y‖ ^ 2 * ‖stdChar p (pairing (Int.cast ∘ (t + t)) y) - 1‖ ≤ 4 * length τ t * mass τ κ := by
  have H := hasSum_norm_theta_sq hτ κ y
  have hm := hasSum_mass hτ κ
  have hc : 0 ≤ ‖κ‖ ^ 2 * meanSquare τ := mul_nonneg (sq_nonneg _) (meanSquare_pos hτ).le
  generalize ‖κ‖ ^ 2 * meanSquare τ = c at *
  have hs (m) : (-1 : ℝ) ^ splitForm (m + (t + t)) = (-1) ^ splitForm m := by
    have : Even (splitForm (m + (t + t))) ↔ Even (splitForm m) := by
      simp [splitForm_add, pairing_add_right, Int.even_add]
    simp only [neg_one_zpow_eq_ite, this]
  have ht := length_add_le hτ t t
  generalize t + t = s at *
  refine le_of_eq_of_le (by rw [← mul_sub_one]; simp) <| (((H.mul_right (stdChar p (pairing (Int.cast ∘ s) y))).sub
    ((Equiv.addRight s).hasSum_iff.2 H)).norm_le_of_bounded
      ((hm.add ((Equiv.addRight s).hasSum_iff.2 hm)).mul_right (2 * length τ t)) fun m => ?_).trans_eq (by ring)
  have hl : |length τ m - length τ (m + s)| ≤ 2 * length τ t := by
    have := length_sub_le hτ (m + s) s
    rw [add_sub_cancel_right] at this
    exact abs_le.2 ⟨by linarith [length_add_le hτ m s], by linarith⟩
  have hb := add_pos (bell_pos (length τ m)) (bell_pos (length τ (m + s)))
  simp only [Function.comp_apply, Equiv.coe_addRight]
  rw [mul_assoc, ← AddChar.map_add_eq_mul, ← pairing_add_left,
    show (Int.cast ∘ m + Int.cast ∘ s : _ → ℚ_[p]) = Int.cast ∘ (m + s) by ext; simp, ← sub_mul,
    ← Complex.ofReal_sub, norm_mul, Complex.norm_real]
  simp only [signedWeight, hs, ← mul_sub, weight_eq_bell_sq hτ, sq_sub_sq, ← mul_add]
  simpa [abs_of_nonneg hc, abs_of_pos hb, mul_assoc] using
    mul_le_mul_of_nonneg_left ((abs_bell_sub_le _ _).trans hl) (mul_nonneg hc hb.le)

omit [DecidableEq n] in
theorem norm_sub_le_of_le {x y : n ⊕ n → ℚ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [hx, hy])

theorem norm_ballCoeff_sub_le (hτ : τ ∈ upperHalfSpace n) (hv : IsSimilitude 1 v) (κ : ℂ) (j : ℕ)
    (z : n ⊕ n → ℤ) {R : ℝ} (hR : 0 < R) (S : Finset (n ⊕ n → ℤ))
    (hS : ∀ m, m ∈ S ↔ ‖frequency v m - Int.cast ∘ z‖ ≤ ((p : ℝ) ^ j)⁻¹ ∧ length τ m ≤ R) :
    ‖ballCoeff j (fun y => (‖κ * theta τ (act v y)‖ ^ 2 : ℝ)) (Int.cast ∘ z) -
      ∑ m ∈ S, ((‖κ‖ ^ 2 * meanSquare τ * signedWeight τ m : ℝ) : ℂ)‖ ≤ mass τ κ / R := by
  have H := fun y => hasSum_norm_theta_sq hτ κ (act v y)
  simp only [← pairing_frequency hv] at H
  have hm := hasSum_mass hτ κ
  have hc : 0 ≤ ‖κ‖ ^ 2 * meanSquare τ := mul_nonneg (sq_nonneg _) (meanSquare_pos hτ).le
  generalize ‖κ‖ ^ 2 * meanSquare τ = c at *
  refine ((hasSum_ballCoeff H j _).sub (hasSum_subtype_iff_indicator.1 (S.hasSum _))).norm_le_of_bounded
    (hm.div_const R) fun m => ?_
  have hb := bell_pos (length τ m)
  rw [ballMean_stdChar ((norm_sub_le_of_le ((norm_frequency hv m).trans_le (norm_intCast_le m))
    (norm_intCast_le z)).trans (one_le_pow₀ (mod_cast hp.out.one_le)))]
  split_ifs with h
  · by_cases hl : length τ m ≤ R
    · simp [hS, h, hl]; positivity
    · simpa [hS, hl, abs_of_nonneg hc, weight_eq_bell_sq hτ, sq, div_eq_mul_inv, mul_assoc] using
        mul_le_mul_of_nonneg_left (bell_le_inv hR (not_le.1 hl).le) (mul_nonneg hc hb.le)
  · simp [hS, h]; positivity

end MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
