import Gln.AnabelianGeometry.TeichmullerForms.Theta.LagrangianHalf.Twist
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Product
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Means
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.WeylOperators

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Cusp
open Matrix Siegel Siegel.Theta Approximation
open Series hiding weight
open Half (castVec stdChar_isUnramified)
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] {ψ : ℚ_[p] → ℂ} {m t : n ⊕ n → ℚ_[p]}

theorem norm_char (hψ : IsUnramifiedChar ψ) (x : ℚ_[p]) : ‖ψ x‖ = 1 := (hψ.isOfFinOrder x).norm_eq_one

theorem conj_char (hψ : IsUnramifiedChar ψ) (x : ℚ_[p]) : conj (ψ x) = ψ (-x) := by
  obtain ⟨ν, h⟩ := hψ
  simp [h, AddChar.map_neg_eq_inv, Complex.inv_eq_conj]

theorem integral_add_iff (ht : ‖t‖ ≤ 1) : ‖m + t‖ ≤ 1 ↔ ‖m‖ ≤ 1 := by
  simp only [pi_norm_le_iff_of_nonneg zero_le_one] at ht ⊢
  exact forall_congr' fun i => integral_congr (by simpa using ht i)

theorem integral_apply_mul (hm : ‖m‖ ≤ 1) (ht : ‖t‖ ≤ 1) (i j : n ⊕ n) : ‖m i * t j‖ ≤ 1 :=
  integral_mul ((norm_le_pi_norm m i).trans hm) ((norm_le_pi_norm t j).trans ht)

theorem integral_pairing (hm : ‖m‖ ≤ 1) (ht : ‖t‖ ≤ 1) : ‖pairing m t‖ ≤ 1 :=
  integral_sum fun _ => integral_sub (integral_apply_mul hm ht ..) (integral_apply_mul hm ht ..)

def characteristic (ψ : ℚ_[p] → ℂ) (m : n ⊕ n → ℚ_[p]) : ℂ := if ‖m‖ ≤ 1 then ψ (splitForm m / 2) else 0

theorem characteristic_add (hψ : IsUnramifiedChar ψ) (m : n ⊕ n → ℚ_[p]) (ht : ‖t‖ ≤ 1) :
    characteristic ψ (m + t) = ψ ((pairing m t + splitForm t) / 2) * characteristic ψ m := by
  simp only [characteristic, integral_add_iff ht, mul_ite_zero, ← hψ.map_add]
  refine ite_congr rfl (fun hm => hψ.eq_of_sub (integral_of_eq
    (integral_sum fun i => integral_apply_mul hm ht (.inr i) (.inl i)) ?_)) fun _ => rfl
  rw [splitForm_add]
  ring

def parity (x : awayInt p) : ℂ := e ((x : ℚ) / 2) / stdChar p ((x : ℚ) / 2)

theorem parity_congr {x y : awayInt p} (h : 2 ∣ x - y) : parity x = parity y := by
  obtain ⟨z, h⟩ := h
  obtain rfl : x = z + z + y := by linear_combination h
  simp only [parity, Subring.coe_add, Rat.cast_add, add_div _ (Rat.cast y.1), add_self_div_two, e_add,
    AddChar.map_add_eq_mul, stdChar_ratCast z.2, mul_div_mul_left _ _ (e_ne_zero _)]

theorem denseRange_castVec : DenseRange (castVec (p := p) (n := n) ℚ_[p]) := fun y =>
  (Metric.mem_closure_iff_infDist_zero (Set.range_nonempty _)).2 <|
    eq_of_eq_on_awayInt (Metric.continuous_infDist_pt _) continuous_const (fun r hr =>
      Metric.infDist_zero_of_mem (Set.mem_range_self (f := castVec (p := p) ℚ_[p])
        fun i => ⟨r i, by simpa using add_mem (hr i) (hr i)⟩)) y

omit [Fact p.Prime] [Fintype n] in
theorem injective_castVec (K : Type) [Field K] [CharZero K] :
    Function.Injective (castVec (p := p) (n := n) K) :=
  (Rat.cast_injective.comp Subtype.val_injective).comp_left

variable (p n) in
structure Frequencies where
  padic : (n ⊕ n → awayInt p) →+ n ⊕ n → ℚ_[p]
  real : (n ⊕ n → awayInt p) →+ EuclideanSpace ℝ (n ⊕ n)
  coeff : (n ⊕ n → awayInt p) → ℂ
  scale : ℝ
  injective_padic : Function.Injective padic
  denseRange_padic : DenseRange padic
  injective_real : Function.Injective real
  scale_pos : 0 < scale
  norm_coeff : ∀ w, ‖coeff w‖ = scale
  coeff_add : ∀ w v, coeff (w + (v + v)) = coeff w

def Frequencies.Expands (P : Frequencies p n) (ψ : ℚ_[p] → ℂ) (F K : (n ⊕ n → ℚ_[p]) → ℂ) : Prop :=
  ∀ y z, HasSum (fun w => P.coeff w * (K (P.padic w - (y - z)) *
    ψ ((pairing (P.padic w) (y + z) - pairing y z) / 2)) * Real.exp (-‖P.real w‖ ^ 2)) (F y * conj (F z))

variable [DecidableEq n] {F K : (n ⊕ n → ℚ_[p]) → ℂ}

theorem Frequencies.Expands.coeff_le {P : Frequencies p n} (h : P.Expands ψ F K) (hψ : IsUnramifiedChar ψ)
    {C : ℝ} (hC : ∀ z, ‖F (z + t) * F z‖ ≤ C) (w) :
    P.scale * ‖K (P.padic w - t)‖ * Real.exp (-‖P.real w‖ ^ 2) ≤ C := by
  have ⟨ν, hν⟩ := hψ
  have := tendsto_ballCoeff_apply (f := fun z => F (z + t) * conj (F z))
    (a := fun w => P.coeff w * (K (P.padic w - t) * ψ (pairing (P.padic w) t / 2)) * Real.exp (-‖P.real w‖ ^ 2))
    (x := fun w => ((ν : ℤ_[p]) : ℚ_[p]) • (P.padic w - (2⁻¹ : ℚ_[p]) • t))
    (fun z => (h _ _).congr_fun fun w => by
      rw [pairing_smul_left, ← hν, mul_right_comm, mul_assoc (P.coeff w), mul_assoc (K _), ← hψ.map_add]
      simp only [add_sub_cancel_left, pairing_add_left, pairing_add_right, pairing_sub_left,
        pairing_smul_left, pairing_self]
      ring_nf)
    ((smul_right_injective _ (by simp)).comp (sub_left_injective.comp P.injective_padic)) w
  simpa only [norm_mul, P.norm_coeff, norm_char hψ, mul_one, Complex.norm_of_nonneg (Real.exp_nonneg _)]
    using le_of_tendsto' this.norm (norm_ballMean_le (C := C) fun z => by simpa using hC z)

theorem hasSum_theta_mul_conj {τ : Matrix n n ℂ} (hτ : τ ∈ upperHalfSpace n) (y z : n ⊕ n → ℚ_[p]) :
    HasSum (fun w : n ⊕ n → awayInt p => meanSquare τ * weight τ (castVec ℝ w) * (parity (splitForm w) *
      (characteristic (stdChar p) (castVec _ w - (y - z)) *
        stdChar p ((pairing (castVec _ w) (y + z) - pairing y z) / 2)))) (theta τ y * conj (theta τ z)) := by
  obtain ⟨a, t, ht, rfl⟩ : ∃ (a : n ⊕ n → awayInt p) (t : _), ‖t‖ ≤ 1 ∧ y = z + castVec _ (a + a) + t := by
    refine ⟨fun i => ⟨_, fract_mem ((y i - z i) / 2)⟩, _, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_,
      (add_sub_cancel ..).symm⟩
    exact integral_of_eq (integral_mul (Half.norm_two_le p) (norm_sub_fract ((y i - z i) / 2)))
      (by simp [castVec]; ring)
  have hi : Function.Injective fun m : n ⊕ n → ℤ => Int.cast ∘ m + (a + a) :=
    (add_left_injective _).comp Int.cast_injective.comp_left
  have hw (w : n ⊕ n → awayInt p) :
      castVec _ w - (z + castVec _ (a + a) + t - z) = castVec _ (w - (a + a)) + -t := by
    rw [map_sub]
    abel
  simp only [hw, characteristic_add stdChar_isUnramified _ ((norm_neg t).trans_le ht)]
  rw [theta_add_integral _ _ ht, mul_assoc, ← hi.hasSum_iff]
  · refine ((hasSum_theta_add_mul_conj hτ (a := fun i => (a + a) i) (by simp) z).mul_left _).congr_fun
      fun m => ?_
    have hx : parity (splitForm (Int.cast ∘ m + (a + a))) =
        parity (splitForm (Int.cast ∘ m) + pairing (Int.cast ∘ m) (a + a)) := parity_congr <| by
      rw [← sub_sub, ← two_smul (awayInt p), pairing_smul_right]
      exact (two_dvd_splitForm_sub ..).sub (dvd_mul_right ..)
    rw [Function.comp_apply, add_sub_cancel_right, hx, productCoeff, mul_left_comm (stdChar p _),
      mul_assoc (_ * _) (e _), parity, div_mul_eq_mul_div, mul_div_assoc,
      show castVec (p := p) ℚ_[p] (Int.cast ∘ m) = Int.cast ∘ m by ext; simp [castVec], characteristic,
      ite_eq_left (norm_intCast_le m)]
    simp only [← AddChar.map_add_eq_mul, ← AddChar.map_sub_eq_div]
    refine congrArg₂ (fun v x => (meanSquare τ : ℂ) * weight τ v * x) (by ext; simp [castVec])
      (congrArg₂ (fun x y => e x * stdChar p y) (by simp [splitForm, pairing]) ?_)
    simp only [splitForm, pairing, castVec, AddMonoidHom.mk'_apply, Pi.add_apply, Pi.neg_apply, Function.comp]
    push_cast
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Fintype.sum_congr _ _ fun i => by ring
  · intro w hw
    rw [characteristic, ite_eq_right fun h => hw ?_]
    · simp
    choose m hm using fun i => exists_int_of_norm_le_one ((w - (a + a)) i).2 ((norm_le_pi_norm _ i).trans h)
    exact ⟨m, eq_sub_iff_add_eq.1 (funext fun i => Subtype.ext (hm i).symm)⟩

theorem exists_expands (h : IsThetaNull ψ F) (h0 : F ≠ 0) :
    ∃ P : Frequencies p n, P.Expands ψ F (characteristic ψ) := by
  obtain ⟨τ, u, hτ, ⟨ν, hu, hψ⟩, κ, h⟩ := h
  have hκ : κ ≠ 0 := fun hκ => h0 (funext fun y => by simp [h, hκ])
  have hc := meanSquare_pos hτ
  obtain ⟨B, hB, hM⟩ := exists_eq_transpose_mul ((posDef_metric hτ).smul Real.pi_div_two_pos)
  obtain ⟨v, huv, hvu⟩ := isUnit_iff_exists.1 hu.isUnit
  have inv {u v : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]} (h : u * v = 1) : Function.LeftInverse (act u) (act v) :=
    fun y => by rw [← act_mul, h, Weyl.act_eq]; simp
  have h₁ (u) (y z : n ⊕ n → ℚ_[p]) : act u (y + z) = act u y + act u z := mulVec_add ..
  have hK (m) : characteristic ψ m = characteristic (stdChar p) (act u m) := by
    rw [characteristic, characteristic,
      (norm_act_le u m).antisymm (by simpa only [inv hvu m] using norm_act_le v (act u m)), hψ]
    refine ite_congr rfl (fun hm => (stdChar_congr ?_).symm) fun _ => rfl
    let m' : n ⊕ n → ℤ_[p] := fun i => ⟨m i, (norm_le_pi_norm m i).trans hm⟩
    obtain ⟨c, hc⟩ := hu.2 m'
    have hc : splitForm (act u m) - (ν : ℤ_[p]) * splitForm m = 2 * c := by
      have := congrArg PadicInt.Coe.ringHom hc
      rwa [map_sub, map_mul, map_splitForm, map_splitForm, comp_mulVec] at this
    exact integral_of_eq c.2 (by linear_combination hc / 2)
  refine ⟨{
    padic := .mk' (fun w => act v (castVec _ w)) fun _ _ => by rw [map_add, h₁]
    real := .mk' (fun w => .toLp 2 (B *ᵥ castVec ℝ w)) fun _ _ => by simp [mulVec_add]
    coeff w := κ * conj κ * meanSquare τ * parity (splitForm w)
    scale := ‖κ‖ * ‖κ‖ * meanSquare τ
    injective_padic := (inv huv).injective.comp (injective_castVec _)
    denseRange_padic := (inv hvu).surjective.denseRange.comp denseRange_castVec
      (continuous_const.matrix_mulVec continuous_id)
    injective_real := (WithLp.toLp_injective 2).comp
      ((mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det B).2 hB.isUnit)).comp (injective_castVec _))
    scale_pos := by positivity
    norm_coeff w := by simp [parity, norm_e, abs_of_pos hc]
    coeff_add w v := by rw [← two_smul (awayInt p) v, parity_congr (two_dvd_splitForm_sub ..)] }, fun y z => ?_⟩
  rw [h, h, map_mul, mul_mul_mul_comm]
  refine ((hasSum_theta_mul_conj hτ _ _).mul_left _).congr_fun fun w => ?_
  have hw (x) : Real.exp (-‖WithLp.toLp 2 (B *ᵥ x)‖ ^ 2) = weight τ x := by
    rw [weight, lengthSq, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, hM, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, ← real_inner_self_eq_norm_sq]
    rfl
  have h₂ (y z) : act u (y - z) = act u y - act u z := mulVec_sub ..
  simp only [AddMonoidHom.mk'_apply, hw, hK, hψ, ← mul_div_assoc, mul_sub, ← pairing_act hu, h₁, h₂, inv huv _]
  ring

end MainClauses.AnabelianReciprocity.Forms.Theta.Cusp
