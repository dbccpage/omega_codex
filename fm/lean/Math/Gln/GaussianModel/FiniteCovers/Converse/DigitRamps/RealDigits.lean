import Gln.GaussianModel.FiniteCovers.Converse.DigitRamps.TwoAdicBits
import Gln.GaussianModel.FiniteCovers.Converse.DigitRamps.CarryFreeAddition

namespace FiniteCoverTheory.Converse
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Function Real Filter RampLaws

variable {s N N' B : ℕ} {L : Lin} [World L] {C : Constants L} {G : Gauss C}

theorem RampLaws.serves_real (M : Model G (Point s N)) {i e₂} {e : Fin s → ℝ} {δ Λ : ℝ} (p : 0 < B) (pos : 0 < e i)
    (near : ∀ j ≠ i, |e j| * 2 ^ B ≤ e i) (few : √(3 * s * N / B) ≤ δ) (long : 2 ^ N / e i + 1 ≤ Λ) :
    Serves M (weightedFlag₂ M (weight N' (N' + 1 + · / B))) (weightedFlag₂ M (lower (weight N' (N' + 1 + · / B)) (.inr i) 1)) δ e₂ e Λ := by
  have b := Nat.two_pow_pos B
  have small (j) (n : j ≠ i) : |e j / e i| * (2 ^ B : ℕ) ≤ 1 := by
    rw [abs_div, abs_of_pos pos, div_mul_eq_mul_div, div_le_one pos]; exact_mod_cast near j n
  let F j (z : ℕ) := ⌊e j / e i * (2 ^ B : ℕ) * z⌋
  let g (v : Point s N) j := shear (2 ^ B) (F j) (N / B) (v.2 i).val (v.2 j).val
  let n (v : Point s N) := ⌊(v.2 i).val / e i⌋
  let f (v : Point s N) : Point s N := (fun j => v.1 j + n v * (e₂ j : ℤ_[2]).toZModPow N, update (g v ·) i (v.2 i))
  have self v : (f v).2 i = v.2 i := by simp only [f, update_self]
  have other v {j} (n : j ≠ i) : ((f v).2 j).val = g v j := by
    have : 2 ^ N = 2 ^ (N % B) * (2 ^ B) ^ (N / B) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    simp only [f, update_of_ne n]; exact ZMod.val_cast_of_lt ((shear_lt b ((ZMod.val_lt _).trans_eq this)).trans_eq this.symm)
  have inj : Injective f := fun v v' q => by
    have r : v.2 i = v'.2 i := by rw [← self, q, self]
    refine Prod.ext (funext fun j => by simpa [f, n, r] using congrArg (·.1 j) q) (funext fun j => ?_)
    rcases eq_or_ne j i with rfl | n; · exact r
    have := other v n
    rw [q, other _ n] at this; simp only [g, r] at this
    exact ZMod.val_injective _ (shear_inj b this.symm)
  refine serves_ramp_lower_of_gate M (γ := .ofBijective f (Finite.injective_iff_bijective.1 inj)) ?_
    (fun v (j : {j // j ≠ i}) => g v j - (v.2 j).val - F j ((v.2 i).val / 2 ^ B)) (le_trans (sqrt_le_sqrt ?_) few) fun v v' a c => ?_
  · rintro δ one (j | j) l lt - v v' a
    · have r : v.2 i = v'.2 i := a.eq (.inr i) fun m => by simp [lower, weight]; grind
      refine Falls.bit_eq (fun _ _ _ _ _ _ => by simp [lower, weight]; omega) lt a (by simp [f, n, r])
    rcases eq_or_ne j i with rfl | n
    · simpa [bit, self] using a (.inr j) l le_rfl
    simp only [bit, Sum.elim_inr, Equiv.ofBijective_apply, other _ n]
    refine div_iff.1 ?_ l (Nat.mul_div_le l B)
    rw [pow_mul]
    apply shear_congr b <;> rw [← pow_mul, mul_comm] <;> refine div_iff.2 fun m q => a (.inr _) m ?_ <;>
      have := (Nat.le_div_iff_mul_le p).2 q <;> simp [lower, weight, n] <;> omega
  · grw [ent_pi_le, Finset.sum_le_card_nsmul _ _ (3 * (N / B) : ℝ), nsmul_eq_mul, Finset.card_univ, Fintype.card_subtype_le]
    · exact le_of_eq (by simp; ring)
    rintro ⟨j, n⟩ -
    obtain ⟨S, card, h⟩ := exists_carries b (small j n) (N / B)
    have m (v : Point s N) := h (v.2 i).val ((ZMod.val_lt _).trans (by rw [← pow_mul]; gcongr; exacts [one_lt_two, Nat.lt_mul_div_succ N p])) (v.2 j).val
    have : 0 < S.card := Finset.card_pos.2 ⟨_, m 0⟩
    refine (ent_le_of_mem m).trans ((logb_le_logb_of_le (y := (2 ^ 3) ^ (N / B)) one_lt_two (by positivity) (mod_cast card)).trans ?_)
    grw [logb_pow, logb_pow, logb_self_eq_one one_lt_two, Nat.cast_div_le]; simp [mul_comm]
  have fl : |(n v - n v' : ℤ) - ((v.2 i).val - (v'.2 i).val) / e i| ≤ 1 := by
    rw [sub_div, Int.cast_sub, abs_le]; simp only [n]; generalize (v.2 i).val / e i = x, (v'.2 i).val / e i = y
    constructor <;> linarith [Int.floor_le x, Int.floor_le y, Int.lt_floor_add_one x, Int.lt_floor_add_one y]
  refine ⟨n v - n v', ?_, fun j => ⟨?_, 0, ?_⟩⟩
  · have lt (u : ZMod (2 ^ N)) : (u.val : ℝ) ≤ 2 ^ N := mod_cast u.val_le
    have := (abs_sub_abs_le_abs_sub ..).trans fl
    grw [sub_le_iff_le_add'.1 this, abs_div, abs_of_pos pos, abs_sub_le_of_nonneg_of_le (Nat.cast_nonneg _) (lt _) (Nat.cast_nonneg _) (lt _), long]
  · have : v.1 j = v'.1 j := a.eq (.inl j) (by simp)
    simp [f, this, sub_mul]
  have E := mul_le_mul fl (norm_le_pi_norm e j) (norm_nonneg _) zero_le_one
  rw [norm_eq_abs, ← abs_mul, sub_mul, div_mul_eq_mul_div, mul_div_assoc, abs_le] at E
  simp only [Equiv.ofBijective_apply, Int.cast_zero, abs_le]
  rcases eq_or_ne j i with rfl | n
  · rw [div_self pos.ne'] at E; rw [self, self]; constructor <;> linarith
  have R (y : ℕ) : |F j (y / 2 ^ B) - e j / e i * y| ≤ 2 := by
    have := abs_round_le b (small j n) y
    simp only [F, abs_le] at this ⊢; generalize e j / e i * (2 ^ B : ℕ) * (y / 2 ^ B : ℕ) = x at this
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  have r : v.2 j = v'.2 j := a.eq (.inr j) (by simp [n])
  replace c := congrArg (Int.cast (R := ℝ)) (congrFun c ⟨j, n⟩)
  simp only [Int.cast_sub, Int.cast_natCast, r] at c
  rw [other _ n, other _ n]; constructor <;> linarith [abs_le.1 (R (v.2 i).val), abs_le.1 (R (v'.2 i).val)]

variable (s G) in
theorem exists_real_digitRamp {ε : ℝ} (p : 0 < ε) : ∃ η > 0, ∀ᶠ N in atTop, ∀ M : Model G (Point s N), ∀ N' ≤ N,
    ∃ (R : L.SubspaceFlag) (R' : Fin s ⊕ Fin s → L.SubspaceFlag), IsDigitRamp M (lowPart N') R R' ∧
      (∀ i e₂, Cong 1 e₂ (Pi.single i 1) → Serves M R (R' (.inl i)) 0 e₂ 0 (2 ^ N')) ∧
        ∀ i e₂ e, ∀ t > (0 : ℝ), ‖t⁻¹ • e - Pi.single i 1‖ ≤ η → Serves M R (R' (.inr i)) (ε * √N) e₂ e (2 * 2 ^ N / t + 1) := by
  obtain ⟨B, big⟩ := exists_nat_gt (3 * s / ε ^ 2)
  have b : (0 : ℝ) < B := big.trans_le' (by positivity)
  refine ⟨2⁻¹ / 2 ^ B, by positivity, (isRamp s G).mono fun N H M N' l => ⟨_, _, H M (weight N' (N' + 1 + · / B)) _ ?_ fun v v' => ?_,
    fun i e₂ h => serves_adic M l h (.inl rfl), fun i e₂ e t q h => ?_⟩⟩
  · rintro (_ | _) m _ <;> simp only [weight, Sum.elim_inl, Sum.elim_inr] <;> have := m.div_le_self B <;> omega
  · simp [lowPart, Agree, weight, bit, funext_iff, mod_iff, ← Nat.eq_iff_testBit_eq, (ZMod.val_injective _).eq_iff]
  have near j := (norm_le_pi_norm _ j).trans h
  have half : t / 2 ≤ e i := by
    have := (abs_le.1 ((near i).trans (div_le_self (by simp) (one_le_pow₀ one_le_two)))).1
    simp at this
    rw [div_eq_mul_inv, ← le_inv_mul_iff₀ q]; linarith
  refine serves_real M (mod_cast b) (by linarith) (fun j n => ?_) ?_ (by grw [← half]; exact le_of_eq (by field_simp))
  · have : t⁻¹ * |e j| ≤ 2⁻¹ / 2 ^ B := by simpa [n, abs_of_pos q] using near j
    rw [le_div_iff₀ (by positivity), mul_assoc, inv_mul_le_iff₀ q] at this; linarith
  · rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt N.cast_nonneg, mul_div_right_comm]; gcongr
    exact (div_le_comm₀ (by positivity) b).1 big.le

end FiniteCoverTheory.Converse
