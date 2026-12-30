import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.LevelDataStatements

open Finset
noncomputable section
namespace HeightLimitLattices.Dat
open MumfordTateTateForms

theorem summable_int {c : ℝ} (hc : 0 < c) : Summable fun m : ℤ => Real.exp (-c * |(m : ℝ)|) := by
  have h : Summable fun m : ℕ => Real.exp (-c * m) := by
    simpa [mul_comm] using Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hc)
  exact Summable.of_nat_of_neg (by simpa using h) (by simpa using h)

theorem summable_pi (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun m : Fin n → ℤ => Real.exp (-c * ∑ i, |(m i : ℝ)|) := by
  classical
  refine summable_of_sum_le (c := ∏ _i : Fin n, ∑' m : ℤ, Real.exp (-c * |(m : ℝ)|))
    (fun _ => (Real.exp_pos _).le) fun s => ?_
  calc ∑ m ∈ s, Real.exp (-c * ∑ i, |(m i : ℝ)|)
      ≤ ∑ m ∈ (Fintype.piFinset fun i => s.image (fun x : Fin n → ℤ => x i) : Finset (Fin n → ℤ)), Real.exp (-c * ∑ i, |(m i : ℝ)|) :=
        sum_le_sum_of_subset_of_nonneg (fun m hm => Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hm)
          fun _ _ _ => (Real.exp_pos _).le
    _ = ∏ i, ∑ z ∈ (s.image (fun x : Fin n → ℤ => x i) : Finset ℤ), Real.exp (-c * |(z : ℝ)|) := by
        rw [Finset.prod_univ_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [mul_sum, Real.exp_sum]
    _ ≤ _ := by
        gcongr with i
        exact (summable_int hc).sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

theorem norm_expTwoPiI₁₀ (x : ℝ) : ‖ee x‖ = 1 := by
  have : 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [ee, this, Complex.norm_exp_ofReal_mul_I]

def sh {n : ℕ} (R : ℕ) (a : Fin n → Fin (2 * R + 1)) : Fin n → ℤ := fun l => ((a l : ℕ) : ℤ) - R

theorem trunc (n : ℕ) {c : ℝ} (hc : 0 < c) : ∃ S : ℝ, 0 ≤ S ∧ ∀ (B : ℝ) (f : (Fin n → ℝ) → ℂ), 0 ≤ B → Four B c f →
    (∀ x, ‖f x‖ ≤ B * Real.exp S) ∧ ∀ R : ℕ, ∃ k : (Fin n → Fin (2 * R + 1)) → ℂ, ∀ x,
      ‖f x - ∑ a, k a * ee (∑ i, (sh R a i : ℝ) * x i)‖ ≤ B * Real.exp (S - c / 2 * R) := by
  classical
  have hs := summable_pi n (half_pos hc)
  set S := ∑' m : Fin n → ℤ, Real.exp (-(c / 2) * ∑ i, |(m i : ℝ)|) with hS
  have S0 : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  have SE : S ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
  refine ⟨S, S0, fun B f hB ⟨a, ha, hf⟩ => ?_⟩
  have key : ∀ (s : Finset (Fin n → ℤ)) (R : ℝ), (∀ m ∉ s, R ≤ ∑ i, |(m i : ℝ)|) → ∀ x,
      ‖f x - ∑ m ∈ s, a m * ee (∑ i, (m i : ℝ) * x i)‖ ≤ B * Real.exp (S - c / 2 * R) := by
    intro s R hR x
    have h1 : HasSum (fun m => if m ∈ s then a m * ee (∑ i, (m i : ℝ) * x i) else 0)
        (∑ m ∈ s, a m * ee (∑ i, (m i : ℝ) * x i)) := by
      have := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := s)
        (f := fun m => if m ∈ s then a m * ee (∑ i, (m i : ℝ) * x i) else 0) fun b hb => if_neg hb
      rwa [sum_congr rfl fun m hm => if_pos hm] at this
    have h2 := ((hf x).sub h1).norm_le_of_bounded (hs.hasSum.mul_left (B * Real.exp (-(c / 2) * R))) fun m => by
      split_ifs with hm
      · rw [sub_self, norm_zero]; positivity
      · rw [sub_zero, norm_mul, norm_expTwoPiI₁₀, mul_one, mul_assoc, ← Real.exp_add]
        refine (ha m).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB)
        nlinarith [hR m hm]
    refine h2.trans ?_
    rw [mul_assoc, sub_eq_add_neg, Real.exp_add, neg_mul, mul_comm (Real.exp S)]
    gcongr
  refine ⟨fun x => by simpa using key ∅ 0 (fun m _ => sum_nonneg fun _ _ => abs_nonneg _) x, fun R =>
    ⟨fun b => a (sh R b), fun x => ?_⟩⟩
  have inj : Function.Injective (sh (n := n) R) := fun b b' h => funext fun l => Fin.ext (by
    have := congrFun h l; simp only [sh] at this; omega)
  have := key (univ.image (sh R)) R (fun m hm => ?_) x
  · rwa [sum_image fun _ _ _ _ h => inj h] at this
  · by_contra hlt
    have hb : ∀ i, |m i| < R := fun i => by
      have := (single_le_sum (f := fun i => |(m i : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans_lt (not_le.1 hlt)
      exact_mod_cast this
    refine hm (mem_image.2 ⟨fun l => ⟨(m l + R).toNat, ?_⟩, mem_univ _, funext fun l => ?_⟩)
    · have := abs_lt.1 (hb l); omega
    · have := abs_lt.1 (hb l); simp only [sh]; omega

theorem expTwoPiI_intCast_div (N : ℕ) [NeZero N] (k : ℤ) : ee (k / N) = ZMod.stdAddChar (k : ZMod N) := by
  rw [ZMod.stdAddChar_coe, ee]; congr 1; push_cast; ring

theorem expTwoPiI_one_div_pow (N : ℕ) [NeZero N] (k : ℕ) : ee (1 / N) ^ k = ZMod.stdAddChar (k : ZMod N) := by
  have := expTwoPiI_intCast_div N 1
  simp only [Int.cast_one] at this
  rw [this, ← AddChar.map_nsmul_eq_pow]; simp

theorem isPrimitiveRoot_expTwoPiI_one_div₃ (N : ℕ) [NeZero N] : IsPrimitiveRoot (ee (1 / N)) N := by
  convert Complex.isPrimitiveRoot_exp N (NeZero.ne N) using 1
  rw [ee]; congr 1; push_cast; ring

theorem exp_sum_eq_stdAddChar_dotProduct {n : ℕ} (N : ℕ) [NeZero N] (a : Fin n → ℤ) (y : Fin n → ZMod N) :
    ee (∑ i, (a i : ℝ) * pt N y i) = ZMod.stdAddChar ((fun i => (a i : ZMod N)) ⬝ᵥ y) := by
  have := expTwoPiI_intCast_div N (∑ i, a i * (y i).val)
  convert this using 2
  · simp [pt, sum_div, mul_div_assoc]
  · simp [dotProduct]

end HeightLimitLattices.Dat
