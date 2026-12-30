import Mathlib

namespace PadicSections
namespace Y

open HahnSeries

variable {K : Type*} [Field K]

noncomputable def LaurentDerivativeFun (s : LaurentSeries K) : LaurentSeries K where
  coeff n := ((n + 1 : ℤ) : K) * s.coeff (n + 1)
  isPWO_support' := by
    refine ((s.isPWO_support).image_of_monotone (f := fun n : ℤ => n - 1)
      (fun a b h => by simpa using h)).mono ?_
    intro n hn
    refine ⟨n + 1, ?_, by simp⟩
    intro h0
    apply hn
    simp [h0]

theorem laurentDerivativeFun_coeff (s : LaurentSeries K) (n : ℤ) :
    (LaurentDerivativeFun s).coeff n = ((n + 1 : ℤ) : K) * s.coeff (n + 1) := rfl

theorem coeff_ofPowerSeries_eq_zero_of_neg (P : PowerSeries K) {m : ℤ} (hm : m < 0) :
    (HahnSeries.ofPowerSeries ℤ K P).coeff m = 0 := by
  rw [ofPowerSeries_apply, embDomain_of_notMem_range]
  simp only [Nat.castOrderEmbedding_apply, Set.mem_range, not_exists]
  intro k hk
  omega

theorem laurentDerivativeFun_single (a : ℤ) (P : PowerSeries K) :
    LaurentDerivativeFun (single a 1 * HahnSeries.ofPowerSeries ℤ K P) =
      single (a - 1) 1 * HahnSeries.ofPowerSeries ℤ K
        (PowerSeries.X * PowerSeries.derivative (R := K) P + PowerSeries.C (a : K) * P) := by
  ext n
  rw [laurentDerivativeFun_coeff]
  have e1 : n + 1 = (n + 1 - a) + a := by ring
  have e2 : n = (n + 1 - a) + (a - 1) := by ring
  rw [e1, coeff_single_mul_add, one_mul]
  conv_rhs => rw [e2, coeff_single_mul_add, one_mul]
  rcases lt_or_ge (n + 1 - a) 0 with hm | hm
  · rw [coeff_ofPowerSeries_eq_zero_of_neg _ hm, coeff_ofPowerSeries_eq_zero_of_neg _ hm, mul_zero]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n + 1 - a = k := ⟨(n + 1 - a).toNat, by omega⟩
    rw [hk, ofPowerSeries_apply_coeff, ofPowerSeries_apply_coeff, map_add, PowerSeries.coeff_C_mul]
    rcases k with _ | j
    · rw [PowerSeries.coeff_zero_X_mul, zero_add]
      simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast
      ring

theorem laurentDerivativeFun_mul (x y : LaurentSeries K) :
    LaurentDerivativeFun (x * y) = x * LaurentDerivativeFun y + y * LaurentDerivativeFun x := by
  set a := x.order
  set b := y.order
  set P := x.powerSeriesPart
  set Q := y.powerSeriesPart
  have hx : x = single a 1 * HahnSeries.ofPowerSeries ℤ K P :=
    (LaurentSeries.single_order_mul_powerSeriesPart x).symm
  have hy : y = single b 1 * HahnSeries.ofPowerSeries ℤ K Q :=
    (LaurentSeries.single_order_mul_powerSeriesPart y).symm
  have hxy : x * y = single (a + b) 1 * HahnSeries.ofPowerSeries ℤ K (P * Q) := by
    rw [hx, hy, map_mul]
    calc _ = (single a (1 : K) * single b 1) * (HahnSeries.ofPowerSeries ℤ K P *
        HahnSeries.ofPowerSeries ℤ K Q) := by ring
      _ = _ := by rw [single_mul_single, mul_one]
  rw [hxy, laurentDerivativeFun_single]
  conv_rhs => rw [hx, hy, laurentDerivativeFun_single, laurentDerivativeFun_single]
  set Ps := HahnSeries.ofPowerSeries ℤ K P
  set Qs := HahnSeries.ofPowerSeries ℤ K Q
  set A' := HahnSeries.ofPowerSeries ℤ K
    (PowerSeries.X * PowerSeries.derivative (R := K) Q + PowerSeries.C (b : K) * Q)
  set B' := HahnSeries.ofPowerSeries ℤ K
    (PowerSeries.X * PowerSeries.derivative (R := K) P + PowerSeries.C (a : K) * P)
  have h1 : (single a (1 : K) : LaurentSeries K) * single (b - 1) 1 = single (a + b - 1) 1 := by
    rw [single_mul_single, mul_one]; congr 1; ring
  have h2 : (single b (1 : K) : LaurentSeries K) * single (a - 1) 1 = single (a + b - 1) 1 := by
    rw [single_mul_single, mul_one]; congr 1; ring
  calc _ = single (a + b - 1) 1 * HahnSeries.ofPowerSeries ℤ K
        (P * (PowerSeries.X * PowerSeries.derivative (R := K) Q + PowerSeries.C (b : K) * Q) +
         Q * (PowerSeries.X * PowerSeries.derivative (R := K) P + PowerSeries.C (a : K) * P)) := by
        congr 2
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        push_cast
        rw [map_add]
        ring
    _ = _ := by
      have h12 := h2.trans h1.symm
      rw [map_add, map_mul, map_mul, mul_add, ← h1]
      linear_combination (-(Qs * B')) * h12

theorem laurentDerivativeFun_add (x y : LaurentSeries K) :
    LaurentDerivativeFun (x + y) = LaurentDerivativeFun x + LaurentDerivativeFun y := by
  ext n
  simp only [laurentDerivativeFun_coeff, HahnSeries.coeff_add]
  ring

theorem laurentDerivativeFun_smul (c : K) (x : LaurentSeries K) :
    LaurentDerivativeFun (c • x) = c • LaurentDerivativeFun x := by
  ext n
  simp only [laurentDerivativeFun_coeff, HahnSeries.coeff_smul, smul_eq_mul]
  ring

theorem laurentDerivativeFun_one : LaurentDerivativeFun (1 : LaurentSeries K) = 0 := by
  ext n
  rw [laurentDerivativeFun_coeff, HahnSeries.coeff_one, HahnSeries.coeff_zero]
  split_ifs with h
  · rw [h]; simp
  · simp

theorem laurentDerivativeFun_X : LaurentDerivativeFun (single (1 : ℤ) (1 : K)) = 1 := by
  ext n
  rw [laurentDerivativeFun_coeff, HahnSeries.coeff_single, HahnSeries.coeff_one]
  by_cases h : n = 0
  · subst h; simp
  · have : n + 1 ≠ 1 := by omega
    simp [h, this]

noncomputable def LaurentDerivation : Derivation K (LaurentSeries K) (LaurentSeries K) where
  toFun := LaurentDerivativeFun
  map_add' := laurentDerivativeFun_add
  map_smul' := fun c x => by
    have hc : algebraMap K (LaurentSeries K) c = HahnSeries.C c := by
      rw [HahnSeries.algebraMap_apply']; simp
    rw [RingHom.id_apply, Algebra.smul_def, hc, HahnSeries.C_mul_eq_smul, laurentDerivativeFun_smul]
  map_one_eq_zero' := laurentDerivativeFun_one
  leibniz' := fun x y => by
    change LaurentDerivativeFun (x * y) = x • LaurentDerivativeFun y + y • LaurentDerivativeFun x
    rw [laurentDerivativeFun_mul, smul_eq_mul, smul_eq_mul]

theorem laurentDerivation_apply (x : LaurentSeries K) : LaurentDerivation x = LaurentDerivativeFun x := rfl

theorem laurentDerivativeFun_reg {s : LaurentSeries K} (hs : ∀ n : ℤ, n < 0 → s.coeff n = 0) :
    ∀ n : ℤ, n < 0 → (LaurentDerivativeFun s).coeff n = 0 := by
  intro n hn
  rw [laurentDerivativeFun_coeff]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [hs _ h, mul_zero]
  · rw [h]; simp

end Y
end PadicSections
