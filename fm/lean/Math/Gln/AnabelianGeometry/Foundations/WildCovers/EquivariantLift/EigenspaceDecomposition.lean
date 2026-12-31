import Mathlib

open Matrix Finset

namespace PadicSections
namespace Y

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def RootOfUnityEigenProjection (n : ℕ) (ζ : K) (D : Matrix ι ι K) (a : ZMod n) : Matrix ι ι K :=
  (n : K)⁻¹ • ∑ k ∈ range n, ((ζ⁻¹) ^ a.val • D) ^ k

theorem rootOfUnityEigenProjection_comm (n : ℕ) (ζ : K) (D Y : Matrix ι ι K) (a : ZMod n) (h : Y * D = D * Y) :
    Y * RootOfUnityEigenProjection n ζ D a = RootOfUnityEigenProjection n ζ D a * Y := by
  unfold RootOfUnityEigenProjection
  have hc : Commute Y ((ζ⁻¹) ^ a.val • D) := Commute.smul_right h _
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => (hc.pow_right k).eq

theorem mul_rootOfUnityEigenProjection (n : ℕ) [NeZero n] (ζ : K) (D : Matrix ι ι K) (a : ZMod n) (hζ : ζ ^ n = 1)
    (hD : D ^ n = 1) : D * RootOfUnityEigenProjection n ζ D a = ζ ^ a.val • RootOfUnityEigenProjection n ζ D a := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hζ
    exact zero_ne_one hζ
  unfold RootOfUnityEigenProjection
  set x := (ζ⁻¹) ^ a.val • D with hxdef
  have hx : x ^ n = 1 := by
    rw [hxdef, smul_pow, hD, ← pow_mul, mul_comm, pow_mul, inv_pow, hζ, inv_one, one_pow, one_smul]
  have hg := mul_geom_sum x n
  rw [hx, sub_self, sub_mul, one_mul, sub_eq_zero] at hg
  have hS : D * (∑ k ∈ range n, x ^ k) = ζ ^ a.val • ∑ k ∈ range n, x ^ k := by
    calc D * (∑ k ∈ range n, x ^ k)
        = (ζ ^ a.val * (ζ⁻¹) ^ a.val) • (D * ∑ k ∈ range n, x ^ k) := by
          rw [← mul_pow, mul_inv_cancel₀ hζ0, one_pow, one_smul]
      _ = ζ ^ a.val • ∑ k ∈ range n, x ^ k := by
          rw [← smul_smul, ← Matrix.smul_mul, ← hxdef, hg]
  rw [Matrix.mul_smul, hS, smul_comm]

theorem rootOfUnityEigenProjection_D (n : ℕ) [NeZero n] (ζ : K) (D : Matrix ι ι K) (a : ZMod n) (hζ : ζ ^ n = 1)
    (hD : D ^ n = 1) : RootOfUnityEigenProjection n ζ D a * D = ζ ^ a.val • RootOfUnityEigenProjection n ζ D a := by
  rw [← rootOfUnityEigenProjection_comm n ζ D D a rfl]
  exact mul_rootOfUnityEigenProjection n ζ D a hζ hD

theorem sum_rootOfUnityEigenProjection_eq_one (n : ℕ) [NeZero n] (ζ : K) (D : Matrix ι ι K) (hζ : IsPrimitiveRoot ζ n)
    (hn : (n : K) ≠ 0) : ∑ a : ZMod n, RootOfUnityEigenProjection n ζ D a = 1 := by
  unfold RootOfUnityEigenProjection
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hin : ∀ k ∈ range n, ∑ a : ZMod n, ((ζ⁻¹) ^ a.val • D) ^ k =
      (∑ j ∈ range n, ((ζ⁻¹) ^ k) ^ j) • D ^ k := by
    intro k _
    rw [Finset.sum_smul]
    refine Finset.sum_nbij (fun a => a.val) ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
    · intro a _ b _ h; exact ZMod.val_injective n h
    · intro j hj
      exact ⟨(j : ZMod n), by simp, ZMod.val_cast_of_lt (Finset.mem_range.mp hj)⟩
    · intro a _
      rw [smul_pow]
      congr 1
      rw [← pow_mul, ← pow_mul, mul_comm]
  rw [Finset.sum_congr rfl hin, Finset.sum_eq_single 0]
  · simp [smul_smul, hn]
  · intro k hk hk0
    have hy : (ζ⁻¹) ^ k ≠ 1 := hζ.inv.pow_ne_one_of_pos_of_lt hk0 (Finset.mem_range.mp hk)
    rw [geom_sum_eq hy, ← pow_mul, mul_comm, pow_mul, hζ.inv.pow_eq_one, one_pow, sub_self,
      zero_div, zero_smul]
  · intro h; exact absurd (Finset.mem_range.mpr (NeZero.pos n)) h

theorem zero_of_eig (D A B X : Matrix ι ι K) (α β : K) (hA : A * D = α • A)
    (hB : D * B = β • B) (hX : X * D = D * X) (hne : α ≠ β) : A * X * B = 0 := by
  have h1 : α • (A * X * B) = β • (A * X * B) := by
    calc α • (A * X * B) = A * D * X * B := by rw [hA, Matrix.smul_mul, Matrix.smul_mul]
      _ = A * X * (D * B) := by rw [Matrix.mul_assoc A D X, ← hX]; simp only [Matrix.mul_assoc]
      _ = β • (A * X * B) := by rw [hB, Matrix.mul_smul]
  have h2 : (α - β) • (A * X * B) = 0 := by rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)

theorem eq_sum_rootOfUnityEigenProjection_conj (n : ℕ) [NeZero n] (ζ : K) (D X : Matrix ι ι K) (hζ : IsPrimitiveRoot ζ n)
    (hn : (n : K) ≠ 0) (hD : D ^ n = 1) (hX : X * D = D * X) :
    X = ∑ a : ZMod n, RootOfUnityEigenProjection n ζ D a * X * RootOfUnityEigenProjection n ζ D a := by
  calc X = (∑ a : ZMod n, RootOfUnityEigenProjection n ζ D a) * X * (∑ b : ZMod n, RootOfUnityEigenProjection n ζ D b) := by
        rw [sum_rootOfUnityEigenProjection_eq_one n ζ D hζ hn, Matrix.one_mul, Matrix.mul_one]
    _ = ∑ a : ZMod n, ∑ b : ZMod n, RootOfUnityEigenProjection n ζ D a * X * RootOfUnityEigenProjection n ζ D b := by
        rw [Finset.sum_mul, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
    _ = ∑ a : ZMod n, RootOfUnityEigenProjection n ζ D a * X * RootOfUnityEigenProjection n ζ D a := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)
        refine zero_of_eig D _ _ X (ζ ^ a.val) (ζ ^ b.val)
          (rootOfUnityEigenProjection_D n ζ D a hζ.pow_eq_one hD) (mul_rootOfUnityEigenProjection n ζ D b hζ.pow_eq_one hD) hX ?_
        intro h
        exact hb (ZMod.val_injective n (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)).symm

end Y
end PadicSections
