import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.QuaternionActionOnCover.CoverNontrivial
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

section Q
variable {K A : Type} [Field K] [Ring A] [Algebra K A]

theorem re_eq_zero_of_liftHom_eq_zero (h2 : (2 : K) ≠ 0) {m n : K} (hm : m ≠ 0) (hn : n ≠ 0) (q : QuaternionAlgebra.Basis A m 0 n)
    (hfaith : ∀ c : K, algebraMap K A c = 0 → c = 0) (y : QuaternionAlgebra K m 0 n) (hy : q.liftHom y = 0) :
    y.re = 0 := by
  let i : QuaternionAlgebra K m 0 n := ⟨0, 1, 0, 0⟩
  let j : QuaternionAlgebra K m 0 n := ⟨0, 0, 1, 0⟩
  let k : QuaternionAlgebra K m 0 n := ⟨0, 0, 0, 1⟩
  have e : y + m⁻¹ • (i * y * i) + n⁻¹ • (j * y * j) - (m * n)⁻¹ • (k * y * k) =
      (⟨4 * y.re, 0, 0, 0⟩ : QuaternionAlgebra K m 0 n) := by
    obtain ⟨a1, a2, a3, a4⟩ := y
    ext <;> simp [i, j, k, QuaternionAlgebra.mk_mul_mk] <;> field_simp <;> ring
  have h := congrArg q.liftHom e
  rw [map_sub, map_add, map_add, map_smul, map_smul, map_smul, map_mul, map_mul, map_mul, map_mul, map_mul,
    map_mul, hy] at h
  simp only [mul_zero, zero_mul, smul_zero, add_zero, sub_zero] at h
  have hc : q.liftHom (⟨4 * y.re, 0, 0, 0⟩ : QuaternionAlgebra K m 0 n) = algebraMap K A (4 * y.re) := by
    simp [QuaternionAlgebra.Basis.lift]
  rw [hc] at h
  have h4 := hfaith _ h.symm
  have h4' : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  exact (mul_eq_zero.1 h4).resolve_left h4'

theorem eq_zero_of_liftHom_eq_zero (h2 : (2 : K) ≠ 0) {m n : K} (hm : m ≠ 0) (hn : n ≠ 0) (q : QuaternionAlgebra.Basis A m 0 n)
    (hfaith : ∀ c : K, algebraMap K A c = 0 → c = 0) (x : QuaternionAlgebra K m 0 n) (hx : q.liftHom x = 0) :
    x = 0 := by
  let i : QuaternionAlgebra K m 0 n := ⟨0, 1, 0, 0⟩
  let j : QuaternionAlgebra K m 0 n := ⟨0, 0, 1, 0⟩
  let k : QuaternionAlgebra K m 0 n := ⟨0, 0, 0, 1⟩
  have z : ∀ u : QuaternionAlgebra K m 0 n, q.liftHom (u * x) = 0 := fun u => by rw [map_mul, hx, mul_zero]
  have r0 := re_eq_zero_of_liftHom_eq_zero h2 hm hn q hfaith x hx
  have r1 := re_eq_zero_of_liftHom_eq_zero h2 hm hn q hfaith _ (z i)
  have r2 := re_eq_zero_of_liftHom_eq_zero h2 hm hn q hfaith _ (z j)
  have r3 := re_eq_zero_of_liftHom_eq_zero h2 hm hn q hfaith _ (z k)
  obtain ⟨a1, a2, a3, a4⟩ := x
  simp [i, j, k, QuaternionAlgebra.mk_mul_mk] at r0 r1 r2 r3
  ext <;> simp_all

theorem isUnit_liftHom_of_norm_ne_zero {m n : K} (q : QuaternionAlgebra.Basis A m 0 n) (x : QuaternionAlgebra K m 0 n)
    (hN : x.re ^ 2 - m * x.imI ^ 2 - n * x.imJ ^ 2 + m * n * x.imK ^ 2 ≠ 0) : IsUnit (q.liftHom x) := by
  set N := x.re ^ 2 - m * x.imI ^ 2 - n * x.imJ ^ 2 + m * n * x.imK ^ 2
  have e1 : x * (N⁻¹ • star x) = 1 := by
    obtain ⟨a1, a2, a3, a4⟩ := x
    ext <;> simp [N, QuaternionAlgebra.mk_mul_mk] at hN ⊢ <;> field_simp <;> ring
  have e2 : (N⁻¹ • star x) * x = 1 := by
    obtain ⟨a1, a2, a3, a4⟩ := x
    ext <;> simp [N, QuaternionAlgebra.mk_mul_mk] at hN ⊢ <;> field_simp <;> ring
  refine ⟨⟨q.liftHom x, q.liftHom (N⁻¹ • star x), ?_, ?_⟩, rfl⟩
  · rw [← map_mul, e1, map_one]
  · rw [← map_mul, e2, map_one]

end Q
end PadicSections.G.LocalCurveModels
