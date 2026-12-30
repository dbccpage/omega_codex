import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.RankTwoLemmas
import Gln.GaussianModel.Foundations.Motives.EllipticExample.KernelSize
import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.TateModule

open WeierstrassCurve GaussianFoundations.Motives.Example

namespace GeneralLinearForms.Examples₂
namespace Zeta

theorem norm_sq {a q : ℝ} (h : a ^ 2 ≤ 4 * q) {z : ℂ} (e : z * z = a * z - q) : ‖z‖ ^ 2 = q := by
  have r := congrArg Complex.re e
  have i := congrArg Complex.im e
  simp at r i
  rw [Complex.sq_norm, Complex.normSq_apply]
  have : 2 * z.re - a = 0 := by
    by_cases c : z.im = 0
    · rw [c] at r
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith) (sq_nonneg _))
    · exact (mul_eq_zero.1 (by linear_combination i : (2 * z.re - a) * z.im = 0)).resolve_right c
  linear_combination z.re * this - r

theorem exists_pow (a q : ℤ) (m : ℕ) : ∃ u w : ℤ, ∀ (A : Type) [Ring A] (x : A), x * x = a • x - q • 1 → x ^ m = u • x - w • 1 := by
  induction m with
  | zero => exact ⟨0, -1, fun _ _ _ _ => by simp⟩
  | succ m ih =>
    obtain ⟨u, w, h⟩ := ih
    refine ⟨u * a - w, u * q, fun A _ x e => ?_⟩
    rw [pow_succ, h A x e, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, e]
    module

variable {k : Type} [Field k] [DecidableEq k] [IsAlgClosed k] {W : Affine k} [WeierstrassCurve.IsElliptic W] {π : Module.End ℤ W.Point}

theorem unique {d e : ℤ} (h : HasDeg π d) (h' : HasDeg π e) : d = e := by
  have l (n : ℤ) := (h.line hasDeg_zero (c := e - d) (h'.congr (add_zero _).symm (by ring)) n).nonneg
  by_contra c
  have p : 1 ≤ (e - d) ^ 2 := (sq_pos_iff.2 (sub_ne_zero.2 (Ne.symm c)) : 0 < (e - d) ^ 2)
  nlinarith [l (-(d + 1) * (e - d)), h.nonneg]

theorem quadratic {a q : ℤ} (h : HasDeg π q) (h' : HasDeg (π - 1) (q - a + 1)) : π * π = a • π - q • 1 := by
  obtain ⟨j, j0, e⟩ := h.quadratic h'
  obtain ⟨u, v, r, d⟩ := hasDeg_int (W := W) j
  have : π * π - a • π + q • 1 = 0 := by
    refine LinearMap.ext fun P => ?_
    obtain ⟨Q, rfl⟩ := r.surjective (by have := sq_pos_iff.2 j0; omega) P
    rw [Module.End.intCast_apply, map_zsmul, ← LinearMap.smul_apply, e]; rfl
  rw [← sub_eq_zero, ← this]; abel

omit [IsAlgClosed k] [WeierstrassCurve.IsElliptic W] in
theorem pow_some {q : ℕ} (h : ∀ x y (h : W.Nonsingular x y), ∃ h', π (.some x y h) = .some (x ^ q) (y ^ q) h') (m : ℕ) (x y) (n : W.Nonsingular x y) :
    ∃ h', (π ^ m) (.some x y n) = .some (x ^ q ^ m) (y ^ q ^ m) h' := by
  induction m with
  | zero => simp [n]
  | succ m ih =>
    obtain ⟨n', e⟩ := ih
    rw [pow_succ' π, Module.End.mul_apply, e]
    simpa only [pow_succ, pow_mul] using h _ _ n'

end Zeta
open Zeta

theorem s_zeta : St_zeta := by
  intro F E _ _ _ _ W _ φ m c
  classical
  obtain ⟨π, d, d1, f⟩ := GaussianFoundations.SlidingFunctions.Elliptic.exists_frob ((algebraMap E (AlgebraicClosure E)).comp φ) W (W.map_map φ _).symm
  obtain ⟨π', -, d1', f'⟩ := GaussianFoundations.SlidingFunctions.Elliptic.exists_frob (algebraMap E (AlgebraicClosure E)) (W.map φ) rfl
  have e : π' = π ^ m := by
    refine LinearMap.ext ?_
    rintro (_ | ⟨x, y, n⟩)
    · exact (map_zero π').trans (map_zero _).symm
    · obtain ⟨_, a⟩ := pow_some f m x y n
      obtain ⟨_, b⟩ := f' x y n
      rw [a, b]; simp only [c]
  replace d1 : HasDeg (π - 1) (Nat.card F - weierstrassFrobeniusTrace W + 1) := d1.congr rfl (by rw [weierstrassFrobeniusTrace, GaussianFoundations.Motives.Series.count]; ring)
  replace d1' : HasDeg (π ^ m - 1) (Nat.card F ^ m - weierstrassFrobeniusTrace (W.map φ) + 1) := d1'.congr (by rw [e]) (by rw [weierstrassFrobeniusTrace, GaussianFoundations.Motives.Series.count, c]; push_cast; ring)
  obtain ⟨α, β, s, p, t⟩ := exists_two (weierstrassFrobeniusTrace W) (Nat.card F)
  have hα : α * α = weierstrassFrobeniusTrace W * α - Nat.card F := by rw [← s, ← p]; ring
  have hβ : β * β = weierstrassFrobeniusTrace W * β - Nat.card F := by rw [← s, ← p]; ring
  have b : (weierstrassFrobeniusTrace W : ℝ) ^ 2 ≤ 4 * (Nat.card F : ℝ) := by exact_mod_cast d.sq_le d1
  rw [t]
  constructor
  · intro z hz
    rcases Multiset.mem_cons.1 hz with rfl | hz
    · exact norm_sq b (by simpa using hα)
    · rw [Multiset.mem_singleton.1 hz]; exact norm_sq b (by simpa using hβ)
  · obtain ⟨u, w, h⟩ := exists_pow (weierstrassFrobeniusTrace W) (Nat.card F) m
    have a1 : α ^ m = u * α - w := by simpa using h ℂ α (by simpa using hα)
    have b1 : β ^ m = u * β - w := by simpa using h ℂ β (by simpa using hβ)
    have g := unique d1' ((d.affine d1 u (w + 1)).congr (by rw [h _ π (quadratic d d1), add_smul, one_smul, sub_sub]) rfl)
    have g' := congrArg (Int.cast : ℤ → ℂ) g
    push_cast at g'
    rw [← s, ← p, mul_pow, a1, b1] at g'
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, a1, b1]
    linear_combination -g'

end GeneralLinearForms.Examples₂
