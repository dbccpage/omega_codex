import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ValueComparison.CompatibleRoots

noncomputable section

namespace PadicSections
namespace G
namespace RootActionExponent

variable {A : Type} [Field A]

theorem tr {x y : A} {N : ℕ} (hN : 0 < N) (hx : IsPrimitiveRoot x N) (hy : IsPrimitiveRoot y N)
    (i j : ℕ) : x ^ i = x ^ j ↔ y ^ i = y ^ j := by
  rw [(isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, hx.pow_eq_one⟩).pow_eq_pow_iff_modEq,
    (isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, hy.pow_eq_one⟩).pow_eq_pow_iff_modEq,
    ← hx.eq_orderOf, ← hy.eq_orderOf]

theorem rootRel {z w v h : A} {N : ℕ} (hN0 : 0 < N) (hz : IsPrimitiveRoot z N) (h0 : h ≠ 0) (hw : w ^ N = h)
    (hv : v ^ N = h) : ∃ j : ℕ, z ^ j * w = v := by
  have hN : N ≠ 0 := hN0.ne'
  have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow hN] at hw; exact h0 hw.symm
  haveI : NeZero N := ⟨hN⟩
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one (ξ := v / w) (by rw [div_pow, hw, hv, div_self h0])
  exact ⟨i, by rw [hi, div_mul_cancel₀ _ hw0]⟩

noncomputable def kx (z w v : A) : ℕ := by
  classical
  exact if H : ∃ i : ℕ, z ^ i * w = v then Classical.choose H else 0

theorem primitiveRoot_pow_mul_root_eq {z w v h : A} {N : ℕ} (hN0 : 0 < N) (hz : IsPrimitiveRoot z N) (h0 : h ≠ 0) (hw : w ^ N = h)
    (hv : v ^ N = h) : z ^ kx z w v * w = v := by
  classical
  have H := rootRel hN0 hz h0 hw hv
  unfold kx; rw [dif_pos H]; exact Classical.choose_spec H

theorem actAll {B : Type} [Field B] [Algebra A B] {σ : B ≃ₐ[A] B} {z w : B} {k : ℕ} (hz : σ z = z)
    (hw : σ w = z ^ k * w) (j : ℕ) : σ (z ^ j * w) = z ^ k * (z ^ j * w) := by
  rw [map_mul, map_pow, hz, hw]; ring

end RootActionExponent
end G
end PadicSections
