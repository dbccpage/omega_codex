import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.PlacesInExtensions
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.LargeDegree

namespace PadicSections
namespace V

open B

theorem neg_mul_le_mul_add_iff (e A B C : ℤ) (he : 0 < e) : -(e * A) ≤ e * (C + B) ↔ -(A + B) ≤ C := by
  have h1 : -(e * A) ≤ e * (C + B) ↔ 0 ≤ e * (C + B + A) := by
    constructor <;> intro h <;> linarith [show e * (C + B + A) = e * (C + B) + e * A by ring]
  rw [h1]
  constructor
  · intro h
    by_contra h2
    push Not at h2
    have : e * (C + B + A) < 0 := mul_neg_of_pos_of_neg he (by linarith)
    linarith
  · intro h
    exact mul_nonneg he.le (by linarith)

section
variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F']
  (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
  (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
  (hU' : ∀ V : HPlace k F', ∃ t, IsUnif V t)
  (hD' : ∀ f : F', f ≠ 0 → ∃ D : HDiv k F', IsDivOf k F' f D)
include hU hD hU' hD'

theorem HzD_key {y : F'} (y0 : y ≠ 0) (D E₀ : HDiv k F) (E' : HDiv k F')
    (hW : ∀ W : HPlace k F', ∃ e : ℤ, 0 < e ∧
      (∀ a : F, a ≠ 0 → PlaceOrder₂ W (algebraMap F F' a) = e * PlaceOrder₂ (PlaceRestriction₄ W) a) ∧
      PlaceOrder₂ W y = e * D (PlaceRestriction₄ W) ∧ E' W = e * E₀ (PlaceRestriction₄ W)) (j : ℕ) (a : F) :
    algebraMap F F' a * y ^ j ∈ LSp E' ↔ a ∈ LSp (E₀ + j • D) := by
  by_cases ha : a = 0
  · subst ha
    rw [map_zero, zero_mul]
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  have ia : algebraMap F F' a ≠ 0 := (map_ne_zero _).2 ha
  have yj : y ^ j ≠ 0 := pow_ne_zero _ y0
  have z0 : algebraMap F F' a * y ^ j ≠ 0 := mul_ne_zero ia yj
  rw [mem_riemannRochSpace_iff_inL₂, mem_riemannRochSpace_iff_inL₂, inL_iff_neg_le_placeOrder hU' hD' _ z0, inL_iff_neg_le_placeOrder hU hD _ ha]
  have hord : ∀ (W : HPlace k F') (e : ℤ),
      (∀ a : F, a ≠ 0 → PlaceOrder₂ W (algebraMap F F' a) = e * PlaceOrder₂ (PlaceRestriction₄ W) a) →
      PlaceOrder₂ W y = e * D (PlaceRestriction₄ W) →
      PlaceOrder₂ W (algebraMap F F' a * y ^ j) =
        e * (PlaceOrder₂ (PlaceRestriction₄ W) a + j * D (PlaceRestriction₄ W)) := by
    intro W e h1 h2
    rw [placeOrder_mul₂ hU' hD' ia yj, placeOrder_pow hU' hD' y0, h1 a ha, h2]
    ring
  constructor
  · intro h V
    obtain ⟨W, rfl⟩ := exists_placeRestriction_eq (k := k) (F' := F') V
    obtain ⟨e, he, h1, h2, h3⟩ := hW W
    have := h W
    rw [hord W e h1 h2, h3] at this
    simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    exact (neg_mul_le_mul_add_iff e _ _ _ he).1 this
  · intro h W
    obtain ⟨e, he, h1, h2, h3⟩ := hW W
    rw [hord W e h1 h2, h3]
    have := h (PlaceRestriction₄ W)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at this
    exact (neg_mul_le_mul_add_iff e _ _ _ he).2 this

end

section
variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']
  (hU' : ∀ V : HPlace k F', ∃ t, IsUnif V t)
  (hD' : ∀ f : F', f ≠ 0 → ∃ D : HDiv k F', IsDivOf k F' f D)
include hU' hD'

theorem map_mem_riemannRochSpace_poleDivisor (τ : F' →ₐ[F] F') (hτ : Function.Surjective τ) {h : F} {X' : HDiv k F'}
    (hX' : IsDivOf k F' (algebraMap F F' h) X') (h0 : h ≠ 0) (m : ℕ) {x : F'}
    (hx : x ∈ LSp (m • PoleDivisor₅ X')) : τ x ∈ LSp (m • PoleDivisor₅ X') := by
  by_cases x0 : x = 0
  · subst x0
    rw [map_zero]
    exact Submodule.zero_mem _
  have tx0 : τ x ≠ 0 := (map_ne_zero _).2 x0
  have ih0 : algebraMap F F' h ≠ 0 := (map_ne_zero _).2 h0
  rw [mem_riemannRochSpace_iff_inL₂, inL_iff_neg_le_placeOrder hU' hD' _ x0] at hx
  rw [mem_riemannRochSpace_iff_inL₂, inL_iff_neg_le_placeOrder hU' hD' _ tx0]
  intro W
  obtain ⟨d, hd, hall⟩ := exists_placeOrder_map_eq_mul hU' hD' τ hτ W
  have eW : X' W = d * X' (PlaceComapEndomorphism τ hτ W) := by
    rw [← placeOrder_eq_of_isDivOf hU' hX' W, ← placeOrder_eq_of_isDivOf hU' hX' (PlaceComapEndomorphism τ hτ W), ← hall _ ih0,
      AlgHom.commutes]
  have hmax : ∀ a : ℤ, max (-(d * a)) 0 = d * max (-a) 0 := fun a => by
    rw [mul_max_of_nonneg _ _ hd.le, mul_zero, mul_neg]
  have key := hx (PlaceComapEndomorphism τ hτ W)
  simp only [Finsupp.smul_apply, nsmul_eq_mul, poleDivisor_apply₂] at key ⊢
  rw [hall x x0, eW, hmax]
  have := mul_le_mul_of_nonneg_left key hd.le
  linarith [this, show d * -((m : ℤ) * max (-X' (PlaceComapEndomorphism τ hτ W)) 0) =
    -((m : ℤ) * (d * max (-X' (PlaceComapEndomorphism τ hτ W)) 0)) by ring]

end

end V
end PadicSections
