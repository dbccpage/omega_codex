import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders

namespace PadicSections
namespace V

open B

section
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']

theorem valuationSubring_eq_top_of_algebraMap_mem₂ [FiniteDimensional F F'] {W : ValuationSubring F'}
    (h : ∀ a : F, algebraMap F F' a ∈ W) : W = ⊤ := by
  refine top_unique (fun x _ => ?_)
  by_contra hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx W.zero_mem
  have hzW : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hx
  have z0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
  have vz : W.valuation x⁻¹ < 1 := by
    by_contra h1
    push Not at h1
    have h2 : W.valuation x⁻¹ = 1 := le_antisymm ((W.valuation_le_one_iff _).2 hzW) h1
    apply hx
    rw [← W.valuation_le_one_iff, show x = x⁻¹⁻¹ by rw [inv_inv], map_inv₀, h2, inv_one]
  have hint : IsIntegral F x⁻¹ := IsIntegral.of_finite F x⁻¹
  have c0 : (minpoly F x⁻¹).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint z0
  have hsum := Polynomial.aeval_eq_sum_range (p := minpoly F x⁻¹) x⁻¹
  rw [minpoly.aeval, Finset.sum_range_succ'] at hsum
  have hle : ∀ a : F, W.valuation (algebraMap F F' a) ≤ 1 := fun a =>
    (W.valuation_le_one_iff _).2 (h a)
  have hv1 : W.valuation ((minpoly F x⁻¹).coeff 0 • x⁻¹ ^ 0) = 1 := by
    rw [pow_zero, Algebra.smul_def, mul_one]
    refine le_antisymm (hle _) ?_
    have e : W.valuation (algebraMap F F' ((minpoly F x⁻¹).coeff 0)) *
        W.valuation (algebraMap F F' ((minpoly F x⁻¹).coeff 0)⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ c0, map_one, map_one]
    by_contra h3
    push Not at h3
    have := mul_lt_one_of_lt_of_le h3 (hle ((minpoly F x⁻¹).coeff 0)⁻¹)
    rw [e] at this
    exact lt_irrefl _ this
  have hv2 : W.valuation (∑ i ∈ Finset.range (minpoly F x⁻¹).natDegree,
      (minpoly F x⁻¹).coeff (i + 1) • x⁻¹ ^ (i + 1)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero (fun i _ => ?_)
    rw [Algebra.smul_def, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' (hle _)) ?_
    exact pow_lt_one₀ zero_le vz (Nat.succ_ne_zero i)
  have e2 : (minpoly F x⁻¹).coeff 0 • x⁻¹ ^ 0 = -(∑ i ∈ Finset.range (minpoly F x⁻¹).natDegree,
      (minpoly F x⁻¹).coeff (i + 1) • x⁻¹ ^ (i + 1)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hsum.symm
  rw [e2, Valuation.map_neg] at hv1
  rw [hv1] at hv2
  exact lt_irrefl _ hv2

end

section
variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

def PlaceRestriction₄ [FiniteDimensional F F'] (W : HPlace k F') : HPlace k F :=
  ⟨W.1.comap (algebraMap F F'), fun c => by
      show algebraMap F F' (algebraMap k F c) ∈ W.1
      rw [← IsScalarTower.algebraMap_apply]
      exact W.2.1 c,
    fun h => W.2.2 (valuationSubring_eq_top_of_algebraMap_mem₂ (fun a => by
      have : a ∈ W.1.comap (algebraMap F F') := by rw [h]; exact ValuationSubring.mem_top a
      exact this))⟩

theorem mem_placeRestriction_iff [FiniteDimensional F F'] (W : HPlace k F') (a : F) :
    a ∈ (PlaceRestriction₄ W).1 ↔ algebraMap F F' a ∈ W.1 := Iff.rfl

theorem exists_placeRestriction_eq [FiniteDimensional F F'] (V : HPlace k F) : ∃ W : HPlace k F', PlaceRestriction₄ W = V := by
  let f := algebraMap F F'
  obtain ⟨U, hU⟩ := (LocalSubring.map f V.1.toLocalSubring).exists_le_valuationSubring
  obtain ⟨h, hloc⟩ := hU
  have hc : U.comap f = V.1 := by
    ext x
    constructor
    · intro hx
      have hxU : f x ∈ U := hx
      by_contra hxV
      have hx0 : x ≠ 0 := by rintro rfl; exact hxV V.1.zero_mem
      have hinv : x⁻¹ ∈ V.1 := (V.1.mem_or_inv_mem x).resolve_left hxV
      have hmem : f x⁻¹ ∈ (LocalSubring.map f V.1.toLocalSubring).toSubring :=
        ⟨x⁻¹, hinv, rfl⟩
      have hunit : IsUnit (Subring.inclusion h ⟨f x⁻¹, hmem⟩) := by
        refine isUnit_iff_exists_inv.mpr ⟨⟨f x, hxU⟩, Subtype.ext ?_⟩
        show f x⁻¹ * f x = 1
        rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
      obtain ⟨⟨y, hy⟩, hy1⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit _ hunit)
      obtain ⟨v, hv, rfl⟩ := hy
      have hyv : f x⁻¹ * f v = 1 := congrArg Subtype.val hy1
      have : v = x := by
        rw [← map_mul] at hyv
        have h2 : x⁻¹ * v = 1 := f.injective (by rw [hyv, map_one])
        rw [inv_mul_eq_one₀ hx0] at h2
        exact h2.symm
      exact hxV (this ▸ hv)
    · intro hx
      exact h ⟨x, hx, rfl⟩
  refine ⟨⟨U, fun c => ?_, fun hT => ?_⟩, Subtype.ext hc⟩
  · have : algebraMap k F c ∈ U.comap f := by rw [hc]; exact V.2.1 c
    have e : algebraMap k F' c = f (algebraMap k F c) := IsScalarTower.algebraMap_apply k F F' c
    rw [e]; exact this
  · apply V.2.2
    rw [← hc, hT]
    ext x
    simp

variable [FiniteDimensional F F']
  (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
  (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
  (hU' : ∀ V : HPlace k F', ∃ t, IsUnif V t)
  (hD' : ∀ f : F', f ≠ 0 → ∃ D : HDiv k F', IsDivOf k F' f D)
include hU hD hU' hD'

theorem exists_placeOrder_algebraMap_eq_mul (W : HPlace k F') : ∃ e : ℤ, 0 < e ∧
    ∀ a : F, a ≠ 0 → PlaceOrder₂ W (algebraMap F F' a) = e * PlaceOrder₂ (PlaceRestriction₄ W) a := by
  obtain ⟨t, ht⟩ := hU (PlaceRestriction₄ W)
  have inj : ∀ a : F, a ≠ 0 → algebraMap F F' a ≠ 0 := fun a ha => (map_ne_zero _).2 ha
  obtain ⟨hpos, hall⟩ := order_eq_mul_order_of_nonneg_iff (fun a => PlaceOrder₂ (PlaceRestriction₄ W) a)
    (fun a => PlaceOrder₂ W (algebraMap F F' a))
    (fun x y hx hy => placeOrder_mul₂ hU hD hx hy _)
    (fun x y hx hy => by simp only [map_mul]; exact placeOrder_mul₂ hU' hD' (inj x hx) (inj y hy) _)
    (fun x hx n => placeOrder_zpow hU hD hx n _)
    (fun x hx n => by simp only [map_zpow₀]; exact placeOrder_zpow hU' hD' (inj x hx) n _)
    (fun x hx => by
      rw [placeOrder_nonneg_iff_mem hU hD hx, placeOrder_nonneg_iff_mem hU' hD' (inj x hx)]
      exact mem_placeRestriction_iff W x)
    (ne_zero_of_isUnif₁₄ ht) (placeOrder_of_isUnif hU hD ht)
  exact ⟨_, hpos, hall⟩

end

section
variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

def PlaceComapEndomorphism (τ : F' →ₐ[F] F') (hτ : Function.Surjective τ) (W : HPlace k F') : HPlace k F' :=
  ⟨W.1.comap (τ : F' →+* F'), fun c => by
      show τ (algebraMap k F' c) ∈ W.1
      rw [IsScalarTower.algebraMap_apply k F F', AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
      exact W.2.1 c,
    fun h => W.2.2 (by
      refine top_unique (fun z _ => ?_)
      obtain ⟨w, rfl⟩ := hτ z
      have : w ∈ W.1.comap (τ : F' →+* F') := by rw [h]; exact ValuationSubring.mem_top w
      exact this)⟩

variable (hU' : ∀ V : HPlace k F', ∃ t, IsUnif V t)
  (hD' : ∀ f : F', f ≠ 0 → ∃ D : HDiv k F', IsDivOf k F' f D)
include hU' hD'

theorem exists_placeOrder_map_eq_mul (τ : F' →ₐ[F] F') (hτ : Function.Surjective τ) (W : HPlace k F') :
    ∃ d : ℤ, 0 < d ∧ ∀ x : F', x ≠ 0 → PlaceOrder₂ W (τ x) = d * PlaceOrder₂ (PlaceComapEndomorphism τ hτ W) x := by
  obtain ⟨t, ht⟩ := hU' (PlaceComapEndomorphism τ hτ W)
  have inj : ∀ x : F', x ≠ 0 → τ x ≠ 0 := fun x hx => (map_ne_zero _).2 hx
  obtain ⟨hpos, hall⟩ := order_eq_mul_order_of_nonneg_iff (fun x => PlaceOrder₂ (PlaceComapEndomorphism τ hτ W) x)
    (fun x => PlaceOrder₂ W (τ x))
    (fun x y hx hy => placeOrder_mul₂ hU' hD' hx hy _)
    (fun x y hx hy => by simp only [map_mul]; exact placeOrder_mul₂ hU' hD' (inj x hx) (inj y hy) _)
    (fun x hx n => placeOrder_zpow hU' hD' hx n _)
    (fun x hx n => by simp only [map_zpow₀]; exact placeOrder_zpow hU' hD' (inj x hx) n _)
    (fun x hx => by
      rw [placeOrder_nonneg_iff_mem hU' hD' hx, placeOrder_nonneg_iff_mem hU' hD' (inj x hx)]
      exact Iff.rfl)
    (ne_zero_of_isUnif₁₄ ht) (placeOrder_of_isUnif hU' hD' ht)
  exact ⟨_, hpos, hall⟩

end

end V
end PadicSections
