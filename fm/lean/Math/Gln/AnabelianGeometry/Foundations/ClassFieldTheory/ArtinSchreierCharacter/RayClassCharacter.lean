import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.Approximation

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem key_ray_class_character_eq {G : Type} [CommGroup G] (pi : B.HPlace ka K → Kˣ)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (m : B.HDiv ka K) (hm : 0 ≤ m)
    (h : B.HDiv ka K → G) (hh : ∀ D D', h (D + D') = h D * h D')
    (hk : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ m.support, Og v (a - 1) (m v)) → h D = 1)
    (x : Ide ka K) (a b : K) (D D' : B.HDiv ka K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hga : isOneModModulus m x a) (hgb : isOneModModulus m x b) (hr : isDivisorOfMulIdele x a D)
    (hr' : isDivisorOfMulIdele x b D') : h D = h D' := by
  have hc0 : a / b ≠ 0 := div_ne_zero ha hb
  have hxv : ∀ V : B.HPlace ka K, ((x : B.HPlace ka K → Kˣ) V : K) ≠ 0 := fun V => Units.ne_zero _
  have hdiv : B.IsDivOf ka K (a / b) (D - D') := by
    intro V t ht
    have e : a / b = (a * ((x : B.HPlace ka K → Kˣ) V : K)) / (b * ((x : B.HPlace ka K → Kˣ) V : K)) := by
      field_simp [hxv V]
    rw [e, map_div₀, hr V t ht, hr' V t ht, Finsupp.sub_apply,
      zpow_sub₀ (B.Voc_unif_ne_zero V ht)]
  have hgood : ∀ v ∈ m.support, Og v (a / b - 1) (m v) := by
    intro v hv
    rw [og_iff_valuation_le_unif_zpow v (hpi v)]
    have hu := (og_iff_valuation_le_unif_zpow v (hpi v) _ _).1 (hga v hv)
    have hw := (og_iff_valuation_le_unif_zpow v (hpi v) _ _).1 (hgb v hv)
    have hbv := valuation_eq_one_of_sub_one_lt_one₂ (lt_of_le_of_lt hw (valuation_uniformizer_zpow_lt_one (hpi v) (one_le_coeff_of_mem_support_of_nonneg hm hv)))
    have e : a / b - 1 = ((a * ((x : B.HPlace ka K → Kˣ) v : K) - 1) -
        (b * ((x : B.HPlace ka K → Kˣ) v : K) - 1)) / (b * ((x : B.HPlace ka K → Kˣ) v : K)) := by
      field_simp [hxv v]
      ring
    rw [e, map_div₀, hbv, div_one]
    exact le_trans (Valuation.map_sub _ _ _) (max_le hu hw)
  have h1 := hk _ _ hc0 hdiv hgood
  have e2 : D = (D - D') + D' := by abel
  rw [e2, hh, h1, one_mul]

theorem isOneModModulus_mul (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (m : B.HDiv ka K) (hm : 0 ≤ m) (x y : Ide ka K) (a b : K)
    (ha : isOneModModulus m x a) (hb : isOneModModulus m y b) : isOneModModulus m (x * y) (a * b) := by
  intro v hv
  rw [og_iff_valuation_le_unif_zpow v (hpi v)]
  have hu := (og_iff_valuation_le_unif_zpow v (hpi v) _ _).1 (ha v hv)
  have hw := (og_iff_valuation_le_unif_zpow v (hpi v) _ _).1 (hb v hv)
  have e : a * b * (((x * y : Ide ka K) : B.HPlace ka K → Kˣ) v : K) - 1 =
      (a * ((x : B.HPlace ka K → Kˣ) v : K) - 1) * (b * ((y : B.HPlace ka K → Kˣ) v : K) - 1) +
      (a * ((x : B.HPlace ka K → Kˣ) v : K) - 1) + (b * ((y : B.HPlace ka K → Kˣ) v : K) - 1) := by
    simp only [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul]
    ring
  rw [e]
  have hw1 := le_trans hw (valuation_uniformizer_zpow_le_one (hpi v) (le_trans zero_le_one (one_le_coeff_of_mem_support_of_nonneg hm hv)))
  refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le ?_ hu)) hw)
  rw [map_mul]
  exact le_trans (mul_le_of_le_one_right' hw1) hu

def rayClassIdeleCharFun {G : Type} [CommGroup G] (hB : FunctionFieldBasicProperties ka K) (pi : B.HPlace ka K → Kˣ)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (m : B.HDiv ka K) (hm : 0 ≤ m) (h : B.HDiv ka K → G) (x : Ide ka K) : G :=
  h (Classical.choose (exists_isDivisorOfMulIdele hB x (Classical.choose (exists_ne_zero_isOneModModulus hB pi hpi m hm x))
    (Classical.choose_spec (exists_ne_zero_isOneModModulus hB pi hpi m hm x)).1))

theorem rayClassIdeleCharFun_eq_of_isDivisorOfMulIdele {G : Type} [CommGroup G] (hB : FunctionFieldBasicProperties ka K) (pi : B.HPlace ka K → Kˣ)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (m : B.HDiv ka K) (hm : 0 ≤ m)
    (h : B.HDiv ka K → G) (hh : ∀ D D', h (D + D') = h D * h D')
    (hk : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ m.support, Og v (a - 1) (m v)) → h D = 1)
    (x : Ide ka K) (b : K) (D : B.HDiv ka K) (hb : b ≠ 0) (hg : isOneModModulus m x b)
    (hr : isDivisorOfMulIdele x b D) : rayClassIdeleCharFun hB pi hpi m hm h x = h D := by
  unfold rayClassIdeleCharFun
  have s := Classical.choose_spec (exists_ne_zero_isOneModModulus hB pi hpi m hm x)
  exact key_ray_class_character_eq pi hpi m hm h hh hk x _ b _ D s.1 hb s.2 hg
    (Classical.choose_spec (exists_isDivisorOfMulIdele hB x _ s.1)) hr

def rayClassIdeleChar {G : Type} [CommGroup G] (hB : FunctionFieldBasicProperties ka K) (pi : B.HPlace ka K → Kˣ)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (m : B.HDiv ka K) (hm : 0 ≤ m)
    (h : B.HDiv ka K → G) (hh : ∀ D D', h (D + D') = h D * h D')
    (hk : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ m.support, Og v (a - 1) (m v)) → h D = 1) : Ide ka K →* G where
  toFun := rayClassIdeleCharFun hB pi hpi m hm h
  map_one' := by
    rw [rayClassIdeleCharFun_eq_of_isDivisorOfMulIdele hB pi hpi m hm h hh hk 1 1 0 one_ne_zero
      (fun v _ => by simp [Og]) (fun V t ht => by simp)]
    exact divisor_map_zero_eq_one_of_map_add h hh
  map_mul' := fun x y => by
    obtain ⟨a, ha0, hga⟩ := exists_ne_zero_isOneModModulus hB pi hpi m hm x
    obtain ⟨b, hb0, hgb⟩ := exists_ne_zero_isOneModModulus hB pi hpi m hm y
    obtain ⟨D, hD⟩ := exists_isDivisorOfMulIdele hB x a ha0
    obtain ⟨D', hD'⟩ := exists_isDivisorOfMulIdele hB y b hb0
    rw [rayClassIdeleCharFun_eq_of_isDivisorOfMulIdele hB pi hpi m hm h hh hk x a D ha0 hga hD,
      rayClassIdeleCharFun_eq_of_isDivisorOfMulIdele hB pi hpi m hm h hh hk y b D' hb0 hgb hD',
      rayClassIdeleCharFun_eq_of_isDivisorOfMulIdele hB pi hpi m hm h hh hk (x * y) (a * b) (D + D') (mul_ne_zero ha0 hb0)
        (isOneModModulus_mul pi hpi m hm x y a b hga hgb) (isDivisorOfMulIdele_mul x y a b D D' hD hD'), hh]

theorem rayClassIdeleChar_eq_of_isDivisorOfMulIdele {G : Type} [CommGroup G] (hB : FunctionFieldBasicProperties ka K) (pi : B.HPlace ka K → Kˣ)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (m : B.HDiv ka K) (hm : 0 ≤ m)
    (h : B.HDiv ka K → G) (hh : ∀ D D', h (D + D') = h D * h D')
    (hk : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ m.support, Og v (a - 1) (m v)) → h D = 1)
    (x : Ide ka K) (b : K) (D : B.HDiv ka K) (hb : b ≠ 0) (hg : isOneModModulus m x b)
    (hr : isDivisorOfMulIdele x b D) : rayClassIdeleChar hB pi hpi m hm h hh hk x = h D :=
  rayClassIdeleCharFun_eq_of_isDivisorOfMulIdele hB pi hpi m hm h hh hk x b D hb hg hr

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
