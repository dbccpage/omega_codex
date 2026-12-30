import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacters.Approximation

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def ideleCharOfDivisorChar {G : Type} [CommGroup G] (hB : FunctionFieldBasicProperties ka K) (pi : B.HPlace ka K → Kˣ)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (M : Finset (B.HPlace ka K)) (h : B.HDiv ka K → G)
    (x : Ide ka K) : G :=
  h (Classical.choose (exists_isDivisorOfMulIdele hB x (Classical.choose (exists_isMulIdeleOneMod hB pi hpi M x))
    (Classical.choose_spec (exists_isMulIdeleOneMod hB pi hpi M x)).1))

theorem ideleCharOfDivisorChar_apply_eq {G : Type} [CommGroup G] (hB : FunctionFieldBasicProperties ka K) (pi : B.HPlace ka K → Kˣ)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (M : Finset (B.HPlace ka K))
    (h : B.HDiv ka K → G) (hh : ∀ D D', h (D + D') = h D * h D')
    (hk : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ M, v.1.valuation (a - 1) < 1) → h D = 1)
    (x : Ide ka K) (b : K) (D : B.HDiv ka K) (hb : b ≠ 0) (hg : isMulIdeleOneMod M x b)
    (hr : isDivisorOfMulIdele x b D) : ideleCharOfDivisorChar hB pi hpi M h x = h D := by
  unfold ideleCharOfDivisorChar
  have s := Classical.choose_spec (exists_isMulIdeleOneMod hB pi hpi M x)
  exact key_hecke_character_well_defined M h hh hk x _ b _ D s.1 hb s.2 hg
    (Classical.choose_spec (exists_isDivisorOfMulIdele hB x _ s.1)) hr

theorem divisor_map_zero_eq_one_of_map_add {G : Type} [CommGroup G] (h : B.HDiv ka K → G)
    (hh : ∀ D D', h (D + D') = h D * h D') : h 0 = 1 := by
  have := hh 0 0
  rw [add_zero] at this
  exact (mul_eq_left.1 this.symm)

theorem isMulIdeleOneMod_mul (M : Finset (B.HPlace ka K)) (x y : Ide ka K) (a b : K)
    (ha : isMulIdeleOneMod M x a) (hb : isMulIdeleOneMod M y b) : isMulIdeleOneMod M (x * y) (a * b) := by
  intro v hv
  have e : a * b * (((x * y : Ide ka K) : B.HPlace ka K → Kˣ) v : K) - 1 =
      (a * ((x : B.HPlace ka K → Kˣ) v : K) - 1) * (b * ((y : B.HPlace ka K → Kˣ) v : K) - 1) +
      (a * ((x : B.HPlace ka K → Kˣ) v : K) - 1) + (b * ((y : B.HPlace ka K → Kˣ) v : K) - 1) := by
    simp only [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul]
    ring
  rw [e]
  have hu := ha v hv
  have hw := hb v hv
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
    (max_lt ?_ hu)) hw)
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hw.le) hu

theorem isDivisorOfMulIdele_mul (x y : Ide ka K) (a b : K) (D D' : B.HDiv ka K)
    (ha : isDivisorOfMulIdele x a D) (hb : isDivisorOfMulIdele y b D') : isDivisorOfMulIdele (x * y) (a * b) (D + D') := by
  intro V t ht
  have e : a * b * (((x * y : Ide ka K) : B.HPlace ka K → Kˣ) V : K) =
      (a * ((x : B.HPlace ka K → Kˣ) V : K)) * (b * ((y : B.HPlace ka K → Kˣ) V : K)) := by
    simp only [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul]
    ring
  rw [e, map_mul, ha V t ht, hb V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

def ideleHomOfDivisorChar {G : Type} [CommGroup G] (hB : FunctionFieldBasicProperties ka K) (pi : B.HPlace ka K → Kˣ)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (M : Finset (B.HPlace ka K))
    (h : B.HDiv ka K → G) (hh : ∀ D D', h (D + D') = h D * h D')
    (hk : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ M, v.1.valuation (a - 1) < 1) → h D = 1) : Ide ka K →* G where
  toFun := ideleCharOfDivisorChar hB pi hpi M h
  map_one' := by
    rw [ideleCharOfDivisorChar_apply_eq hB pi hpi M h hh hk 1 1 0 one_ne_zero (fun v _ => by simp)
      (fun V t ht => by simp)]
    exact divisor_map_zero_eq_one_of_map_add h hh
  map_mul' := fun x y => by
    obtain ⟨a, ha0, hga⟩ := exists_isMulIdeleOneMod hB pi hpi M x
    obtain ⟨b, hb0, hgb⟩ := exists_isMulIdeleOneMod hB pi hpi M y
    obtain ⟨D, hD⟩ := exists_isDivisorOfMulIdele hB x a ha0
    obtain ⟨D', hD'⟩ := exists_isDivisorOfMulIdele hB y b hb0
    rw [ideleCharOfDivisorChar_apply_eq hB pi hpi M h hh hk x a D ha0 hga hD,
      ideleCharOfDivisorChar_apply_eq hB pi hpi M h hh hk y b D' hb0 hgb hD',
      ideleCharOfDivisorChar_apply_eq hB pi hpi M h hh hk (x * y) (a * b) (D + D') (mul_ne_zero ha0 hb0)
        (isMulIdeleOneMod_mul M x y a b hga hgb) (isDivisorOfMulIdele_mul x y a b D D' hD hD'), hh]

theorem ideleHomOfDivisorChar_apply {G : Type} [CommGroup G] (hB : FunctionFieldBasicProperties ka K) (pi : B.HPlace ka K → Kˣ)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (M : Finset (B.HPlace ka K))
    (h : B.HDiv ka K → G) (hh : ∀ D D', h (D + D') = h D * h D')
    (hk : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ M, v.1.valuation (a - 1) < 1) → h D = 1)
    (x : Ide ka K) (b : K) (D : B.HDiv ka K) (hb : b ≠ 0) (hg : isMulIdeleOneMod M x b)
    (hr : isDivisorOfMulIdele x b D) : ideleHomOfDivisorChar hB pi hpi M h hh hk x = h D :=
  ideleCharOfDivisorChar_apply_eq hB pi hpi M h hh hk x b D hb hg hr
end FunctionFieldLFunctionRoots
end G
end PadicSections
