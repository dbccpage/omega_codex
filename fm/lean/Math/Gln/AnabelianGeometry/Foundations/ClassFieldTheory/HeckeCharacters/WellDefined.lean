import Mathlib
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.DivisorsAndWeilDifferentials

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def isDivisorOfMulIdele (x : Ide ka K) (a : K) (D : B.HDiv ka K) : Prop :=
  ∀ (V : B.HPlace ka K) (t : K), B.IsUnif V t →
    V.1.valuation (a * ((x : B.HPlace ka K → Kˣ) V : K)) = V.1.valuation t ^ D V

def isMulIdeleOneMod (M : Finset (B.HPlace ka K)) (x : Ide ka K) (a : K) : Prop :=
  ∀ v ∈ M, v.1.valuation (a * ((x : B.HPlace ka K → Kˣ) v : K) - 1) < 1

theorem valuation_uniformizer_zpow_injective (V : B.HPlace ka K) (t : K) (ht : B.IsUnif V t) (m n : ℤ)
    (h : V.1.valuation t ^ m = V.1.valuation t ^ n) : m = n := by
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  exact (zpow_right_strictAnti₀ h0 ht.1).injective h

theorem isDivisorOfMulIdele_unique (hB : FunctionFieldBasicProperties ka K) (x : Ide ka K) (a : K) (D D' : B.HDiv ka K)
    (h : isDivisorOfMulIdele x a D) (h' : isDivisorOfMulIdele x a D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hB.1 V
  exact valuation_uniformizer_zpow_injective V t ht _ _ ((h V t ht).symm.trans (h' V t ht))

theorem exists_isDivisorOfMulIdele (hB : FunctionFieldBasicProperties ka K) (x : Ide ka K) (a : K) (ha : a ≠ 0) :
    ∃ D, isDivisorOfMulIdele x a D := by
  obtain ⟨Da, hDa⟩ := hB.2.2.2.2.1 a ha
  obtain ⟨Dx, hDx⟩ := hB.2.2.2.2.2.2.2.2 x
  refine ⟨Da + Dx, fun V t ht => ?_⟩
  rw [map_mul, hDa V t ht, hDx V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem valuation_eq_one_of_sub_one_lt_one₂ {v : B.HPlace ka K} {y : K} (h : v.1.valuation (y - 1) < 1) :
    v.1.valuation y = 1 := by
  have := Valuation.map_one_add_of_lt v.1.valuation h
  rwa [add_sub_cancel] at this

theorem key_hecke_character_well_defined {G : Type} [CommGroup G] (M : Finset (B.HPlace ka K))
    (h : B.HDiv ka K → G) (hh : ∀ D D', h (D + D') = h D * h D')
    (hk : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ M, v.1.valuation (a - 1) < 1) → h D = 1)
    (x : Ide ka K) (a b : K) (D D' : B.HDiv ka K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hga : isMulIdeleOneMod M x a) (hgb : isMulIdeleOneMod M x b) (hr : isDivisorOfMulIdele x a D)
    (hr' : isDivisorOfMulIdele x b D') : h D = h D' := by
  have hc0 : a / b ≠ 0 := div_ne_zero ha hb
  have hxv : ∀ V : B.HPlace ka K, ((x : B.HPlace ka K → Kˣ) V : K) ≠ 0 := fun V => Units.ne_zero _
  have hdiv : B.IsDivOf ka K (a / b) (D - D') := by
    intro V t ht
    have e : a / b = (a * ((x : B.HPlace ka K → Kˣ) V : K)) / (b * ((x : B.HPlace ka K → Kˣ) V : K)) := by
      field_simp [hxv V]
    rw [e, map_div₀, hr V t ht, hr' V t ht, Finsupp.sub_apply,
      zpow_sub₀ (B.Voc_unif_ne_zero V ht)]
  have hgood : ∀ v ∈ M, v.1.valuation (a / b - 1) < 1 := by
    intro v hv
    have hbv := valuation_eq_one_of_sub_one_lt_one₂ (hgb v hv)
    have e : a / b - 1 = ((a * ((x : B.HPlace ka K → Kˣ) v : K) - 1) -
        (b * ((x : B.HPlace ka K → Kˣ) v : K) - 1)) / (b * ((x : B.HPlace ka K → Kˣ) v : K)) := by
      field_simp [hxv v]
      ring
    rw [e, map_div₀, hbv, div_one]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hga v hv) (hgb v hv))
  have h1 := hk _ _ hc0 hdiv hgood
  have e2 : D = (D - D') + D' := by abel
  rw [e2, hh, h1, one_mul]
end FunctionFieldLFunctionRoots
end G
end PadicSections
