import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Polynomial
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Fractions
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.InfinityValuation
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.IntegralElements

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem valuation_aeval_eq_one_of_sub_const [IsAlgClosed k] (V : B.HPlace k Y) (z : Y)
    (h1 : ∀ a : k, V.1.valuation (z - algebraMap k Y a) = 1) (g : k[X]) (hg : g ≠ 0) :
    V.1.valuation (aeval z g) = 1 := by
  have hroots := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := g))
  rw [← hroots, map_mul, aeval_C, map_mul,
    place_valuation_algebraMap_eq_one₉ V _ (leadingCoeff_ne_zero.mpr hg), one_mul,
    map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  apply Multiset.prod_eq_one
  intro x hx
  simp only [Multiset.mem_map, Function.comp] at hx
  obtain ⟨a, -, rfl⟩ := hx
  simp [h1]

theorem exists_affine_centre_artinSchreier_place [IsAlgClosed k] (p : ℕ) (hp : 2 ≤ p) (f : k[X]) (z y : Y)
    (hrel : y ^ p - y = aeval z f)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin k ({z, y} : Set Y))
    (V : B.HPlace k Y) (hzV : z ∈ V.1) :
    ∃ a b : k, b ^ p - b = f.eval a ∧ V.1.valuation (z - algebraMap k Y a) < 1 ∧
      V.1.valuation (y - algebraMap k Y b) < 1 := by
  have hfz : aeval z f ∈ V.1 := aeval_mem_place₄ V z hzV f
  have hyV : y ∈ V.1 := by
    by_contra hy
    have hy1 : 1 < V.1.valuation y := by rw [← not_le, V.1.valuation_le_one_iff]; exact hy
    have hlt : V.1.valuation y < V.1.valuation (y ^ p) := by
      rw [map_pow]
      calc V.1.valuation y = V.1.valuation y ^ 1 := (pow_one _).symm
        _ < V.1.valuation y ^ p := pow_lt_pow_right₀ hy1 (by omega)
    have h2 := Valuation.map_sub_eq_of_lt_left V.1.valuation hlt
    rw [hrel] at h2
    have h3 := place_valuation_le_one_of_mem V _ hfz
    rw [h2] at h3
    exact absurd (lt_of_lt_of_le (lt_trans hy1 hlt) h3) (lt_irrefl _)
  set F0 := IntermediateField.adjoin k ({z} : Set Y)
  obtain ⟨a, ha⟩ : ∃ a : k, V.1.valuation (z - algebraMap k Y a) < 1 := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    have h1 : ∀ a : k, V.1.valuation (z - algebraMap k Y a) = 1 := fun a =>
      le_antisymm (place_valuation_le_one_of_mem V _ (V.1.sub_mem hzV (V.2.1 a))) (hno a)
    have hF : ∀ t : F0, (t : Y) ∈ V.1 := by
      intro t
      obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (t : Y)).mp t.2
      rw [hrs]
      by_cases hs : s = 0
      · simp [hs]
      · rw [← V.1.valuation_le_one_iff, map_div₀, valuation_aeval_eq_one_of_sub_const V z h1 s hs, div_one]
        exact place_valuation_le_one_of_mem V _ (aeval_mem_place₄ V z hzV r)
    apply V.2.2
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    obtain ⟨α, β, -, rfl⟩ := exists_eq_bivariateAeval_div z y hgen x
    rw [div_eq_mul_inv]
    exact V.1.mul_mem _ _ (mem_valuationSubring_of_isIntegral_intermediateField F0 V.1 hF _ (isIntegral_bivariateAeval_of_artinSchreier p hp f z y hrel α))
      (mem_valuationSubring_of_isIntegral_intermediateField F0 V.1 hF _ (isIntegral_bivariateAeval_of_artinSchreier p hp f z y hrel β).inv)
  set c := f.eval a
  set h : k[X] := X ^ p - X - C c with hh
  have hmon : h.Monic := by
    rw [hh, sub_sub]; apply monic_X_pow_sub
    rw [degree_X_add_C]; exact_mod_cast (by omega : 1 < p)
  have hroots := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := h))
  rw [hmon.leadingCoeff, C_1, one_mul] at hroots
  obtain ⟨q, hq⟩ : X - C a ∣ f - C c := X_sub_C_dvd_sub_C_eval
  have hyh : aeval y h = (z - algebraMap k Y a) * aeval z q := by
    have e := congrArg (aeval z) hq
    simp only [map_sub, map_mul, aeval_X, aeval_C] at e
    rw [hh]; simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [hrel, e]
  have hlt : V.1.valuation (aeval y h) < 1 := by
    rw [hyh, map_mul]
    exact mul_lt_one_of_lt_of_le ha (place_valuation_le_one_of_mem V _ (aeval_mem_place₄ V z hzV q))
  rw [← hroots, map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map] at hlt
  obtain ⟨b, hb, hbv⟩ : ∃ b ∈ h.roots, V.1.valuation (y - algebraMap k Y b) < 1 := by
    by_contra hno
    simp only [not_exists, not_and, not_lt] at hno
    apply absurd hlt
    rw [not_lt, Multiset.prod_eq_one]
    intro x hx
    simp only [Multiset.mem_map, Function.comp] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    simp only [map_sub, aeval_X, aeval_C]
    exact le_antisymm (place_valuation_le_one_of_mem V _ (V.1.sub_mem hyV (V.2.1 b))) (hno b hb)
  refine ⟨a, b, ?_, ha, hbv⟩
  have hr := (mem_roots hmon.ne_zero).mp hb
  simp only [hh, IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hr
  rw [sub_eq_zero] at hr
  exact hr

end

end G
end PadicSections
