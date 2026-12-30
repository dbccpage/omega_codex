import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.CharacterInjectivity
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Differentials.UniformizerAlmostEverywhere

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem algebraMap_finiteField_mem_valuationSubring₃ {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {p : ℕ}
    (hp : p.Prime) [CharP ka p] (v : ValuationSubring K) (c : ka) : algebraMap ka K c ∈ v := by
  let _ : Fintype ka := Fintype.ofFinite ka
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hpn, hcard⟩ := FiniteField.card ka p
  have hc : (algebraMap ka K c) ^ (p ^ (n : ℕ)) = algebraMap ka K c := by
    rw [← map_pow, ← hcard, FiniteField.pow_card]
  exact mem_valuationSubring_of_pow_prime_pow_eq_self hp v n.pos hc

theorem finite_places_not_mem₄ {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (c : K) : {x : B.HPlace ka K | c ∉ x.1}.Finite := by
  have hB := base_holds ka K hK
  exact PadicSections.V.finite_places_not_regular hB.1 hB.2.2.2.2.1 c

theorem not_isUnit_iff_valuation_lt_one₂ {Ω : Type} [Field Ω] (V : ValuationSubring Ω) (x : V) :
    ¬ IsUnit x ↔ V.valuation (x : Ω) < 1 := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, V.valuation_lt_one_iff]

theorem exists_valuationSubring_closure_extending {K : Type} [Field K] (L : IntermediateField K (HE.Cl K))
    (w : ValuationSubring L) :
    ∃ W : ValuationSubring (HE.Cl K), (∀ z : L, z ∈ w ↔ (z : HE.Cl K) ∈ W) ∧
      ∀ z : L, z ∈ w → (w.valuation z < 1 ↔ W.valuation (z : HE.Cl K) < 1) := by
  set f : w →+* HE.Cl K := L.val.toRingHom.comp w.subtype
  obtain ⟨W, hW, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have hsmall : ∀ z : L, ∀ hz : z ∈ w, (w.valuation z < 1 ↔ W.valuation (z : HE.Cl K) < 1) := by
    intro z hz
    have e1 := not_isUnit_iff_valuation_lt_one₂ w ⟨z, hz⟩
    have e2 := not_isUnit_iff_valuation_lt_one₂ W (f.codRestrict W.toSubring hW ⟨z, hz⟩)
    rw [← e1]
    have e3 : ((f.codRestrict W.toSubring hW ⟨z, hz⟩ : W) : HE.Cl K) = (z : HE.Cl K) := rfl
    rw [e3] at e2
    rw [← e2, not_iff_not]
    constructor
    · intro h; exact h.map _
    · intro h; exact hloc.map_nonunit _ h
  refine ⟨W, fun z => ⟨fun hz => hW ⟨z, hz⟩, fun hzW => ?_⟩, hsmall⟩
  by_contra hz
  have hzi : z⁻¹ ∈ w := (w.mem_or_inv_mem z).resolve_left hz
  have hz0 : z ≠ 0 := by rintro rfl; exact hz w.zero_mem
  have hlt : w.valuation z⁻¹ < 1 := by
    rw [map_inv₀]
    have : 1 < w.valuation z := by
      rw [← not_le, w.valuation_le_one_iff]; exact hz
    exact inv_lt_one_of_one_lt₀ this
  have h2 := (hsmall z⁻¹ hzi).mp hlt
  have h3 := (W.valuation_le_one_iff _).mpr hzW
  have : ((z⁻¹ : L) : HE.Cl K) = (z : HE.Cl K)⁻¹ := by simp
  rw [this, map_inv₀] at h2
  have h4 : W.valuation (z : HE.Cl K) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact_mod_cast hz0
  exact absurd h3 (not_le.mpr (by
    have h5 := (inv_lt_one_iff₀).mp h2
    rcases h5 with h5 | h5
    · exact absurd h5 (not_le.mpr (zero_lt_iff.mpr h4))
    · exact h5))

end FunctionFieldLFunctionRoots
end G
end PadicSections
