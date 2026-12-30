import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.ConstantExtensionUniformizer

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem constantExtensionDivisorMultiplicity_holds : ConstantExtensionDivisorMultiplicity := by
  intro p hp ka K _ _ _ _ _ hK a D ha hD T hT
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  have huniq : ∀ {x x' : B.HPlace ka K} {P : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)},
      constantExtensionPlaceOver x P.1 → constantExtensionPlaceOver x' P.1 → x = x' :=
    fun h h' => Subtype.ext (by ext b; exact (h b).symm.trans (h' b))
  let e : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) → ℤ := fun P =>
    if h : ∃ x ∈ D.support, P ∈ T x then D h.choose else 0
  have he : ∀ P, e P ≠ 0 → P ∈ D.support.biUnion T := by
    intro P hP
    by_cases h : ∃ x ∈ D.support, P ∈ T x
    · exact Finset.mem_biUnion.2 h
    · exact (hP (by simp only [e]; exact dif_neg h)).elim
  let E := Finsupp.onFinset (D.support.biUnion T) e he
  have hEx : ∀ x ∈ D.support, ∀ P ∈ T x, E P = D x := by
    intro x hx P hPx
    have h : ∃ x ∈ D.support, P ∈ T x := ⟨x, hx, hPx⟩
    show e P = D x
    simp only [e, dif_pos h]
    obtain ⟨hx', hP'⟩ := h.choose_spec
    rw [huniq ((hT _ hx' P).1 hP') ((hT x hx P).1 hPx)]
  refine ⟨E, ?_, ?_, hEx⟩
  · intro P s hs
    obtain ⟨x0, hx0⟩ := constantExtDivisor_over (ka := ka) P
    obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hK x0
    have ht' := isUnif_constantExtension hp hK x0 P hx0 ht
    have hst : P.1.valuation s = P.1.valuation (toConstantExtension p K t) :=
      le_antisymm (ht'.2 _ hs.1) (hs.2 _ ht'.1)
    have hEP : E P = D x0 := by
      by_cases hx : x0 ∈ D.support
      · exact hEx x0 hx P ((hT x0 hx P).2 hx0)
      · rw [Finsupp.notMem_support_iff.1 hx]
        show e P = 0
        simp only [e]
        rw [dif_neg]
        rintro ⟨x, hx1, hPx⟩
        exact hx (huniq ((hT x hx1 P).1 hPx) hx0 ▸ hx1)
    have h1 := hD x0 t ht
    rw [← map_zpow₀] at h1
    rw [← comap_toConstantExtension_eq_of_placeOver hx0] at h1
    have h2 := valuation_map_eq_of_valuation_comap_eq (toConstantExtension p K) P.1 h1
    rw [map_zpow₀, map_zpow₀] at h2
    rw [hst, hEP]
    exact h2
  · intro P hP
    rw [Finsupp.mem_support_iff] at hP
    exact Finset.mem_biUnion.1 (he P hP)

end FunctionFieldLFunctionRoots
end G
end PadicSections
