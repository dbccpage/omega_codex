import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.FrobeniusExistence
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive

noncomputable section

namespace PadicSections
namespace G

private theorem algebraMap_finite_mem_valuationSubring {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (s : ValuationSubring K) (c : ka) : algebraMap ka K c ∈ s := by
  letI : Fintype ka := Fintype.ofFinite ka
  set x := algebraMap ka K c
  have hx : x ^ Fintype.card ka = x := by
    simp only [x, ← map_pow, FiniteField.pow_card]
  by_contra hxs
  rw [← s.valuation_le_one_iff, not_le] at hxs
  have h2 : 1 < Fintype.card ka := Fintype.one_lt_card
  have := lt_self_pow₀ hxs h2
  rw [← map_pow, hx] at this
  exact lt_irrefl _ this

theorem frobenius_element_exists : PadicSections.G.FrobeniusElementExistence₂.Stmt := by
  intro p _ ka Dd _ _ _ _ _ hK s hs
  let Q : PadicSections.B.HPlace ka Dd := ⟨s, algebraMap_finite_mem_valuationSubring s, hs⟩
  obtain ⟨P, hP⟩ := exists_place_comap_eq₅ (K := ka) (F := Dd) (F' := HE.Cl Dd) Q
  refine ⟨P.1, P.2.2, hP, ?_⟩
  haveI := finite_residueField_below hK P.1 P.2.2
  obtain ⟨g, h1, h2⟩ := exists_frobenius_algClosure_pow_card P.1 1
  exact ⟨g, h1, fun a ha => by simpa using h2 a ha⟩

end G
end PadicSections

end
