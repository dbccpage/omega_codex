import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceSurjective.FiniteSubfield
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses

noncomputable section

namespace PadicSections
namespace G
namespace LevelSubgroupData

open HE ConstantsValuationRigidity

variable {p : ℕ} [hp : Fact p.Prime]

theorem level_data {K : Type} [Field K] [CharP K p] (l : ℕ) (D : Datum K) [CharP D.Om p]
    (hl : l.Prime) (hpl : p ≠ l) (hO : OmAx l D) (hEv : EvAx p D) (m : ℕ)
    (H : Subgroup (GK K)) (k0 : Set D.Om) (hlev : CIsLevel (p := p) (l := l) D m H k0) :
    ∃ F : Subfield D.Om, (F : Set D.Om) = k0 ∧ k0.Finite ∧ k0 ⊆ algebraicConstants p D ∧
    ∃ F0 : IntermediateField K (Cl K), FiniteDimensional K F0 ∧ H = F0.fixingSubgroup ∧
    H ≤ (D.Km m).fixingSubgroup ∧
    ∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ u ∈ D.PL, below u ∉ S → ∀ ph ∈ H,
      act ph u = u → ∀ z ∈ k0, ph • z = z ∨ z ^ p = z := by
  have hc : (p : D.Om) = 0 := CharP.cast_eq_zero D.Om p
  rcases hlev with ⟨m', b, hm, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨S, hS, hSf⟩ := LevelFieldFixedOffFinite.rootsFix_holds p l K D hl hpl hO hEv m' b
    haveI := (hO.2.2.2.2.2.2.2.1 m').1
    haveI := LevelFiniteSubfield.roots_fd (K := K) l b hl.pos
    refine ⟨PartnerConstantSubfield.levelConstantsCharP l D hc m' b, rfl,
      LevelConstantsFiniteness.levelConstants_finite (p := p) (l := l) (D := D) ConjugationAuxiliaryProofs.algebraicConstantsFinite_holds hl.pos hO m' b,
      fun z hz => hz.2, D.Km m' ⊔ adjRoots (K := K) l b, inferInstance, rfl,
      ConjugatePartnersLevelZero.gLa_le l D hO.2.2.2.2.2.2.1 hm b, S, hS, ?_⟩
    intro u hu hbu ph hph hact z hz
    exact Or.inl (hSf u hu hbu ph hph hact z hz.1)
  · haveI := (hO.2.2.2.2.2.2.2.1 m).1
    refine ⟨LevelFiniteSubfield.primeSubfieldOfDatum D, rfl, LevelFiniteSubfield.finite_CkP D, ?_, D.Km m, inferInstance,
      rfl, le_rfl, ∅, Set.finite_empty, ?_⟩
    · intro z hz
      exact ⟨1, le_rfl, by rw [pow_one]; exact hz⟩
    · intro u _ _ ph _ _ z hz
      exact Or.inr hz

end LevelSubgroupData
end G
end PadicSections

end
