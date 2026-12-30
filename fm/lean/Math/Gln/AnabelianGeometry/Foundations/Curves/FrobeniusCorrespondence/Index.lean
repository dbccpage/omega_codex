import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.AnyLevel
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.PrimeField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.ConstantFieldFinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K]

theorem exists_index_forall_mem_of_finite {p : ℕ} (D : Datum K) (hE : EvAx p D) (s : Set D.Om) (hs : s.Finite) :
    ∃ i, ∀ z ∈ s, z ∈ D.R i := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, fun z hz => absurd hz (Set.notMem_empty z)⟩
  | @insert a s _ _ ih =>
    obtain ⟨i1, h1⟩ := ih
    obtain ⟨i2, h2⟩ := hE.2.1 a
    refine ⟨max i1 i2, fun z hz => ?_⟩
    rcases Set.mem_insert_iff.1 hz with rfl | hz
    · exact hE.1 (le_max_right i1 i2) h2
    · exact hE.1 (le_max_left i1 i2) (h1 z hz)

theorem generalLevelSubgroupIndex_of_constantsFinite (hCF : LevelZeroConjugationFacts.AlgebraicConstantsFinite) : GeneralLevelSubgroupIndex := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc H k0 hL
  have hch : (p : D.Om) = 0 := datum_natCast_char_eq_zero (ka := ka) D hR
  have : CharP D.Om p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hch
  have hE := hR.2.2.1
  rcases hL with ⟨m', b, hmm, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hfin := LevelConstantsFiniteness.levelConstants_finite p l D hCF hl.pos hR.2.1 m' b
    obtain ⟨i, hi⟩ := exists_index_forall_mem_of_finite D hE _ (hfin.insert t)
    exact ⟨i, hi t (Set.mem_insert t _), fun z hz => hi z (Set.mem_insert_of_mem t hz)⟩
  · obtain ⟨i, hi⟩ := hE.2.1 t
    refine ⟨i, hi, fun z hz => ?_⟩
    obtain ⟨n, rfl⟩ := exists_natCast_of_pow_char_eq p z hz
    exact natCast_mem (D.R i) n

end HE
end G
end PadicSections

end
