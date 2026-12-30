import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.DegreeFamily
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.Marks
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G

open HE

theorem cyclicClassLocallyConstant_of_realization (hBr : C3Bridge) : CyclicClassLocallyConstant := by
  intro hR1 p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 m' b hm M _ hMo
  have := compactSpace_partnerLevelGroup absoluteGaloisCompact_holds p l D e1 m' b
  have hfin : Finite (LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M) := Subgroup.quotient_finite_of_isOpen M hMo
  have hfinS : Finite (Subgroup (LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M)) :=
    Finite.of_injective (β := Set (LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M))
      (fun H : Subgroup (LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M) => (H : Set (LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M))) SetLike.coe_injective
  choose P hP using hBr p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 m' b hm M hMo
  have hlev : CIsLevel (p := p) (l := l) D m (GLa l D m' b) (LevelConstants p l D m' b) :=
    Or.inl ⟨m', b, hm, rfl, rfl⟩
  choose N hN hNc using fun H => hR1 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 _ _ hlev
    (P H) (hP H).1 (hP H).2.1 (hP H).2.2.1
  refine ⟨⨅ H, N H, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact le_trans (iInf_le _ ⊥) (hN ⊥).1
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun H => (hN H).2.1
  · intro g hg x hx
    rw [Subgroup.mem_iInf] at hx ⊢
    exact fun H => (hN H).2.2 g hg x (hx H)
  · intro g g' x x' hg hgg' hx hx'
    refine zpowersConjugateOfMarks_holds (LevelConstantsFixingSubgroup p l D e1 m' b ⧸ M) _ _ ?_
    intro H
    rw [← (hP H).2.2.2 x, ← (hP H).2.2.2 x']
    exact hNc H g g' x x' hg (Subgroup.mem_iInf.mp hgg' H) hx hx'

end G
end PadicSections

end
