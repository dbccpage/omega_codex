import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SupportLemma.SupportStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

variable (p : ℕ) [Fact p.Prime]

theorem isFreeProPBasis_top_pair {F : Type} [Group F] [TopologicalSpace F] (x y : F)
    (hF : isFreeProPOnPair p F x y) :
    IsFreeProPBasis p (⊤ : Subgroup F) 2 ![⟨x, Subgroup.mem_top x⟩, ⟨y, Subgroup.mem_top y⟩] := by
  intro P _ _ hP a
  obtain ⟨f, ⟨hfl, hfx, hfy⟩, hfu⟩ := hF.2 P hP (a 0) (a 1)
  let e : F →* (⊤ : Subgroup F) := (Subgroup.topEquiv (G := F)).symm.toMonoidHom
  have he : Continuous e := continuous_id.subtype_mk _
  refine ⟨f.comp (⊤ : Subgroup F).subtype, ⟨hfl.comp_continuous continuous_subtype_val, ?_⟩, ?_⟩
  · intro i; fin_cases i
    · exact hfx
    · exact hfy
  · rintro g ⟨hgl, hg⟩
    have hge : g.comp e = f := by
      refine hfu _ ⟨hgl.comp_continuous he, ?_, ?_⟩
      · exact hg 0
      · exact hg 1
    ext u
    rw [← hge]
    rfl

theorem abelianizationCoordinates_of_freeBasisHoms (hA1 : freeBasisHoms p) : abelianizationCoordinates p := by
  intro H0 F _ _ _ _ _ _ x y ρ hHyp
  have hfree := isFreeProPBasis_top_pair p x y hHyp.2.1
  have hA := hA1 F (⊤ : Subgroup F) 2 _ (by simp) hfree
  obtain ⟨fa, ⟨hfa, hfa'⟩, -⟩ := hA.2.1 ![1, 0]
  obtain ⟨fb, ⟨hfb, hfb'⟩, -⟩ := hA.2.1 ![0, 1]
  have hmk : Continuous fun g : F => (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup F)) :=
    continuous_id.subtype_mk _
  refine ⟨fun g => fa ⟨g, Subgroup.mem_top g⟩, fun g => fb ⟨g, Subgroup.mem_top g⟩,
    ⟨hfa.1.comp hmk, fun g h => hfa.2 ⟨g, Subgroup.mem_top g⟩ ⟨h, Subgroup.mem_top h⟩⟩,
    ⟨hfb.1.comp hmk, fun g h => hfb.2 ⟨g, Subgroup.mem_top g⟩ ⟨h, Subgroup.mem_top h⟩⟩, ?_, ?_, ?_, ?_⟩
  · simpa using hfa' 0
  · simpa using hfa' 1
  · simpa using hfb' 0
  · simpa using hfb' 1

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
