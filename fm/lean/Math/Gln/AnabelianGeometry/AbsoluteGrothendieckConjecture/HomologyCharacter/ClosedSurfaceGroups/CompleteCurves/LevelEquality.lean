import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.CurveComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.RegularForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Statement

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F g n)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerRegularForms
export _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms (aeval_homogeneous_eq_zero_iff proportional_sum)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerRegularForms
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerRegularForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem curveUniqueness_of_levelGenusAndPoints (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (hF : FixedElementsStatement p) (hL : LevelStatement p) : CurveUniqueness p := by
  intro X A hP T T' h1 h2 h1' h2' N hN
  obtain ⟨N1, a1, a2, a3⟩ := hF X A T h1 h2
  obtain ⟨N2, b1, b2, b3⟩ := hF X A T' h1' h2'
  have hW : IsOpen ((N ⊓ N1 ⊓ N2 : Subgroup X.F) : Set X.F) := (hN.inter a1).inter b1
  have : Finite (X.F ⧸ (N ⊓ N1 ⊓ N2)) := Subgroup.quotient_finite_of_isOpen _ hW
  have : (N ⊓ N1 ⊓ N2).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨V, hV, hn, hle⟩ : ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ V.Normal ∧ V ≤ N ⊓ N1 ⊓ N2 :=
    ⟨(N ⊓ N1 ⊓ N2).normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ hW)), inferInstance, Subgroup.normalCore_le _⟩
  have c1 : V ≤ N1 := fun v hv => (hle hv).1.2
  have c2 : V ≤ N2 := fun v hv => (hle hv).2
  refine ⟨V, hV, fun v hv => (hle hv).1.1, ?_⟩
  obtain ⟨m, w, Ω, _, _, _, _, θ, Y, hS, hθ, hY, hz⟩ := hP V hV hn
  have := (hG X A T.toPre0 V hV).1
  have := (hG X A T'.toPre0 V hV).1
  choose g hg using fun j => differential_weightOne_exists hG hO T hV (hS.1 j)
  choose g' hg' using fun j => differential_weightOne_exists hG hO T' hV (hS.1 j)
  obtain ⟨-, ⟨y, hy⟩, d1⟩ := hL X A T V m w Ω θ Y g hV (c1.trans a2) (a3 V hV hn c1) hS hθ hY hg
    fun io => hz T g io hg
  obtain ⟨-, -, d2⟩ := hL X A T' V m w Ω θ Y g' hV (c2.trans b2) (b3 V hV hn c2) hS hθ hY hg'
    fun io => hz T' g' io hg'
  obtain ⟨io, la, e1, e2⟩ := d1 y hy
  obtain ⟨io', la', e1', e2'⟩ := d2 y hy
  intro n u z z' hu d f hf
  refine aeval_homogeneous_eq_zero_iff z z' io io' e1 e1' (fun j => ?_) hf
  obtain ⟨c, hc⟩ := hS.2 _ (hu j).1
  rw [differential_eq_sum_of_spanning_family hG hO T hV hS.1 hg (hu j).1 (hu j).2.1 hc, differential_eq_sum_of_spanning_family hG hO T' hV hS.1 hg' (hu j).1 (hu j).2.2 hc]
  exact proportional_sum g g' io io' la la' y e2 e2' c

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerRegularForms
