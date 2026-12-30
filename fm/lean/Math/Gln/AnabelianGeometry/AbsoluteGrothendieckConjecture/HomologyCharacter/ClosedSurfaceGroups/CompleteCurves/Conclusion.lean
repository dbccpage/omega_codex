import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CompleteCurveRecognition.TheoremsFromClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.GaloisElements

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F H0 g hyp ρ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceTowers (gV)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CompleteCurveConclusion
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CompleteCurveConclusion
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CompleteCurveConclusion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb NoStableNoncuspidalProcyclic HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_end (hS : CurveUniqueness p) (hF : FixedElementsStatement p) (hL : LevelStatement p) (hR : RiemannHurwitzFormula p) (hE : FullTowerIsCurveTower p) :
    CurveOfOpenAndPoints p := by
  intro X A hO hP
  obtain ⟨T, hT, hTw⟩ := closedSurfaceTowers_E83 p X A hO (hS X A hP)
  have hD : T.D = ⊤ := eq_top_iff.2 fun d _ => show _ ∈ T.E from hT ▸ Subgroup.mem_top _
  obtain ⟨N, hN, -, hN2⟩ := hF X A T hTw (show IsOpen (T.D : Set X.F) by rw [hD]; exact isOpen_univ)
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hN N.one_mem
  have hVo : IsOpen (V.toSubgroup : Set X.F) := V.isOpen
  have := (closedSurfaceTowers_Gal p X A T.toPre0 ⊤ isOpen_univ).1
  have := (closedSurfaceTowers_Gal p X A T.toPre0 V.toSubgroup hVo).1
  obtain ⟨m, w, Ω, _, _, _, _, θ, Y, hs, hθ, hY, hZ⟩ := hP V.toSubgroup hVo inferInstance
  choose g hg using fun j => ((closedSurfaceTowers_Om p X A T V.toSubgroup hVo).1 (w j) (hs.1 j)).1.exists
  have h1 := (hL X A T V.toSubgroup m w Ω θ Y g hVo (hD ▸ le_top) (hN2 _ hVo inferInstance hV) hs hθ hY hg
    fun io => hZ T g io hg).1
  have h2 := hR X A T V.toSubgroup hVo
  rw [h1, hD, top_inf_eq, Subgroup.relIndex_top_right, gV] at h2
  have h3 : V.toSubgroup.index ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen V.toSubgroup hVo
    exact Subgroup.index_ne_zero_of_finite
  have h4 := X.hyp.2.1.1
  refine hE X A T hT ?_
  push_cast [Nat.cast_sub (show 1 ≤ X.g by omega)] at h2
  have h5 : (X.g : ℤ) - 1 = (FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) : ℤ) - 1 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.2 h3 : (V.toSubgroup.index : ℤ) ≠ 0) (by linarith)
  omega

section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F} {g : ℕ}
    {a b : Fin g → (⊤ : Subgroup F)}

end

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CompleteCurveConclusion
