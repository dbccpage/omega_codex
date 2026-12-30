import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.ChowForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.Classes.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.AbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.AbelConverse.Conclusion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.AbelConverse.MultipleSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.AbelConverse.LevelData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.AbelRelation.Statement

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Ctx Mod Pt)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F g x ρ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Cap
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Cap (F g x ρ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Cap
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Ctx
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Ctx (P)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Mod
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Mod (B C D IsFull T d e h hV δ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Pt
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Pt (C E G K Level P Reps T IsClosedVisible c etaAt jk)
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Pt (m)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Step
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Step (hV hc hπ k ι π φ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Sym
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Sym (hq q u σ φ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Tr
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Tr (N a ha y)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 (Ctx Mod Pt)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Ctx
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Ctx (F g x ρ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Mod
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Mod (B D IsFull T b d e h)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Pt
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Pt (E G K Level P Reps T IsMarkedVisible c etaAt m)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Step
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Step (hV hc hπ k ι π φ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Sym
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Sym (hq q u σ φ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Tr
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Tr (N a ha y)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.Up.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Ctx Mod Pt)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Ctx
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Ctx (P)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Mod
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod (B C D IsFull T d e h hV δ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Pt
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Pt (C E G K Level P Reps T IsVisiblePoint₂ c etaAt jk)
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Pt (m)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Step
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Step (hV hc hπ k ι π φ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Sym
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Sym (hq q u σ φ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Tr
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Tr (N a ha y)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 (Ctx Mod Pt)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Ctx
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.Ctx (F g x ρ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Mod
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.Mod (B D IsFull T b d e h)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Pt
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.Pt (E G K Level P Reps T IsMarkedVisiblePoint c etaAt m)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Step
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.Step (hV hc hπ k ι π φ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Sym
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.Sym (hq q u σ φ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Tr
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0.Tr (N a ha y)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceClasses.Up.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q
export _root_.AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q (AbelRelation)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Ctx Mod Pt)
export _root_.AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 (LevelEtaRankOne)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.Arith
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith (ht res)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.Arith
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.Ctx
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.Ctx
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.GF
export _root_.AbsoluteGrothendieck.L0.GaussField₂ (C' CC FF frm gauss hy io io_norm memIffMemRangeEmbedding θ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.GF
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.Mod
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod (B D IsFull T d e h)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.Mod
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.Pt
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Pt (E G K Level P Reps T IsVisiblePoint₂ c etaAt m)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.Pt
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.Pt.T
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.Pt.T
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.Step
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Step (hV hc hπ k ι π φ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.Step
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.Sym
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Sym (hq q u σ φ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.Sym
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.Tr
export _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Tr (N a ha y)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0.Tr
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L1
export _root_.AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AnyGenusAbelChow (AbelRelationAnyGenus ChowFormAnyGenus)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L1
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.W71.RepresentativeIndependenceA
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.W71.RepresentativeIndependenceA
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.W71.Fn.fn_Set
export _root_.AbsoluteGrothendieck.W71.Fn.fn_Set (hL hr)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.W71.Fn.fn_Set
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.W72.Sex.actionClosedPredicate
export _root_.AbsoluteGrothendieck.W72.Sex.actionClosedPredicate (P)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.W72.Sex.actionClosedPredicate
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.ConstantClassPlane.AbelRelationPartD
export _root_.AbsoluteGrothendieck.ConstantClassPlane.PB (A F K iA io io_norm ρ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.ConstantClassPlane.AbelRelationPartD
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.ConstantClassPlane.AbelRelationPartE
export _root_.AbsoluteGrothendieck.ConstantClassPlane.PlaneClassData (T U d m x δ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.ConstantClassPlane.AbelRelationPartE
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.TransportRankOne
export _root_.AbsoluteGrothendieck.TransportRankOne (iA res)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.TransportRankOne
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Cofinality₂.AbelRelationPartF
export _root_.AbsoluteGrothendieck.TransportRankOne.Cof.cf_H (x y z)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Cofinality₂.AbelRelationPartF
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Sg.AbelRelationPartG
export _root_.AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace.holomorphicClosureProperties₂ (C X)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Sg.AbelRelationPartG
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Sg.AbelRelationPartH
export _root_.AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace.torsionValueProperties (C X)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.TransportRankOne.Sg.AbelRelationPartH
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms (DerivationAgreementNormBound GaussFieldCocycleHypotheses chowFormExistence_holds derivationAgreementNormBound_holds implicitDifferentialTrdegOne₂)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.RepresentativeIndependenceB
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.RepresentativeIndependenceB
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.InC
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.InC
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.InG
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.GaussFieldCocycleHypotheses (d kex res)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.InG
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.AbelConverseConclusion₃
export _root_.AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lr (lr_Pack lr_last abelConverse_conclusion_of_data)
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.Lr (lr_S lr_abs_card proportionalSum_ne_zero_iff_exists_smul crv_linear_image_of_trdeg_le_one lr_mv)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.AbelConverseConclusion₃
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.RepresentativeIndependence
export _root_.AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lv (hasAbelConverseData exists_restriction_isometricAutFixing three_le_prime_level)
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.Lv (gaussField_theta_algebraicIndependent exists_galois_extension_of_permuted_finset)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.RepresentativeIndependence
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Tp
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.Tp (spec_of_algHom_ratio)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Tp
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers.LA
export _root_.AbsoluteGrothendieck.CrossedProductTowers.LA (Reps)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers.LA
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers.Pre0
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0 (D E M a iF iK x)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers.Pre0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers.Pre0.M
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers.Pre0.M
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers.Pre0.a
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers.Pre0.a
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers.Pre0.x
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers.Pre0.x
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.TowerFormsPoints.RepresentativeIndependenceD
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.TowerFormsPoints.RepresentativeIndependenceD
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.LevelTower
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.LevelTower
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.LevelTower.AbelConverseLevelData
export _root_.AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.AbelRelationFiniteExtension (visiblePointsFinite ab_P abel_converse_data_of_isFull)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.LevelTower.AbelConverseLevelData


section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.LevelTower.AbelConverseLevelData
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.RepresentativeIndependence
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues AbsoluteGrothendieck.GaussFields.OneFormCoordinates Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} {M : Mod X}

theorem ab_asm (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hR1 : LevelEtaRankOne p) (hDU : DerivationAgreementNormBound p) (z : Pt M) (hF : M.IsFull)
    (hLv : z.Level) (hA : ab_P z) (XX : Finset z.G.CC) (hXX : z.Reps XX) : hasAbelConverseData z XX := by
  classical
  have hp3 := three_le_prime_level X
  obtain ⟨N, hh, μ, U0, hU0o, hh0, hμ0, hμ, hAb⟩ := hA
  obtain ⟨U, hUo, hUg, hUm, hUμ⟩ := exists_subgroup_preserving_mult_and_forms hC z μ U0 hU0o hμ
  obtain ⟨K, i1, i2, i3, i4, iK, hK⟩ := (hG.kex p U hUo).2
  have hdisc := (hG.kex p U hUo).1 K iK hK
  obtain ⟨ι, hιn, hικ, hιθ⟩ := GaussFieldAbelConverse.Ch.exists_isometry_gaussCompletion (CC := z.G.CC) (K := K) M.d (M.d + 1) rfl z.G.C' z.G.θ
    z.G.gauss (z.G.io.comp iK) (fun c => by simp [z.G.io_norm, hK.1])
    (fun c => (z.G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩)
  have hιθ' : ∀ l, ι (gaussCompletionVar K M.d l) = z.G.θ l := fun l => by simpa using hιθ l
  obtain ⟨A, res, hres, hAio, hAU, hAH, hfix, hOv⟩ := exists_restriction_isometricAutFixing hG hp3 z U hUo K iK hK ι hιn hικ hιθ'
  have hresU : ∀ σ : isometricAutFixing A.H, ((res σ : padicInertiaSubgroup p)) ∈ U := fun σ => hAU ▸ (res σ).2
  let T : Finset z.G.CC := XX.attach.biUnion fun x =>
    Finset.univ.image (fun jk : Fin (M.d + 1) × Fin (M.d + 1) => z.E x jk.1 jk.2)
  have hmemT : ∀ (x : XX) j k, z.E x j k ∈ T := fun x j k =>
    Finset.mem_biUnion.2 ⟨x, Finset.mem_attach _ _, Finset.mem_image.2 ⟨(j, k), Finset.mem_univ _, rfl⟩⟩
  have hTmem : ∀ t ∈ T, ∃ (x : XX) (j k : Fin (M.d + 1)), z.E x j k = t := by
    intro t ht
    obtain ⟨x, -, ht⟩ := Finset.mem_biUnion.1 ht
    obtain ⟨jk, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨x, jk.1, jk.2, rfl⟩
  have hperm : ∀ σ : isometricAutFixing A.H, ∃ π : Equiv.Perm XX, ∀ x, z.m (π x) = z.m x ∧
      ∀ j k, σ.1 (z.E x j k) = z.E (π x) j k := fun σ =>
    exists_perm_classes_at_level hC z U hUg hUm XX hXX σ.1 _ (hresU σ) (hOv σ)
  have hT : ∀ σ ∈ isometricAutFixing A.H, ∀ t ∈ T, σ t ∈ T := by
    intro σ hσ t ht
    obtain ⟨x, j, k, rfl⟩ := hTmem t ht
    obtain ⟨π, hπ⟩ := hperm ⟨σ, hσ⟩
    rw [show σ (z.E x j k) = z.E (π x) j k from (hπ x).2 j k]
    exact hmemT _ j k
  have hιfix : ∀ σ ∈ isometricAutFixing A.H, ∀ f, σ (ι f) = ι f := fun σ hσ f =>
    hσ.2 _ (show ι f ∈ (A.H : Set z.G.CC) by rw [hAH]; exact ⟨f, rfl⟩)
  have hfix' : ∀ c, (∀ σ ∈ isometricAutFixing A.H, σ c = c) → c ∈ Set.range ι := fun c hc => by
    have := hfix c fun σ => hc σ.1 σ.2
    rw [← hAH]
    exact this
  obtain ⟨HH, iF, iA, iFD, iGa, j, hjι, hjT, hjcl, hlift⟩ :=
    exists_galois_extension_of_permuted_finset (GaussCompletion K M.d) ι T (isometricAutFixing A.H) hT hιfix hfix'
  obtain ⟨L, x0, F, hL, hLE⟩ := exists_finite_extension_classes_at_level hC z XX hXX
  have hFFL : ∀ a ∈ z.G.FF, a ∈ L := fun a ha => by
    rw [hL.2.2.2.2]
    exact Subfield.subset_closure (Or.inl ha)
  have hιL : ∀ f, ι f ∈ L := by
    intro f
    apply hFFL
    have h1 : ι f ∈ A.H := by
      show ι f ∈ (A.H : Set z.G.CC)
      rw [hAH]; exact ⟨f, rfl⟩
    exact A.H_le h1
  have hjL : ∀ a, j a ∈ L := by
    intro a
    refine Subfield.closure_le.2 ?_ (hjcl a)
    rintro t (⟨f, rfl⟩ | ht)
    · exact hιL f
    · obtain ⟨x, j', k', rfl⟩ := hTmem t ht
      exact hLE x x.2 j' k'
  have hjn : ∀ f : GaussCompletion K M.d, ‖j (algebraMap _ HH f)‖ = ‖f‖ := fun f => by rw [hjι, hιn]
  have hjκ : ∀ c, j (extensionConstHom K M.d HH c) = z.G.io (iK c) := fun c => by
    simp only [extensionConstHom, RingHom.comp_apply, hjι, hικ]
  have hjθ : ∀ l, j (extensionVar K M.d HH l) = z.G.θ l := fun l => by
    simp only [extensionVar, hjι, hιθ']
  obtain ⟨D', hD'e, hEmb⟩ := representative_independence_aux hC hDU z K hdisc iK HH j hjn hjκ hjθ
    (fun f => by
      rw [hjι]
      exact A.H_le (show ι f ∈ (A.H : Set z.G.CC) by rw [hAH]; exact ⟨f, rfl⟩)) ⟨L, x0, F, hL, hjL⟩
  have hex : ∀ (x : XX) (a k : Fin (M.d + 1)), ∃ e : HH, j e = z.E x a k := fun x a k =>
    hjT _ (hmemT x a k)
  choose E hE using hex
  obtain ⟨x, hx0, -, hxr⟩ := sum_mult_mul_eq_sum_div_theta hC z XX hXX hh μ U hh0 hμ0 hUμ (hAb XX hXX) K iK hK
  have hjinj : Function.Injective j := j.injective
  have hθ0 : ∀ l, z.G.θ l ≠ 0 := fun l h =>
    (gaussField_theta_algebraicIndependent z.G).ne_zero l h
  obtain ⟨D, hD⟩ := ((hC.hy (M.d + 1) 0 z.G).2.2 L x0 F hL).1
  have hEmb' := hEmb.2.2.2 L x0 F hL D hD
  have hfeed : ∀ i : XX, (∀ a k, E i a k = 0) ∨ closedFormMatrixHypotheses D' (extensionVar K M.d HH) (E i) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := theta_mul_logDerivation_symm hC hG hR1 z hF hLv i (hXX.1 i i.2)
    by_cases h0 : ∀ a k, E i a k = 0
    · exact Or.inl h0
    right
    push Not at h0
    refine ⟨?_, ?_, ?_, h0⟩
    · intro a k l
      apply hjinj
      have e1 : j (D' l (E i a k)) * z.G.θ l = D l (z.E i a k) := by rw [← hE]; exact hEmb' l _ (hjL _)
      have e2 : j (D' k (E i a l)) * z.G.θ k = D k (z.E i a l) := by rw [← hE]; exact hEmb' k _ (hjL _)
      have e3 := h3 L x0 F hL D hD (fun j k => hLE i i.2 j k) a k l
      exact mul_right_cancel₀ (mul_ne_zero (hθ0 l) (hθ0 k))
        (by linear_combination (z.G.θ k) * e1 - (z.G.θ l) * e2 + e3)
    · intro k
      apply hjinj
      rw [map_sum, map_zero]
      simp only [map_mul, hjθ, hE]
      exact h1 k
    · intro a b k l
      apply hjinj
      simp only [map_mul, hE]
      exact h2 a b k l
  have hperm' : ∀ σ : HH ≃ₐ[GaussCompletion K M.d] HH, ∃ π : Equiv.Perm XX, ∀ i,
      ((z.m (π i) : ℕ) : K) = ((z.m i : ℕ) : K) ∧ ∀ a k, σ (E i a k) = E (π i) a k := by
    intro σ
    obtain ⟨τ, hτ, hτj⟩ := hlift σ
    obtain ⟨π, hπ⟩ := hperm ⟨τ, hτ⟩
    refine ⟨π, fun i => ⟨by rw [(hπ i).1], fun a k => hjinj ?_⟩⟩
    rw [hτj, hE, hE]
    exact (hπ i).2 a k
  have hsum : ∀ a k, ∑ i : XX, extensionConstHom K M.d HH ((z.m i : ℕ) : K) * E i a k = algebraMap _ HH
      (∑ c, gaussCompletionConst K M.d (x c a * x c k) / ∑ l, gaussCompletionConst K M.d (x c l) * gaussCompletionVar K M.d l) := by
    intro a k
    apply hjinj
    rw [map_sum, hjι]
    simp only [map_mul, hE, map_natCast, map_sum, map_div₀, hικ, hιθ', RingHom.comp_apply]
    rw [Finset.sum_coe_sort XX (fun x => (z.m x : z.G.CC) * z.E x a k)]
    rw [hxr a k]
    simp only [map_mul]
  obtain ⟨yv, ρ, hdat⟩ := rankOneDataOfClosedForms_thm K M.d HH D' XX (fun i => ((z.m i : ℕ) : K)) E (Fin N) x hD'e
    hfeed hperm' hx0 hsum
  exact ⟨K, i1, i2, i3, i4, iK, hdisc, hK.1, HH, iF, iA, iFD, iGa, D', j, E, yv, ρ, N, x, hEmb,
    fun i a k => hE i a k, hdat⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.LevelTower.AbelConverseLevelData
end

section

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.LevelTower.AbelConverseLevelData
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.AbelConverseConclusion₃ AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Tp
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.RepresentativeIndependence Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem visiblePointsFinite_of_level (hC : InC p) {X : Ctx p} (M : L0.Mod X) (z : Pt M) (hL : z.Level)
    (XX : Finset z.G.CC) (hXX : z.Reps XX) (hP : lr_Pack z XX) : visiblePointsFinite M z := by
  obtain ⟨δ, U, MU, A, B, w, hAB, hBA, hU0, hinj, hMU, hθY, hw, h1, h2, hco, htr, hform⟩ := hP
  have hcrv := crv_linear_image_of_trdeg_le_one z.G.θ (gaussField_theta_algebraicIndependent z.G) A B hAB hBA U hU0 hinj hθY hco htr
  have hne : ∀ a, lr_mv z.G.io B (U a) ≠ 0 := fun a => (hcrv.2.1 a).1
  have hw' : ∀ x ∈ XX, z.E x ≠ 0 → w x ≠ 0 := fun x hx h => ((hw x hx).resolve_left h).1
  have hvis : ∀ y, z.IsVisiblePoint₂ y ↔ y ≠ 0 ∧ ∃ (a : Fin δ) (la : z.G.CC), y = la • lr_mv z.G.io B (U a) := fun y => by
    rw [visible_iff_multipleSum_ne_zero hC z hL XX hXX w hw]
    exact and_congr_right fun hy => proportionalSum_ne_zero_iff_exists_smul XX _ z.E w _ MU hMU hne h1 h2 y hy
  have hfrm : ∀ XX', z.Reps XX' → ∀ y j k, z.G.frm (z.c j) (fun i => z.etaAt XX' y i k) =
      lr_S XX (fun x => (z.m x : z.G.CC)) z.E w y j k := fun XX' hXX' y j k =>
    lr_frm_S hC z hL XX hXX w hw XX' hXX' y j k
  refine ⟨δ, fun a => lr_mv z.G.io B (U a), ?_, hcrv, hvis,
    lr_last z XX w U MU A B hAB hBA hU0 hvis hfrm h1 hform⟩
  · have h3 := lr_abs_card XX _ z.E w hw' _ MU hMU hne h1 hcrv.2.2.1
    have h4 := (hC.cl1 X M z).2.2.2.2.1 XX hXX
    have h5 : XX.card ≤ ∑ x ∈ XX, z.m x := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun x hx => hXX.1 x hx
    omega

theorem ab_lev (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hR : LevelEtaRankOne p) {X : Ctx p} (M : L0.Mod X) (z : Pt M) (hF : M.IsFull)
    (hL : z.Level) (hA : ab_P z) : visiblePointsFinite M z := by
  obtain ⟨XX, hXX⟩ := (hC.cl1 X M z).2.2.2.1
  exact visiblePointsFinite_of_level hC M z hL XX hXX (abelConverse_conclusion_of_data z XX hXX (ab_asm hC hG hR (derivationAgreementNormBound_holds p) z hF hL hA XX hXX))

theorem abelRelationAnyGenus_of_abelRelation₅ (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hR : LevelEtaRankOne p) (h0 : AbelRelation p) : L1.AbelRelationAnyGenus p := by
  intro X hNS M z hF h3
  have hA := abel_converse_data_of_isFull h0 X hNS M z hF
  refine ⟨fun XX hXX => ?_, fun hLv => ?_⟩
  · obtain ⟨N, hh, μ, -, -, -, -, -, h⟩ := hA
    exact ⟨N, fun _ => GaussFieldAbelConverse.zc p hh, μ, h XX hXX⟩
  obtain ⟨δ, Y, -, hCrv, hV, hform⟩ := ab_lev hC hG hR M z hF hLv hA
  have h1 := (chowFormExistence_holds p _ _ δ z.G.θ Y z.IsVisiblePoint₂ hCrv hV).1
  refine fun y hy => ⟨(h1 y hy).1, (h1 y hy).2, fun XX hXX u hu => ?_⟩
  obtain ⟨g, v, hg⟩ := hform y hy XX hXX
  obtain ⟨q, hq⟩ := implicitDifferentialTrdegOne₂ p _ _ (h1 y hy).1 u v fun a ha => hu ((z.G.memIffMemRangeEmbedding _).2 ⟨a, ha⟩)
  refine ⟨fun j => g j * q, fun φ y' hy' hφ hθ L x0 F hL D hD hr j k => ?_⟩
  rw [hg φ y' ((h1 y hy).2 y' hy' (spec_of_algHom_ratio hy.1 φ hφ) hθ).1 hφ L x0 F hL D hD hr j k,
    hq φ L (D k) hr (hD k).2.1 (hD k).2.2.1 fun a => (hD k).2.2.2.1 _ ((z.G.memIffMemRangeEmbedding _).2 ⟨a, rfl⟩), map_mul,
    mul_assoc]

theorem chowFormAnyGenus_of_abelRelation₅ (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hR : LevelEtaRankOne p) (h0 : AbelRelation p) : L1.ChowFormAnyGenus p := by
  intro X hNS M z hF h3 hLv
  obtain ⟨δ, Y, hδ, hCrv, hV, -⟩ := ab_lev hC hG hR M z hF hLv
    (abel_converse_data_of_isFull h0 X hNS M z hF)
  obtain ⟨Ch, h⟩ := (chowFormExistence_holds p _ _ δ z.G.θ Y z.IsVisiblePoint₂ hCrv hV).2
  exact ⟨δ, Ch, hδ, h⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.Q.LevelTower.AbelConverseLevelData
end
