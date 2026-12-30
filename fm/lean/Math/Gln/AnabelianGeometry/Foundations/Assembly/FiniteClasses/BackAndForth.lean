import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.LimitsAndFiniteness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.KummerInduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.Main
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.LimitCores
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthGluing.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.ClosureOperator
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthArgument.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.LayerCorrespondence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InverseLimit.Main
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.Koenig
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InverseLimit.IsomorphismLift
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.TrivialIntersection
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.Stabilisers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.Ranks
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.Lifting

noncomputable section

namespace PadicSections
namespace G
namespace BackAndForth

open FrattiniFrame GeneralFamilyTypeFiniteness

theorem op_holds (hPA : UltralimitFunctionField.PicAny) : FrattiniOpenness.FrattiniSeriesIsOpen :=
  FrattiniOpenByKummer.frattiniSeriesIsOpen_of_towerKummerTheory TowerGaloisKummerLayer.towerGaloisKummerGenerated_holds (PicardTorsionClosedField.picAll hPA) (towerKummerTheory_of_layerTowerEqTower twLayer)

abbrev C1Forall : Prop :=
  ∀ (k1 KK F1 F : Type) [Field k1] [Field KK] [Field F1] [Field F]
    [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
    [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F], UltralimitFunctionField.C1 k1 KK F1 F

theorem placeGroupsOverClosure_of_extensionProperty (hPA : UltralimitFunctionField.PicAny) (hLay : LimitLayers.AllLimitLayers)
    (h1 : LimitDataExistence₂.UltralimitFirstPropertyForAll) (h3 : LimitDataExistence₂.UltralimitThirdPropertyForAll) (hE : LimitDataExistence₂.UltraproductEmbeddingProperty) (hX : LimitDataExistence₂.UltralimitExistenceForAll)
    (hLD : ConstantExtensionTower.LinearDisjointnessDegreeEq) (hMT : ConstantExtensionTower.TowerUnderConstantExtension) (hM2 : CountableModels.AuxiliaryStatementFifteen)
    (hT : ∀ (p l m b n s : ℕ) (Q : Type) [Group Q], @LayerGenusAndTorsion.TorsKeep p l m b n s Q _)
    (hR : ∀ (p l m b n s : ℕ) (Q : Type) [Group Q], @CurveSequenceStatements.TransportAuxiliaryStatement p l m b n s Q _)
    (hExt : ModelIsomorphismExtension.ExtensionOverModel) (hC1 : C1Forall) (hside : BackAndForthAssembly.UltralimitHypotheses) : AuxiliaryStatementSeventeen :=
  BackAndForthAssembly.placeGroupsOverClosure_of_countableModelAscent (LimitDataExistence₂.limEx_of h1 h3 hE hX) CountableModelClosureOperator.c_of (BackAndForthProof₂.g2_of (op_holds hPA) hLay)
    (ConstantExtensionProof.m1_of hLD hMT) hM2
    (fun _ _ _ _ _ _ _ _ => LimitIsomorphism.l_of (op_holds hPA) KoenigIsomorphismsProof.koenig_holds QuotientIsoLiftProof.v3_holds TowerExhaustion.u_holds)
    (fun _ _ _ _ _ _ _ _ => StabilizerMatching.k1_of TowerExhaustion.u_holds (op_holds hPA))
    (fun p l m b n s Q _ => PairHypotheses.k2_of (StabilizerMatching.k1_of TowerExhaustion.u_holds (op_holds hPA))
      (PicardTorsionClosedField.picAll hPA) OpenSubgroupFixedField₂.layerIsFunctionField₂_of (hT p l m b n s Q))
    hR (CountableModelAscentProof.up_of hC1 (ConstantExtensionProof.m1_of hLD hMT) hExt) hC1 hside

end BackAndForth
end G
end PadicSections
