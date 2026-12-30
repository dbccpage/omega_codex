import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open AutomorphicRepresentationsGL (Cusp)
open WeilDeligneTheory (ptV)
noncomputable section
namespace TotallyRealModularity
def TateModuleLocalGlobalCompatibility : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (W : WeierstrassCurve k) [W.IsElliptic]
  (π : Cusp k (Fin 2)), QuaternionJacquetLanglands.IsWeightTwo π → (∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v) →
  ∀ (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]) (ι : Ql l ≃+* ℂ), EllipticTateModule.Tate k (W.map (algebraMap k Qb)) e ρ →
    ∀ v : Pl k, (l : Zb) ∉ (ptV k v).P →
      WeilDeligneTheory.wdPar (ptV k v) ι (fun g => (gen (EllipticTateModule.du ρ) g).val) =
        AutomorphicRepresentationsGL.rec' (ptV k v) (Fin 2) ((π.loc v).tw ((1 - ((2 : ℕ) : ℂ)) / 2))
def LocalGlobalCompatibilityOfInputs : Prop := ModularityTotallyRealSubfields → TotallyRealAndCMFunctoriality.FunctorialityTheorems → AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → RamanujanSelberg.UnramifiedParameterRestriction₂ → RamanujanSelberg.UnramifiedParameterSatakeMatch → TotallyRealFieldWithFrobeniusPower → PotentiallyGoodReduction → TateModuleNonIntegralJ → SteinbergIwahoriEigenvector →
  MoretBaillyTheory.T.BigImageChebotarev → OddOrderPrimesChebotarev → EllipticTateModule.T.TateModuleExistence → EllipticTateModule.T.TateModuleGoodReduction → EllipticTateModule.T.MinimalModelComparison → WeilDeligneTheory.SolvableExtPrescribedCompletions → EllipticTateModule.T.FullImagePersists → EllipticTateModule.T.DualReductionDictionary → EllipticTateModule.T.GoodReductionBasics → EllipticTateModule.T.SplitPrimesBoundedPPart →
  EllipticTateModule.T.AbelianInertiaImages → Chebotarev → EllipticTateModule.T.PointMapAdditive → TateModuleLocalGlobalCompatibility
end TotallyRealModularity
