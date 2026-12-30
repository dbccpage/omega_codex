import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.EigenvalueStatements
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.Statement
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open AutomorphicRepresentationsGL (Cusp)
open WeilDeligneTheory (ptV)
noncomputable section
namespace ModularityOverCMFields
def EllipticLocalGlobalCompatibility : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (W : WeierstrassCurve k) [W.IsElliptic]
  (π : Cusp k (Fin 2)), W0 π → (∀ v, TotallyRealModularity.Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = TotallyRealModularity.sE W v) →
  ∀ (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]) (ι : Ql l ≃+* ℂ), EllipticTateModule.Tate k (W.map (algebraMap k Qb)) e ρ →
    ∀ v : TotallyRealModularity.Pl k, (l : Zb) ∉ (ptV k v).P →
      WeilDeligneTheory.wdPar (ptV k v) ι (fun g => (gen (EllipticTateModule.du ρ) g).val) =
        AutomorphicRepresentationsGL.rec' (ptV k v) (Fin 2) ((π.loc v).tw ((1 - ((2 : ℕ) : ℂ)) / 2))
def LocalGlobalCompatibilityOfInputs : Prop := IsobaricModularityOverCMFields → BigImageTrichotomyCM → TotallyRealModularity.TateModuleNonIntegralJ → Zz.NotAbZ → Zz.ZEm → TotallyRealModularity.TotallyRealFieldWithFrobeniusPower → TotallyRealModularity.PotentiallyGoodReduction → EllipticLocalGlobalCompatibility
def FunctionalEquationWithConductor₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
  TotallyRealModularity.HasseWeilCond' W
end ModularityOverCMFields
