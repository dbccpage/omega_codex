import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Statement

open NumberField RamanujanSelberg

namespace GeneralLinearForms.MainTheorems₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Newforms

def LevelIsConductor (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : Prop := ∀ (m : ℕ) (F : CuspEigenformOfRank K m), ∃ 𝔠 : Pl K →₀ ℕ,
  Full F 𝔠 (lr (FunctorialLifts₂.sat F.f)) (fun v => (EpsilonFactors₂.epsilonExponentAndRootNumber v F.f).2) ∧ (∀ v, (EpsilonFactors₂.epsilonExponentAndRootNumber v F.f).1 = 𝔠 v) ∧
  (∀ μ N ε, EpsilonFactors₂.HasFunctionalEquation q (lr (FunctorialLifts₂.sat F.f)) μ N ε → N = ((discr K).natAbs ^ (m + 1) * 𝔠.prod fun v x => Ideal.absNorm v.asIdeal ^ x : ℕ)) ∧
  ∀ R : Family, IsRec R → ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v, PlaceOf t v → EpsilonFactors₂.artin (EpsilonFactors₂.inert t) (R t (FunctorialLifts₂.sat F.f)) (lr (FunctorialLifts₂.sat F.f) v) = 𝔠 v

def WithNewforms : Prop := Extras ∧ ∀ (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K], LevelIsConductor K

end GeneralLinearForms.MainTheorems₃
