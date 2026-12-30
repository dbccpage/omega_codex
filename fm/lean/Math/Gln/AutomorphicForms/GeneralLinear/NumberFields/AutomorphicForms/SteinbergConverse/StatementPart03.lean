import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart02
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NumberFieldSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.GodementJacquet (hh HasModerateGrowthOfOrder)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory
variable (k : Type) [Field k] [NumberField k]
def St_converse [AdeleTopologyProperties k] : Prop := ∀ n ≥ 1, ∃ m > n + 1, ∀ D : Data k n, D.Hyp m → LanglandsGroupStatements.IsWeaklyAutomorphic D.sys
def St_field : Prop := ∀ P : Finset (Pl ℚ), ∃ (k : Type) (_ : Field k) (_ : NumberField k),
  JacquetLanglandsSteinberg.Biquadratic k ∧ Module.finrank ℚ k ≤ 4 ∧ ∀ v ∈ P, Descent.Splits k v
def Covered (Y : Set (Ad k)ˣ) : Prop := JacquetLanglandsSteinberg.Biquadratic k → ∀ m ≥ 3, {ℓ : ℕ | ℓ.Prime ∧ (∀ v : Pl k, (ℓ : 𝓞 k) ∈ v.asIdeal → q v = ℓ) ∧
  ∀ α : Pl k → Fin m → ℂ, JacquetLanglandsSteinberg.TestOn Y m ℓ α →
    ∀ (L : Lin) [World L] [Large L] (Θ : Theta L) (Z : GaussianFoundations.Flow) (N : Cover Θ Z), Equipped L → IsAbsolute N → ∀ Λ : Labels N k,
      ∃ ρ : LanglandsGroupStatements.Param Λ.group m, LanglandsGroupStatements.Schur ρ ∧
        ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (ρ u).val.charpoly.roots = Finset.univ.val.map (α v)}.Infinite
def DeterminantTwistRemoval : Prop := JacquetLanglandsSteinberg.Untwist k → Covered k .univ → Covered k {z | ln z = 0}
def St_places : Prop := ∀ᶠ ℓ : ℕ in atTop, ℓ.Prime → ∃ (L S₀ : Finset (Pl k)) (u₀ u : Pl k) (δ ϖ : (u₀.adicCompletion k)ˣ),
  (∀ v, v ∈ L ↔ (ℓ : 𝓞 k) ∈ v.asIdeal) ∧ L.card ≤ Module.finrank ℚ k ∧ (∀ v ∈ L, IsUnramifiedCharacterOff 1 {v}ᶜ) ∧ L ⊆ S₀ ∧ u₀ ∈ S₀ \ L ∧ u ∈ S₀ \ L ∧ u ≠ u₀ ∧
  IsUnramifiedCharacterOff 1 (S₀ : Set (Pl k)) ∧ HasAddCharConductorMaximalIdeal u₀ δ ∧ Unif u₀ ϖ
def RationalPotentialAutomorphy : Prop := B.ConverseBoundOverNumberField → (∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k], Covered k {z | ln z = 0} ∧ Arcs.St_local k ∧ St_converse k) →
  (∀ (K : Type) [Field K] [NumberField K], WeakInduction ℚ K) → Descent.Potential

end GeneralLinearForms.Steinberg
