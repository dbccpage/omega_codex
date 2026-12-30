import Gln.Functoriality.SmallRank.Statements.SymmetricPowerDeduction.SymmetricPowers
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GlobalHypotheses

open scoped Matrix

namespace GaloisComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.AutomorphicData

def RegularAlgebraicSelfDual (W : SymmetricPowerDeduction.AutomorphicData) (m : ℕ) (K : TotallyRealSubfield) : Type :=
  {τ : W.Cusp K // W.rank τ = m ∧ IsRegularAlgebraicOddRank τ ∧ SD τ}

def TwIso {m : ℕ} {ι : PrimeWithPadicComplexIso} {K : TotallyRealSubfield} (r : MatrixGaloisRep ι K) (ρ : AutomorphyLiftingStatement.Rep m (AutomorphyLiftingStatement.Ol ι.l)) : Prop :=
  ∃ (A : Matrix (Fin r.n) (Fin m) ι.k) (B : Matrix (Fin m) (Fin r.n) ι.k), A * B = 1 ∧ B * A = 1 ∧
    ∀ g : GG K, r.ρ g * A = A * (AutomorphyLiftingStatement.eps ι.l g ^ (m / 2) • (AutomorphyLiftingStatement.gen ρ g).val)

structure SelfDualFormsDictionary {m : ℕ} (W9 : AutomorphyLiftingStatement.World m) (W : SymmetricPowerDeduction.AutomorphicData) where
  e : ∀ K : TotallyRealSubfield, RegularAlgebraicSelfDual W m K ≃ {π : W9.Cusp // W9.SD K.K π}
  gal : ∀ (K : TotallyRealSubfield) (τ : RegularAlgebraicSelfDual W m K) (ι : PrimeWithPadicComplexIso), TwIso (W.gal ι τ.1) (W9.r (e K τ).1 ι.l ι.e)

def GaloisComparisonImplication : Prop := ∀ W : SymmetricPowerDeduction.AutomorphicData,
  (∀ m : ℕ, m.Prime → m ≠ 2 → ∃ W9 : AutomorphyLiftingStatement.World m, Nonempty (SelfDualFormsDictionary W9 W) ∧ W9.SelfDualTotallyRealBaseChange) → SymmetricPowerDeduction.SelfDualPrimeRankBaseChange W

def SelfDualFormsComparison : Prop := ∀ (W : SymmetricPowerDeduction.AutomorphicData) (m : ℕ) (W9 : AutomorphyLiftingStatement.World m), SelfDualFormsDictionary W9 W → W9.SelfDualTotallyRealBaseChange →
  ∀ {F K : TotallyRealSubfield} (h : F ≤ K) (τ : RegularAlgebraicSelfDual W m F) (B : Finset ℕ),
    (∀ ι, ι.l ∉ B → (W.gal ι τ.1).Irred) →
    ∃ τ' : RegularAlgebraicSelfDual W m K, ∀ ι, (W.gal ι τ'.1).Iso ((W.gal ι τ.1).res h)

def Serre (W : SymmetricPowerDeduction.AutomorphicData) : Prop :=
  ∀ (ι : PrimeWithPadicComplexIso) (K : TotallyRealSubfield) (r : MatrixGaloisRep ι K) (M : IntermediateField ℚ Om) (h : K.K ≤ M)
    (χ : M.fixingSubgroup →* ι.kˣ) (v : Fin r.n → ι.k), r.IsContinuousRep → W.IsHT r →
    FiniteDimensional ℚ M → (∀ (M₀ : Subfield M) [CharZero M₀], ¬ NumberField.IsCMField M₀) →
    (Continuous fun s => (χ s : ι.k)) → v ≠ 0 →
    (∀ s : M.fixingSubgroup,
      r.ρ ⟨s, IntermediateField.fixingSubgroup_le h s.2⟩ *ᵥ v = (χ s : ι.k) • v) →
    ∃ (k : ℤ) (n : ℕ), 0 < n ∧ ∀ s : M.fixingSubgroup, ((χ s : ι.k) * AutomorphyLiftingStatement.eps ι.l s ^ (-k)) ^ n = 1

def AuxiliaryPropertyOfSerre : Prop := ∀ W : SymmetricPowerDeduction.AutomorphicData, GalFacts W → Serre W → IrreducibleOnOpenSubgroups W

def DictionaryAuxiliaryProperty : Prop := ∀ (W : SymmetricPowerDeduction.AutomorphicData) (m : ℕ) (W9 : AutomorphyLiftingStatement.World m), m.Prime → m ≠ 2 →
  SelfDualFormsDictionary W9 W → IrreducibleOnOpenSubgroups W → W9.IrreducibleOverFiniteExtensions

def DictionaryConsistent : Prop := ∀ (m : ℕ) (W9 : AutomorphyLiftingStatement.World m), m ≠ 1 →
  (∀ F π, W9.SD F π → ∀ (l : ℕ) [Fact l.Prime] ι, AutomorphyLiftingStatement.IsHom (CharactersWithLocalConditions.Gal F) (W9.r π l ι)) →
  ∃ W : SymmetricPowerDeduction.AutomorphicData, Nonempty (SelfDualFormsDictionary W9 W)

end GaloisComparison
