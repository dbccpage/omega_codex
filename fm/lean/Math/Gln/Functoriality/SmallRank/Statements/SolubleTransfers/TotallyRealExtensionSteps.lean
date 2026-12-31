import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
def CMExtensionExactTransfers : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'], IsCMField k → IsCMField k' → k ≤ k' → AIx k k' ∧ BCx k k'
def OneVariableTwistSeparation : Prop := Cyc fun k k₁ _ _ d _ _ _ C => ∀ (F F₁ : Fld) [NumberField F] [NumberField F₁] (h : k ≤ F) (m : ℕ) (Θ : PrimeIndexedFunctionSystem), IsTowerOverCMField F →
  F₁ = F ⊔ k₁ → ¬ k₁ ≤ F → IsCharacterSystem F₁ m Θ → (∀ ψ : Gal k₁ →* ℂˣ, HasFiniteLevel₅ ψ → ∃ Z : Isob F, AutomorphicTensorProduct.Unit Z ∧ wS Z = IndS F F₁ (Θ * cS k₁ ψ)) →
  ∃ X : Isob F₁, AutomorphicTensorProduct.Unit X ∧ wS X = Θ
def FiniteDeepCandidates : Prop := ∀ (c : Kf) (X₁ : Isob c.K₁) (Θ : PrimeIndexedFunctionSystem), c.Inv X₁ → IsCharacterSystem c.K (rank X₁) Θ → CharacterSystemRestriction c.K₁ Θ = wS X₁ →
  (∀ (N : Fld) (T : Finset (Ideal Zb)), Lvl c.F c.K N → (∀ P ∈ T, P.IsMaximal) → ∃ ψ : Gal c.K →* ℂˣ, HasFiniteLevel₅ ψ ∧ (∀ P ∈ T, Deep c.F N ψ P) ∧
    ∃ y : Isob c.F, AutomorphicTensorProduct.Unit y ∧ wS y = IndS c.F c.K (Θ * cS c.K ψ)) → ∃ X : Isob c.K, AutomorphicTensorProduct.Unit X ∧ wS X = Θ
def IsDisjointOver (F F' M : Fld) : Prop := ∀ g ∈ Gal F, ∃ a ∈ Gal F', a⁻¹ * g ∈ Gal M
def TotallyRealExtensionOverTowers : Prop := ∀ (F F' M K K' : Fld) [NumberField F] [NumberField F'] [NumberField M] [NumberField K] [NumberField K'], IsTowerOverCMField F → IsTowerOverCMField F' →
  F ≤ F' → SolStep F M → IsDisjointOver F F' M → F ≤ K → K ≤ M → K' = K ⊔ F' → AIx F F' → BCx F F' → AIx K K' ∧ BCx K K'
def IsSolubleTotallyRealCompositumPair (K K' : Fld) : Prop := ∃ (F F' : Fld) (_ : NumberField F) (_ : NumberField F'), IsTotallyReal F ∧ IsTotallyReal F' ∧ F ≤ F' ∧
  HasSolubleGaloisClosure F K ∧ HasSolubleGaloisClosure (K ⊔ F') K'
def ExactTransferTotallyRealCompositum : Prop := ∀ (K K' : Fld) [NumberField K] [NumberField K'], IsSolubleTotallyRealCompositumPair K K' → AIx K K' ∧ BCx K K'
def WeakTransferTotallyRealCompositum : Prop := ∀ (K K' : Fld) [NumberField K] [NumberField K'] (h : K ≤ K'), IsSolubleTotallyRealCompositumPair K K' →
  (∀ B : Isob K', AutomorphicTensorProduct.Unit B → ∃ A : Isob K, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h B A ∧
    ∀ φ, isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter B φ') ∧
  ∀ A : Isob K, AutomorphicTensorProduct.Unit A → ∃ A' : Isob K', AutomorphicTensorProduct.Unit A' ∧ rank A' = rank A ∧ (∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))) ∧
    ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w)
def FactorsSolubleOverTotallyReal (K : Fld) {n : ℕ} (ρ : Gal K →* Mat n ℂ) : Prop := ∃ (F L₀ L : Fld) (_ : NumberField F) (_ : NumberField L₀), IsTotallyReal F ∧
  IsTotallyReal L₀ ∧ GalOver F L₀ ∧ SolStep L₀ L ∧ GalOver F L ∧ HasSolubleGaloisClosure F K ∧ K ≤ L ∧ ∀ g : Gal K, (g : G) ∈ Gal L → ρ g = 1
def StrongArtinRadical : Prop := ∀ (K : Fld) [NumberField K] (n : ℕ) (ρ : Gal K →* Mat n ℂ), Irred ρ → FactorsSolubleOverTotallyReal K ρ →
  ∃ π : CF K, MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ) ∧ ∀ φ, isobaricInfinitesimalCharacter {π} φ = Multiset.replicate n 0
end SolubleTowers.N
