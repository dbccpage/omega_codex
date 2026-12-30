import Gln.Functoriality.Statements.Statements.LanglandsQuotients.RealQuotients
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
open NumberField Matrix Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open LocalHarmonicAnalysis.Lr (pr)
section defs
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def Onto (P' P : Submodule ℂ (GLFunction n 𝕜)) : Prop := ∃ A, IsGKModuleMap (.id _) P' P A ∧ ∀ f ∈ P, ∃ f' ∈ P', A f' = f
def hermitianDual {r : ℕ} (a : Fin r → SymmetricPowerDeduction.RI × ℝ) (t : Fin r) : SymmetricPowerDeduction.RI × ℝ := ((a t).1, -(a t).2)
def EqOnMaximalCompact (f g : GLFunction n 𝕜) : Prop := ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), f k = g k
def NoRep (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Prop := ∀ a ∈ φ, a.1.isRight → φ.count a ≤ 1
end defs
def HermitianDualPairing : Prop := ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) a ε, Card β a →
  (∀ f ∈ realStandardModule β a ε, ∃ f₀ ∈ realStandardModule β (hermitianDual a) ε, EqOnMaximalCompact f₀ f) ∧ ∃ B : GLFunction n ℝ →ₗ⋆[ℂ] GLFunction n ℝ →ₗ[ℂ] ℂ,
    ∀ f₀ ∈ realStandardModule β (hermitianDual a) ε, ∀ f ∈ realStandardModule β a ε, (∀ k ∈ UnitaryMaximalCompact ℝ (Fin n), B (rt k f₀) (rt k f) = B f₀ f) ∧
      (∀ X, B (lieDerivativeAlong (.id _) X f₀) f + B f₀ (lieDerivativeAlong (.id _) X f) = 0) ∧ (EqOnMaximalCompact f₀ f → (f ≠ 0 → 0 < (B f₀ f).re) ∧
        ∀ g₀ ∈ realStandardModule β (hermitianDual a) ε, ∀ g ∈ realStandardModule β a ε, EqOnMaximalCompact g₀ g → B f₀ g = conj (B g₀ f))
def SimpleOfHermitianDualSimple : Prop := ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) a ε, Card β a → (Simp (realStandardModule β (hermitianDual a) ε) → Simp (realStandardModule β a ε)) ∧
  ((∀ s t, (a s).2 = (a t).2) → HasUniqueMaximalSubmodule (realStandardModule β a ε) → Simp (realStandardModule β a ε))
def AsSd : Prop := HermitianDualPairing → SimpleOfHermitianDualSimple
def SubmoduleCoefficientsNoLeadingTerm : Prop := ∀ (j l : ℕ) (γ₁ : SymplecticTransfer.Blocks j) a₁ ε₁ (γ₂ : SymplecticTransfer.Blocks l) a₂ ε₂ (β : SymplecticTransfer.Blocks (j + l)) a ε,
  Card γ₁ a₁ → Card γ₂ a₂ → Card β a → (Antitone fun i => (a i).2) →
  (List.ofFn fun t => (a t, ε t)) = (List.ofFn fun t => (a₁ t, ε₁ t)) ++ (List.ofFn fun t => (a₂ t, ε₂ t)) →
  (∀ s t, (a₂ t).2 < (a₁ s).2) → 0 < j → 0 < l → Simp (realStandardModule γ₁ a₁ ε₁) → Simp (realStandardModule γ₂ a₂ ε₂) →
  ∀ N < realStandardModule β a ε, IsGK N → ∀ f ∈ N, ∀ f₀ ∈ realStandardModule β a ε,
    Tendsto (fun t : ℝ => t ^ (LocalHarmonicAnalysis.Lr.L.sj j (fun x => (a (β.blk x)).2) - LocalHarmonicAnalysis.Lr.L.sj j fun x : Fin (j + l) => (rhoB (j + l) x).re) *
      ‖pr f₀ f (LocalHarmonicAnalysis.Lr.L.at' ℝ (j + l) j t)⁻¹‖) (𝓝[>] 0) (𝓝 0)
def TwoBlockCloseExponents : Prop := ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) a ε (s t : Fin β.r), Card β a → β.r = 2 → s < t → (a t).2 < (a s).2 →
  (a s).2 < (a t).2 + 1 → Simp (realStandardModule β a ε)
def AsTw : Prop := OneBlockAndEqualRealPartSimple → SubmoduleCoefficientsNoLeadingTerm → TwoBlockCloseExponents
def BlockSwapLimit : Prop := ∀ (n : ℕ) (β β' : SymplecticTransfer.Blocks n) a ε a' (c : Fin β.r → ℝ) (c' : Fin β'.r → ℝ), Card β a → Card β' a' →
  Simp (realStandardModule β a ε) → (∀ ε', Simp (realStandardModule β' a' ε')) →
  (∀ᶠ s : ℝ in 𝓝[>] 0, ∃ ε' A, IsGKModuleMap (.id _) (realStandardModule β' (fun t => ((a' t).1, (a' t).2 + s * c' t)) ε')
      (realStandardModule β (fun t => ((a t).1, (a t).2 + s * c t)) ε) A ∧ Set.BijOn A (realStandardModule β' (fun t => ((a' t).1, (a' t).2 + s * c' t)) ε')
      (realStandardModule β (fun t => ((a t).1, (a t).2 + s * c t)) ε)) → ∃ ε', Onto (realStandardModule β' a' ε') (realStandardModule β a ε)
def DiscreteSeriesSignFlip : Prop := (∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) a ε ε', Card β a → Onto (realStandardModule β a ε') (realStandardModule β a ε)) ∧
  AllK fun 𝕜 _ n => (∀ P P' P'' : Submodule ℂ (GLFunction n 𝕜), Onto P'' P' → Onto P' P → Onto P'' P) ∧
    (∀ P P' : Submodule ℂ (GLFunction n 𝕜), IsGK P → IsGK P' → Onto P' P → P ≠ ⊥ → HasUniqueMaximalSubmodule P' → HasUniqueMaximalSubmodule P) ∧
    ∀ (β : SymplecticTransfer.Blocks n) (m : Fin β.r → ℕ) (o : ∀ i, Fin (m i) ≃o β.B i) (P Q : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)),
      (∀ i, IsGK (P i) ∧ IsGK (Q i) ∧ Onto (Q i) (P i)) → Onto (LocalHarmonicAnalysis.Lr.P.InducedFromLeviSubmodule o (LocalHarmonicAnalysis.Lr.P.tn Q)) (LocalHarmonicAnalysis.Lr.P.InducedFromLeviSubmodule o (LocalHarmonicAnalysis.Lr.P.tn P))
def TwoBlockExchange : Prop := ∀ (n : ℕ) (β β' : SymplecticTransfer.Blocks n) a ε a' ε', Card β a → Card β' a' → β.r = 2 →
  List.ofFn a' = (List.ofFn a).reverse → (∀ s t, (a s).2 < (a t).2 + 1) → Onto (realStandardModule β' a' ε') (realStandardModule β a ε)
def TwoBlockExchangeOfSimplicity : Prop := PeelableUniqueMaximalSubmodule → OneBlockAndEqualRealPartSimple → SimpleOfHermitianDualSimple → TwoBlockCloseExponents → BlockSwapLimit → DiscreteSeriesSignFlip → TwoBlockExchange
def StandardModulePermutationOnto : Prop := ∀ (n : ℕ) (β β' : SymplecticTransfer.Blocks n) a ε a' ε', Card β a → Card β' a' →
  Finset.univ.val.map a = Finset.univ.val.map a' →
  (∀ s t, (a s).2 < (a t).2 + 1) ∨ ((Antitone fun i => (a i).2) ∧ Antitone fun i => (a' i).2) → Onto (realStandardModule β' a' ε') (realStandardModule β a ε)
def BlockExchangeOntoImplication : Prop := DiscreteSeriesSignFlip → TwoBlockExchange → StandardModulePermutationOnto
def TemperedIrreducibility (H : Multiset (SymmetricPowerDeduction.RI × ℝ) → Prop) : Prop := ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) a ε, Card β a → (∀ s t, (a s).2 = (a t).2) →
  (∀ s t, s ≤ t → (a s).1.isRight → (a t).1.isRight) → H (Finset.univ.val.map a) → HasUniqueMaximalSubmodule (realStandardModule β a ε)
def UniqueIrreducibleQuotients (H : Multiset (SymmetricPowerDeduction.RI × ℝ) → Prop) : Prop := ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) a ε, Card β a → H (Finset.univ.val.map a) →
  (Antitone fun i => (a i).2) ∨ (∀ s t, (a s).2 < (a t).2 + 1) → HasUniqueMaximalSubmodule (realStandardModule β a ε)
def UniqueQuotientImplication : Prop := PeelableUniqueMaximalSubmodule → LanglandsLemmaTwoBlocks → SimpleOfHermitianDualSimple → DiscreteSeriesSignFlip → StandardModulePermutationOnto → TemperedIrreducibility NoRep ∧
  ∀ H : Multiset (SymmetricPowerDeduction.RI × ℝ) → Prop, (∀ φ ψ, ψ ≤ φ → H φ → H ψ) → TemperedIrreducibility H → UniqueIrreducibleQuotients H
end InducedModule
