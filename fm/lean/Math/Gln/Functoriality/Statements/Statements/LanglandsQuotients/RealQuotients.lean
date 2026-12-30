import Gln.Functoriality.Statements.Statements.LanglandsQuotients.IrreducibilityStatements
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.RealExistence
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open AutomorphicRepresentation (prods)
open LocalHarmonicAnalysis.Lr (Eqv)
open LocalHarmonicAnalysis.Lr.D (Adj PD Good AdjacentPairsDisjoint ch)
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData)
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn E)
section defs
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def IsSumIrreducibleGK (P : Submodule ℂ (GLFunction n 𝕜)) : Prop := ∀ N₁ ≤ P, ∀ N₂ ≤ P, IsGK N₁ → IsGK N₂ → N₁ ⊔ N₂ = P → N₁ = P ∨ N₂ = P
def HasUniqueMaximalStable {X : Type} [AddCommGroup X] [Module ℂ X] (V : Submodule ℂ X) (𝒪 : Set (X →ₗ[ℂ] X)) : Prop :=
  (∀ a ∈ 𝒪, ∀ x ∈ V, a x ∈ V) ∧ ∃ R < V, ∀ U < V, (∀ a ∈ 𝒪, ∀ x ∈ U, a x ∈ U) → U ≤ R
def gkOperators (P : Submodule ℂ (GLFunction n 𝕜)) : Set (GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜) :=
  {a | (∃ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ f, a f = rt k f) ∨ ∃ X, ∀ f ∈ P, a f = lieDerivativeAlong (.id _) X f}
def lastRow (j : Fin (n + 1)) (g : GLn (n + 1) ℝ) : ℂ := (g.val (Fin.last n) j : ℝ)
def eDn (e : Fin (n + 1) → ℕ) : Fin (n + 1) → ℕ := Function.update e (Fin.last n) (e (Fin.last n) + 1)
def lowerLastExponent (u : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ := Function.update u (Fin.last n) (u (Fin.last n) - 1)
def kUp (κ : Adj (n + 1) → ℕ) (q : Adj (n + 1)) : ℕ := if q.b = Fin.last n then κ q + 1 else κ q
end defs
def CasimirScalarAction : Prop := ∀ n : ℕ, ∃ c₀ : ℂ, ∀ (e : Fin n → ℕ) (u : Fin n → ℂ) (f : GLFunction n ℝ), SmoothG f → Eqv (ch e u) f →
  ∑ i, ∑ j, lieDerivativeAlong (.id _) (single i j (1 : ℝ)) (lieDerivativeAlong (.id _) (single j i (1 : ℝ)) f) = (∑ a, u a ^ 2 + c₀) • f
def TrCore : Prop := ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (u : Fin (n + 1) → ℂ), (∀ a, a ≠ Fin.last n → u a ≠ u (Fin.last n)) →
  ∃ p : (Fin (n + 1) → GLFunction (n + 1) ℝ) →ₗ[ℂ] GLFunction (n + 1) ℝ, (∀ g ∈ PrincipalSeriesSubmodule₂ (ch (eDn e) (lowerLastExponent u)), p (fun j => lastRow j * g) = g) ∧
    ∀ N ≤ PrincipalSeriesSubmodule₂ (ch e u), IsGK N → ∀ h, (∀ j, h j ∈ N) → p h ∈ PrincipalSeriesSubmodule₂ (ch (eDn e) (lowerLastExponent u)) ∧ ∀ j, lastRow j * p h ∈ N
def TranslationCoreImplication : Prop := CasimirScalarAction → TrCore
def PrincipalSeriesMultipliers : Prop := ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (u : Fin (n + 1) → ℂ) (D : Set (Adj (n + 1))) κ, Good e u D κ → (∀ q ∈ D, 0 < κ q) →
  (∀ p ∈ D, ∀ q ∈ D, p ≠ q → AdjacentPairsDisjoint p q) → Good (eDn e) (lowerLastExponent u) D (kUp κ) ∧
  (∀ g ∈ PrincipalSeriesSubmodule₂ (ch (eDn e) (lowerLastExponent u)), g ∈ PD (eDn e) (lowerLastExponent u) D (kUp κ) ↔ ∀ j, lastRow j * g ∈ PD e u D κ) ∧
  (∀ f ∈ PD e u D κ, ∃ g : Fin (n + 1) → GLFunction (n + 1) ℝ, (∀ j, g j ∈ PD (eDn e) (lowerLastExponent u) D (kUp κ)) ∧ f = ∑ j, lastRow j * g j) ∧
  ∀ N ≤ PrincipalSeriesSubmodule₂ (ch e u), IsGK N → ∃ M ≤ PrincipalSeriesSubmodule₂ (ch (eDn e) (lowerLastExponent u)), IsGK M ∧
    ∀ g ∈ PrincipalSeriesSubmodule₂ (ch (eDn e) (lowerLastExponent u)), g ∈ M ↔ ∀ j, lastRow j * g ∈ N
def EvOn : Prop := AllK fun 𝕜 _ n => ∀ (β : SymplecticTransfer.Blocks n) (m : Fin β.r → ℕ) (o : ∀ i, Fin (m i) ≃o β.B i)
  (P : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)), (∀ i, IsGK (P i)) → ∀ u ∈ tn P, ∃ F ∈ InducedFromLeviSubmodule o (tn P), E o F = u
def TensorUniqueMaximalStable : Prop := ∀ (r : ℕ) (H : Fin r → Type) (V : ∀ i, Submodule ℂ (H i → ℂ)) (𝒪 : ∀ i, Set ((H i → ℂ) →ₗ[ℂ] (H i → ℂ))),
  ∀ i₀, HasUniqueMaximalStable (V i₀) (𝒪 i₀) → (∀ i, i ≠ i₀ → IsSimpleUnderOperators (V i) (𝒪 i)) → HasUniqueMaximalStable (prods fun i => (V i : Set (H i → ℂ))) {b | ∃ i, ∃ a ∈ 𝒪 i, b = inVar i a}
def UmO : Prop := AllK fun 𝕜 _ n => ∀ (χ : Fin n → 𝕜 → ℂ), ∀ P ≤ PrincipalSeriesSubmodule₂ χ, IsGK P →
  (HasUniqueMaximalSubmodule P → HasUniqueMaximalStable P (gkOperators P)) ∧ (Simp P → IsSimpleUnderOperators P (gkOperators P) ∧ HasUniqueMaximalSubmodule P) ∧
  (HasUniqueMaximalSubmodule P → IsSumIrreducibleGK P) ∧ (IsFinitelyGeneratedGK P → P ≠ ⊥ → IsSumIrreducibleGK P → HasUniqueMaximalSubmodule P)
def OneBlockAndEqualRealPartSimple : Prop := (∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) a ε, Card β a → β.r = 1 → Simp (realStandardModule β a ε)) ∧
  ∀ (n : ℕ) (e : Fin n → ℕ) (u : Fin n → ℂ), (∀ a b, (u a).re = (u b).re) → Simp (PrincipalSeriesSubmodule₂ (ch e u))
def LanglandsLemmaTwoBlocks : Prop := ∀ (j l : ℕ) (γ₁ : SymplecticTransfer.Blocks j) a₁ ε₁ (γ₂ : SymplecticTransfer.Blocks l) a₂ ε₂ (β : SymplecticTransfer.Blocks (j + l)) a ε,
  Card γ₁ a₁ → Card γ₂ a₂ → Card β a → (Antitone fun i => (a i).2) →
  (List.ofFn fun t => (a t, ε t)) = (List.ofFn fun t => (a₁ t, ε₁ t)) ++ (List.ofFn fun t => (a₂ t, ε₂ t)) →
  (∀ s t, (a₂ t).2 < (a₁ s).2) → 0 < j → 0 < l → HasUniqueMaximalSubmodule (realStandardModule γ₁ a₁ ε₁) → Simp (realStandardModule γ₂ a₂ ε₂) → HasUniqueMaximalSubmodule (realStandardModule β a ε)
def LanglandsLemmaImplication : Prop := EvOn → TensorUniqueMaximalStable → UmO → LanglandsLemmaTwoBlocks
def Peel {n : ℕ} (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) : Prop :=
  ∀ b : Fin n, (∀ c, b < c → β.blk c ≠ β.blk b) → (∀ c < b, (InducingCharacterData β a ε c).2 ≠ (InducingCharacterData β a ε b).2) ∨
    ∀ t ≤ β.blk b, (a t).1.isLeft ∧ (a t).2 = (a (β.blk b)).2
def PeelableUniqueMaximalSubmodule : Prop := (∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) a ε, Card β a → (Antitone fun i => (a i).2) → Peel β a ε → HasUniqueMaximalSubmodule (realStandardModule β a ε)) ∧
  ∀ (n : ℕ) (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (x : ℝ), (∀ a ∈ φ, a.2 = x) → (pz (restrictRealParameterToComplex φ)).Nodup ∨ (∀ a ∈ φ, a.1.isLeft) → RealUniqueMaximalSubmodule n φ
def RegularUniqueQuotientImplication : Prop := TrCore → PrincipalSeriesMultipliers → EvOn → UmO → OneBlockAndEqualRealPartSimple → LanglandsLemmaTwoBlocks → PeelableUniqueMaximalSubmodule
end InducedModule
