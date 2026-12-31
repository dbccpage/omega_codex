import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.KSections
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.ComplexStandardModules
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Statement
open Matrix MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
open LocalHarmonicAnalysis.Lr (IsQuasiCharacter₂ pr)
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn)
abbrev GLn (n : ℕ) (𝕜 : Type) [RCLike 𝕜] := GL (Fin n) 𝕜
abbrev GLFunction (n : ℕ) (𝕜 : Type) [RCLike 𝕜] := GL (Fin n) 𝕜 → ℂ
section defs
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def Recv {H : Type} [Group H] (j : GLn n 𝕜 →* H) (W V : Submodule ℂ (H → ℂ)) (M : Set (GLFunction n 𝕜)) : Prop :=
  ∃ T : GLFunction n 𝕜 →ₗ[ℂ] (H → ℂ), (∃ f ∈ M, T f ∉ W) ∧ ∀ f ∈ M, T f ∈ V ∧
    (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), T (rt k f) - rt (j k) (T f) ∈ W) ∧ ∀ X, T (lieDerivativeAlong (.id _) X f) - lieDerivativeAlong j X (T f) ∈ W
abbrev HasNonzeroMapToQuotient (N P : Submodule ℂ (GLFunction n 𝕜)) (M : Set (GLFunction n 𝕜)) : Prop := Recv (.id _) N P M
def HasOrderedRealStandardModule (R : Set (GLFunction n ℝ) → Prop) (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Prop :=
  ∃ (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ), (∀ i, Fintype.card (β.B i) = (a i).1.dim) ∧
    (Antitone fun i => (a i).2) ∧ φ = Finset.univ.val.map a ∧ R (realStandardModule β a ε : Set _)
def HasOrderedComplexPrincipalSeries (R : Set (GLFunction n ℂ) → Prop) (φ : Multiset (ℤ × ℂ)) : Prop :=
  ∃ a : Fin n → ℤ × ℂ, (Antitone fun i => (a i).2.re) ∧ φ = Finset.univ.val.map a ∧
    R (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2) : Set _)
def Card (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) : Prop := ∀ i, Fintype.card (β.B i) = (a i).1.dim
def Invt (e : Fin n → ℕ) (u : Fin n → ℂ) (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Prop :=
  Finset.univ.val.map u = pz (restrictRealParameterToComplex φ) ∧
  ∀ z : ℂ, (∑ i, if ∃ m : ℤ, u i + e i = z + 2 * m then 1 else 0) = ArchimedeanBaseChange.InducingCharacterParityCount φ z
def Nrm (χ : Fin n → 𝕜 → ℂ) (ν : Fin n → ℝ) : Prop := ∀ a x, x ≠ 0 → ‖χ a x‖ = ‖x‖ ^ (LocalHarmonicAnalysis.Lr.dk 𝕜 * ν a)
def SharesMatrixCoefficients (P P' : Submodule ℂ (GLFunction n 𝕜)) : Prop :=
  ∃ f₀ ∈ P, ∃ f₀' ∈ P', f₀' ≠ 0 ∧ ∀ f' ∈ P', ∃ f ∈ P, pr f₀' f' = pr f₀ f
def IsFinitelyGeneratedGK (P : Submodule ℂ (GLFunction n 𝕜)) : Prop := ∃ U ≤ P, FiniteDimensional ℂ U ∧ (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ f ∈ U, rt k f ∈ U) ∧
  ∀ Q ≤ P, IsGK Q → U ≤ Q → Q = P
end defs
def AllK (P : ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), Prop) : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), P 𝕜 n
def QuotientMapComposition : Prop := AllK fun 𝕜 _ n => ∀ (H : Type) [Group H] (j : GLn n 𝕜 →* H) (W V : Submodule ℂ (H → ℂ))
  (P : Submodule ℂ (GLFunction n 𝕜)), IsGK P → (∀ φ ∈ W, (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), rt (j k) φ ∈ W) ∧ ∀ X, lieDerivativeAlong j X φ ∈ W) →
  Recv j W V P → ∃ N < P, IsGK N ∧ ∀ M, HasNonzeroMapToQuotient N P M → Recv j W V M
def RealQuotientExponentReduction : Prop := ∀ (n : ℕ) (e : Fin n → ℕ) (u : Fin n → ℂ), ∀ N < PrincipalSeriesSubmodule₂ fun i => chR (e i) (u i), IsGK N →
  ∃ φ, Invt e u φ ∧ HasOrderedRealStandardModule (HasNonzeroMapToQuotient N (PrincipalSeriesSubmodule₂ fun i => chR (e i) (u i))) φ
def Flat : Prop := ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) a ε, Card β a → ∃ (e : Fin n → ℕ) (u : Fin n → ℂ) (A : GLFunction n ℝ →ₗ[ℂ] GLFunction n ℝ),
  Invt e u (Finset.univ.val.map a) ∧ IsGKModuleMap (.id _) (PrincipalSeriesSubmodule₂ fun i => chR (e i) (u i)) (realStandardModule β a ε) A ∧
  ∀ f ∈ realStandardModule β a ε, ∃ f' ∈ PrincipalSeriesSubmodule₂ fun i => chR (e i) (u i), A f' = f
def CoefficientsDeterminedByJets₂ : Prop := AllK fun 𝕜 _ n => ∀ (χ χ' : Fin n → 𝕜 → ℂ) (Γ : Submodule ℂ (GLFunction n 𝕜 × GLFunction n 𝕜)), (∀ a, IsQuasiCharacter₂ (χ a) ∧ IsQuasiCharacter₂ (χ' a)) →
  (∀ p ∈ Γ, p.1 ∈ PrincipalSeriesSubmodule₂ χ ∧ p.2 ∈ PrincipalSeriesSubmodule₂ χ' ∧ (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), (rt k p.1, rt k p.2) ∈ Γ) ∧
    ∀ X, (lieDerivativeAlong (.id _) X p.1, lieDerivativeAlong (.id _) X p.2) ∈ Γ) →
  ∀ f₀ ∈ PrincipalSeriesSubmodule₂ χ, ∀ f₀' ∈ PrincipalSeriesSubmodule₂ χ', (∀ p ∈ Γ, pr f₀ p.1 1 = pr f₀' p.2 1) → ∀ p ∈ Γ, pr f₀ p.1 = pr f₀' p.2
def CompactSubmoduleSeparation : Prop := AllK fun 𝕜 _ n => ∀ (χ : Fin n → 𝕜 → ℂ), ∀ P ≤ PrincipalSeriesSubmodule₂ χ, (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ f ∈ P, rt k f ∈ P) →
  (∀ N ≤ P, (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ f ∈ N, rt k f ∈ N) → ∀ f₁ ∈ P, f₁ ∉ N →
    ∃ f₀ ∈ P, (∀ f ∈ N, pr f₀ f 1 = 0) ∧ pr f₀ f₁ 1 ≠ 0) ∧
  ∀ l : GLFunction n 𝕜 →ₗ[ℂ] ℂ, FiniteDimensional ℂ (Submodule.span ℂ {c : P → ℂ | ∃ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), c = fun f => l (rt k f.1)}) →
    ∃ f₀ ∈ P, ∀ f ∈ P, l f = pr f₀ f 1
def MatrixCoefficientLinkage : Prop := AllK fun 𝕜 _ n => ∀ (χ χ' : Fin n → 𝕜 → ℂ), (∀ a, IsQuasiCharacter₂ (χ a) ∧ IsQuasiCharacter₂ (χ' a)) → ∀ P ≤ PrincipalSeriesSubmodule₂ χ, ∀ P' ≤ PrincipalSeriesSubmodule₂ χ',
  IsGK P → IsGK P' → ∀ N < P, IsGK N → HasNonzeroMapToQuotient N P P' → SharesMatrixCoefficients P P'
def LinkageOfAnalyticity : Prop := CoefficientsDeterminedByJets₂ → CompactSubmoduleSeparation → MatrixCoefficientLinkage
def LanglandsExponentBounds : Prop := ∀ (n : ℕ) (β β' : SymplecticTransfer.Blocks n) a ε a' ε', Card β a → Card β' a' → (Antitone fun i => (a' i).2) →
  SharesMatrixCoefficients (realStandardModule β a ε) (realStandardModule β' a' ε') → ∑ x, (a (β.blk x)).2 = ∑ x, (a' (β'.blk x)).2 →
  ∀ lo hi : ℝ, (∀ i, lo ≤ (a i).2 ∧ (a i).2 ≤ hi) → ∀ i, lo ≤ (a' i).2 ∧ (a' i).2 ≤ hi
def Comb : Prop := ∀ (c : ℝ) (φ ψ : Multiset (SymmetricPowerDeduction.RI × ℝ)), (∀ a ∈ φ + ψ, |a.2 - c| < 1 / 2) →
  pz (restrictRealParameterToComplex φ) = pz (restrictRealParameterToComplex ψ) → (∀ z, ArchimedeanBaseChange.InducingCharacterParityCount φ z = ArchimedeanBaseChange.InducingCharacterParityCount ψ z) → φ = ψ
def T4R : Prop := ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) a ε (c : ℝ), Card β a → (∀ i, |(a i).2 - c| < 1 / 2) →
  ∀ N < realStandardModule β a ε, IsGK N → HasOrderedRealStandardModule (HasNonzeroMapToQuotient N (realStandardModule β a ε)) (Finset.univ.val.map a)
def T4ROfExponentReduction : Prop := RealQuotientExponentReduction → Flat → MatrixCoefficientLinkage → LanglandsExponentBounds → Comb → T4R
def T5R : Prop := ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) a ε, Card β a → (∀ i j, i < j → (a j).2 < (a i).2 + 1) →
  ∀ N < realStandardModule β a ε, IsGK N → HasOrderedRealStandardModule (HasNonzeroMapToQuotient N (realStandardModule β a ε)) (Finset.univ.val.map a)
def T5C : Prop := ∀ (n : ℕ) (a : Fin n → ℤ × ℂ), (∀ i j, i < j → (a j).2.re < (a i).2.re + 1) →
  ∀ N < PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2, IsGK N → HasOrderedComplexPrincipalSeries (HasNonzeroMapToQuotient N (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2)) (Finset.univ.val.map a)
def PrincipalSeriesFinitelyGenerated : Prop := AllK fun 𝕜 _ n => ∀ (χ : Fin n → 𝕜 → ℂ) ν, (∀ a, IsQuasiCharacter₂ (χ a)) → Nrm χ ν → IsFinitelyGeneratedGK (PrincipalSeriesSubmodule₂ χ)
def AsFg : Prop := CoefficientsDeterminedByJets₂ → CompactSubmoduleSeparation → PrincipalSeriesFinitelyGenerated
def InductionInStages₂ : Prop := (AllK fun 𝕜 _ n => ∀ (β : SymplecticTransfer.Blocks n) (m : Fin β.r → ℕ) (o : ∀ i, Fin (m i) ≃o β.B i) (χ : Fin n → 𝕜 → ℂ),
    (∀ a, χ a 1 = 1) → InducedFromLeviSubmodule o (tn fun i => PrincipalSeriesSubmodule₂ fun a => χ (o i a).1) = PrincipalSeriesSubmodule₂ χ) ∧
  ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (m : Fin β.r → ℕ) (o : ∀ i, Fin (m i) ≃o β.B i) (γ : ∀ i, SymplecticTransfer.Blocks (m i))
    (a : ∀ i, Fin (γ i).r → SymmetricPowerDeduction.RI × ℝ) (ε : ∀ i, Fin (γ i).r → ℕ),
    (∀ i, Card (γ i) (a i)) → ∃ (γ' : SymplecticTransfer.Blocks n) (s : Fin γ'.r ≃ Σ i, Fin (γ i).r),
      Card γ' (fun t => a (s t).1 (s t).2) ∧
      (∀ t t', t < t' → (s t).1 < (s t').1 ∨ ((s t).1 = (s t').1 ∧ (s t).2.val < (s t').2.val)) ∧
      InducedFromLeviSubmodule o (tn fun i => realStandardModule (γ i) (a i) (ε i)) = realStandardModule γ' (fun t => a (s t).1 (s t).2) fun t => ε (s t).1 (s t).2
def IndRed : Prop := AllK fun 𝕜 _ n => ∀ (β : SymplecticTransfer.Blocks n) (m : Fin β.r → ℕ) (o : ∀ i, Fin (m i) ≃o β.B i)
  (P : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)) (i₀ : Fin β.r), (∀ i, IsGK (P i)) → ∀ N < InducedFromLeviSubmodule o (tn P), IsGK N →
  ∃ N₀ < P i₀, IsGK N₀ ∧ ∀ Q : Submodule ℂ (GLFunction (m i₀) 𝕜), IsGK Q → HasNonzeroMapToQuotient N₀ (P i₀) Q →
    HasNonzeroMapToQuotient N (InducedFromLeviSubmodule o (tn P)) (InducedFromLeviSubmodule o (tn (Function.update P i₀ Q)))
def T5ROfInductionInStages : Prop := QuotientMapComposition → T4R → InductionInStages₂ → IndRed → T5R
end InducedModule
