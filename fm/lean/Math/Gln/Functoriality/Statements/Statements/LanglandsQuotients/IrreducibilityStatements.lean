import Gln.Functoriality.Statements.Statements.LanglandsQuotients.UnitaryConstituents
open NumberField Matrix Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open AutomorphicRepresentation (prods)
open AutomorphicRepComparison (Fa IsIrreducibleAdelicSubquotient InducedModuleAdmissible HasDeterminantExponent IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK Pl)
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn E)
section defs
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def HasUniqueMaximalSubmodule (P : Submodule ℂ (GLFunction n 𝕜)) : Prop := ∃ R < P, IsGK R ∧ ∀ N < P, IsGK N → N ≤ R
def Simp (P : Submodule ℂ (GLFunction n 𝕜)) : Prop := P ≠ ⊥ ∧ ∀ N ≤ P, IsGK N → N = ⊥ ∨ N = P
def IsSimpleUnderOperators {X : Type} [AddCommGroup X] [Module ℂ X] (V : Submodule ℂ X) (𝒪 : Set (X →ₗ[ℂ] X)) : Prop :=
  V ≠ ⊥ ∧ (∀ a ∈ 𝒪, ∀ x ∈ V, a x ∈ V) ∧ (∀ U ≤ V, (∀ a ∈ 𝒪, ∀ x ∈ U, a x ∈ U) → U = ⊥ ∨ U = V) ∧
  ∀ T : X →ₗ[ℂ] X, (∀ x ∈ V, T x ∈ V ∧ ∀ a ∈ 𝒪, T (a x) = a (T x)) → ∃ c : ℂ, ∀ x ∈ V, T x = c • x
def inVar {r : ℕ} {H : Fin r → Type} (i : Fin r) (a : (H i → ℂ) →ₗ[ℂ] (H i → ℂ)) : ((∀ i, H i) → ℂ) →ₗ[ℂ] ((∀ i, H i) → ℂ) :=
  LinearMap.pi fun l => LinearMap.proj (l i) ∘ₗ a ∘ₗ LinearMap.funLeft ℂ ℂ (Function.update l i)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} (π : ∀ i, Cusp K (Fin (m i)))
def inducedVanishingOn (C : Subgroup (GK K (∑ i, m i))) : Submodule ℂ (Fa K (∑ i, m i)) :=
  globalInducedModule π ⊓ ⨅ k ∈ C, LinearMap.ker (slc ∘ₗ LinearMap.funLeft ℂ ℂ (· * k))
def CompactSubgroupAwayFrom (K : Type) [Field K] [NumberField K] (n : ℕ) (S : Finset (Pl K)) : Subgroup (GK K n) :=
  StandardMaximalCompactAdelic K n ⊓ (MonoidHom.fst _ _).ker ⊓ ⨅ v ∈ S, (finitePlaceProjection v).ker
def fixedAwayFrom (V : Submodule ℂ (Fa K n)) (S : Finset (Pl K)) : Submodule ℂ (Fa K n) :=
  V ⊓ ⨅ k ∈ CompactSubgroupAwayFrom K n S, LinearMap.ker (LinearMap.funLeft ℂ ℂ (· * k) - LinearMap.id)
def operatorsAtInfinityAndS (V : Submodule ℂ (Fa K n)) (S : Finset (Pl K)) : Set (Fa K n →ₗ[ℂ] Fa K n) :=
  {a | (∃ v ∈ S, ∃ g, ∀ φ, a φ = rt (finitePlaceEmbeddingGL v g) φ) ∨ (∃ k ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n, ∀ φ, a φ = rt ((k, 1) : GK K n) φ) ∨
    (∃ w X, ∀ φ ∈ V, a φ = lieDerivativeAlong (jR w) X φ) ∨ ∃ w X, ∀ φ ∈ V, a φ = lieDerivativeAlong (jC w) X φ}
end defs
def AbstractSimpleModuleCriterion : Prop := ∀ (A L Y : Type) [Ring A] [Algebra ℂ A] [AddCommGroup L] [Module ℂ L] [Module A L] [IsScalarTower ℂ A L]
  [AddCommGroup Y] [Module ℂ Y] [Module A Y] [IsScalarTower ℂ A Y] [IsSimpleModule A L]
  (ZL : Submodule ℂ L) (Z : Submodule ℂ Y) (B 𝒦 : Set A) (𝓗 : Set (L →ₗ[A] Y)),
  (∀ T : L →ₗ[A] L, ∃ c : ℂ, ∀ x, T x = c • x) → (⨆ α ∈ 𝓗, LinearMap.range α) = ⊤ → (∀ α ∈ 𝓗, ∀ x ∈ ZL, α x ∈ Z) →
  (∀ b ∈ B, (∀ x ∈ ZL, b • x ∈ ZL) ∧ ∀ y ∈ Z, b • y ∈ Z) →
  (∀ U : Submodule ℂ L, ZL ≤ U → (∀ b ∈ B, ∀ x ∈ U, b • x ∈ U) → U = ZL ∨ U = ⊤) →
  (∀ T : L →ₗ[ℂ] L, (∀ x ∈ ZL, T x ∈ ZL) → (∀ b ∈ B, ∀ x, T (b • x) - b • T x ∈ ZL) → ∃ c : ℂ, ∀ x, T x - c • x ∈ ZL) →
  (∀ W : Submodule A Y, (∀ y ∈ W, y ∈ Z) → W = ⊥) → (∀ x : L, (∀ k ∈ 𝒦, k • x ∈ ZL) → x = 0) →
  ∀ (V : Submodule A Y) (f : Y), (∀ k ∈ 𝒦, k • f ∈ V.restrictScalars ℂ ⊔ Z) → f ∈ V
def TensorProductSimple : Prop := ∀ (r : ℕ) (H : Fin r → Type) (V : ∀ i, Submodule ℂ (H i → ℂ)) (𝒪 : ∀ i, Set ((H i → ℂ) →ₗ[ℂ] (H i → ℂ))),
  (∀ i, IsSimpleUnderOperators (V i) (𝒪 i)) → IsSimpleUnderOperators (prods fun i => (V i : Set (H i → ℂ))) {b | ∃ i, ∃ a ∈ 𝒪 i, b = inVar i a}
def ComplexUniqueMaximalSubmodule : Prop := ∀ (n : ℕ) (a : Fin n → ℤ × ℂ), (∀ i j, i < j → (a j).2.re < (a i).2.re + 1) →
  HasUniqueMaximalSubmodule (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2)
def RealUniqueMaximalSubmodule (n : ℕ) (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Prop := ∀ (β : SymplecticTransfer.Blocks n) a ε, Card β a → Finset.univ.val.map a = φ →
  HasUniqueMaximalSubmodule (realStandardModule β a ε)
def ArchimedeanLocalData {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i)))
    {𝕜 : Type} [RCLike 𝕜] (J : ∀ n, GLn n 𝕜 →* GK K n) (M : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)) : Prop :=
  (∀ i, IsIrreducibleAdmissibleLieKModule (M i) ∧ Maps (J _) (M i) (π i).1) ∧ ∃ (χ : Fin (∑ i, m i) → 𝕜 → ℂ) (P : _) (Φ : _), P ≤ PrincipalSeriesSubmodule₂ χ ∧ IsGK P ∧ HasUniqueMaximalSubmodule P ∧
    IsGKModuleMap (.id _) P (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M)) Φ ∧
    ∀ y ∈ InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M), ∃ f ∈ P, Φ f = y
def ArchimedeanLocalDataOfUniqueMaximal : Prop := ForAllCuspidalTuples fun K _ _ r m h π => ∀ x : ℝ, (∀ i, HasDeterminantExponent (π i) x) → (∀ w : RP K, RealUniqueMaximalSubmodule (∑ i, m i) (∑ i, (π i).parR w)) →
  AtInfinitePlacesWithProjection fun 𝕜 _ J R => ∃ M, ArchimedeanLocalData h π J M
def LocalUniqueMaximalImplication : Prop := InductionInStages₂ → ComplexUniqueMaximalSubmodule → ArchimedeanLocalDataOfUniqueMaximal
def ArchimedeanInducedSpanning : Prop := ForAllCuspidalTuples fun K _ _ r m h π => AtInfinitePlacesWithProjection fun 𝕜 _ J R => ∀ P : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜),
  (∀ i, IsGK (P i) ∧ Maps (J _) (P i) (π i).1) → globalInducedModule π ≤ Submodule.span ℂ {φ | ∃ T,
    IsArchimedeanModuleMap (J _) (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) P)) (globalInducedModule π) T ∧
    (∀ F ∈ InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) P), E (β := blks h) (blockOrderIso h) F = 0 →
      ∀ k ∈ StandardMaximalCompactAdelic K _, R _ k = 1 → slc (rt k (T F)) = 0) ∧ φ ∈ (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) P)).map T}
def ArchimedeanInducedSimple : Prop := ForAllCuspidalTuples fun K _ _ r m h π => ∀ x : ℝ, (∀ i, HasDeterminantExponent (π i) x) → globalInducedModule π ≠ ⊥ → AtInfinitePlacesWithProjection fun 𝕜 _ J R => ∀ M, ArchimedeanLocalData h π J M →
  Simp (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M))
def AsSa : Prop := TensorProductSimple → ArchimedeanInducedSpanning → Form → ArchimedeanInducedSimple
def ArchimedeanIrreducibilityStep₂ : Prop := ForAllCuspidalTuples fun K _ _ r m h π => AtInfinitePlacesWithProjection fun 𝕜 _ J R => ∀ M, ArchimedeanLocalData h π J M →
  Simp (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) M)) → ∀ C ≤ StandardMaximalCompactAdelic K (∑ i, m i), (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin (∑ i, m i)), J _ k ∈ C) →
  ∀ V ≤ globalInducedModule π, IsAdelicLieCompactSubmodule V → ∀ f ∈ globalInducedModule π, (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin (∑ i, m i)), rt (J _ k) f ∈ V ⊔ inducedVanishingOn π (C ⊓ (R _).ker)) → f ∈ V ⊔ inducedVanishingOn π C
def ArchimedeanStepImplication : Prop := AbstractSimpleModuleCriterion → TensorProductSimple → ArchimedeanInducedSpanning → ArchimedeanIrreducibilityStep₂
def FinitePlaceIrreducibilityStep : Prop := ForAllCuspidalTuples fun K _ _ r m h π => ∀ v, IrrFn (localInducedModule π h v) → ∀ C ≤ StandardMaximalCompactAdelic K (∑ i, m i),
  (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (∑ i, m i)), finitePlaceEmbeddingGL v k ∈ C) → ∀ V ≤ globalInducedModule π, IsAdelicLieCompactSubmodule V → ∀ f ∈ globalInducedModule π,
  (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (∑ i, m i)), rt (finitePlaceEmbeddingGL v k) f ∈ V ⊔ inducedVanishingOn π (C ⊓ (finitePlaceProjection v).ker)) → f ∈ V ⊔ inducedVanishingOn π C
def FiniteStepImplication : Prop := AbstractSimpleModuleCriterion → FinitePlaceIrreducibilityStep
def SphericalOutsideVectors : Prop := AutomorphicRepComparison.All fun K _ _ n => ∀ (π : Cusp K (Fin n)) (S : Finset (Pl K)), (∀ v ∉ S, (π.loc v).Sph) →
  fixedAwayFrom (AutomorphicRepComparison.fin π) S ≠ ⊥ → IsSimpleUnderOperators (fixedAwayFrom (AutomorphicRepComparison.fin π) S) (operatorsAtInfinityAndS (AutomorphicRepComparison.fin π) S)
def UnitaryInducedIrreducible : Prop := SupercuspidalCorrespondenceExists → ForAllCuspidalTuples fun K _ _ r m h π => ∀ x : ℝ, (∀ i, HasDeterminantExponent (π i) x) →
  (∀ w : RP K, RealUniqueMaximalSubmodule (∑ i, m i) (∑ i, (π i).parR w)) → IsIrreducibleAdelicSubquotient ⊥ (globalInducedModule π)
def InducedIrreducibleImplication : Prop := AutomorphicRepComparison.A2I → TensorProductSimple → ArchimedeanLocalDataOfUniqueMaximal → ArchimedeanInducedSimple → ArchimedeanIrreducibilityStep₂ → FinitePlaceIrreducibilityStep → SphericalOutsideVectors → UnitaryInducedIrreducible
end InducedModule
