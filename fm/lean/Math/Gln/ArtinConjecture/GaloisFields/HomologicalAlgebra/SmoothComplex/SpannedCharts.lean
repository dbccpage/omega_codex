import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.SmoothComplex.SubcomplexLifts
set_option autoImplicit false
noncomputable section
open Matrix NumberField ArtinSoluble.Z.K TensorProduct
open scoped ComplexOrder Real Classical
namespace ArtinGalois.SmoothComplexQuotients.SpannedCharts
open ArtinGalois.T ArtinGalois.SmoothComplexQuotients

section Defs
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [NumberField k] {n : Type} [Fintype n] [DecidableEq n] {X : CMTypeData k p}
  (W : Herm n X)

def CAt (Y : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) : Cx (O X) (AmbientModule₄ n X) where
  T d := Submodule.span _ {f | IsAt W Y Λ d f}
  B d := (C W Y).B d ⊓ Submodule.span _ {f | IsAt W Y Λ d f}
  δ := ambientCoboundary n X
end Defs

def SpannedCoversSpan : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X),
  (∃ Λ, IsLattice n Λ ∧ W.IsEven Λ) ∧ (∀ Λ, IsLattice n Λ → W.IsEven Λ → ∃ U, IsCover W Λ U) ∧
  ∀ (Y : Submodule k (n → k)) (d : ℕ) (f : AmbientModule₄ n X), (f ∈ (C W Y).T d ↔ ∃ Λ, IsAt W Y Λ d f) ∧ (f ∈ (C W Y).B d ↔ IsNull W Y d f) ∧
    ∀ Λ, IsLattice n Λ → W.IsEven Λ → (f ∈ (CAt W Y Λ).T d ↔ IsAt W Y Λ d f) ∧ (IsNull W Y d f → ∃ Λ', IsAt W Y Λ' d f) ∧
      (∀ U, IsCover W Λ U → IsAt W Y Λ d f → IsNull W Y d f → ∃ U', IsCover W Λ U' ∧ (∀ x, U x ⊆ U' x) ∧
        ∀ s : List (n → k), s.length = d + 1 → (∀ x ∈ s, x ∈ Y) → ∀ z ∈ inf X Y, z ∈ gen (s.flatMap U') → f s z = 0) ∧
      ∀ Λ', IsLattice n Λ' → Λ' ≤ Λ → IsAt W Y Λ d f → IsAt W Y Λ' d f

def SpannedComplexTorsionFree : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (Y : Submodule k (n → k)),
  (C W Y).Good ∧ (C W Y).HasTorsionFreeTerms ∧ (∀ Λ, IsLattice n Λ → W.IsEven Λ → (CAt W Y Λ).Good ∧ (CAt W Y Λ).HasTorsionFreeTerms) ∧
  (∀ Y' ≤ Y, (C W Y).IsHom (C W Y') LinearMap.id) ∧
  (∀ f ∈ (C W Y).T 0, ev n X f ∈ complexPadicIntegers X.ι) ∧ ∀ f ∈ (C W Y).B 0, ev n X f = 0

def SpannedExteriorProduct : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X)
  (n₁ : Type) [Fintype n₁] [DecidableEq n₁] (W₁ : Herm n₁ X) (n₂ : Type) [Fintype n₂] [DecidableEq n₂] (W₂ : Herm n₂ X) (P₁ : Matrix n₁ n k) (P₂ : Matrix n₂ n k)
  (Y₁ : Submodule k (n₁ → k)) (Y₂ : Submodule k (n₂ → k)), IsSum W W₁ W₂ P₁ P₂ → W.index = W₁.index + W₂.index ∧
  (C W₁ Y₁).IsMul (C W₂ Y₂) (C W (sumSub P₁ P₂ Y₁ Y₂)) (box P₁ P₂) ∧
  (∀ f g, ev n X (box P₁ P₂ 0 0 f g) = ev n₁ X f * ev n₂ X g) ∧
  (∀ x a b f g, rho W x (box P₁ P₂ a b f g) = box P₁ P₂ a b (rho W₁ (P₁ *ᵥ x) f) (rho W₂ (P₂ *ᵥ x) g)) ∧
  ∀ Λ₁ Λ₂, IsLattice n₁ Λ₁ → W₁.IsEven Λ₁ → IsLattice n₂ Λ₂ → W₂.IsEven Λ₂ →
    IsLattice n (sumLat P₁ P₂ Λ₁ Λ₂) ∧ W.IsEven (sumLat P₁ P₂ Λ₁ Λ₂) ∧
    (CAt W₁ Y₁ Λ₁).IsMul (CAt W₂ Y₂ Λ₂) (CAt W (sumSub P₁ P₂ Y₁ Y₂) (sumLat P₁ P₂ Λ₁ Λ₂)) (box P₁ P₂)

def CoverComputesComplexAtLevel : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (Y : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) (I : Type) (V : I → List (TChart n X)) (τ : (n → k) → I),
  IsLattice n Λ → W.IsEven Λ → IsCov Y Λ V → (∀ x ∈ Y, InTube (V (τ x)) x ∧ ∀ a ∈ Λ, a ∈ Y → τ (x + a) = τ x) →
  (Cv W Y {Λ} [] V).IsQuasiIso₂ (CAt W Y Λ) (reidx τ)

def Vanish : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X), (∀ Λ, IsLattice n Λ → W.IsEven Λ → (CAt W ⊤ Λ).OnlyIn W.index ∧ (CAt W ⊤ Λ).CohomologyTorsionFree W.index) ∧
  (C W ⊤).OnlyIn W.index ∧ (C W ⊤).CohomologyTorsionFree W.index

def Kunneth : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X)
  (n₁ : Type) [Fintype n₁] [DecidableEq n₁] (W₁ : Herm n₁ X) (n₂ : Type) [Fintype n₂] [DecidableEq n₂] (W₂ : Herm n₂ X) (P₁ : Matrix n₁ n k) (P₂ : Matrix n₂ n k)
  (Y₁ : Submodule k (n₁ → k)) (Y₂ : Submodule k (n₂ → k)) (Λ₁ : Submodule (𝓞 k) (n₁ → k)) (Λ₂ : Submodule (𝓞 k) (n₂ → k)),
  IsSum W W₁ W₂ P₁ P₂ → IsLattice n₁ Λ₁ → W₁.IsEven Λ₁ → IsLattice n₂ Λ₂ → W₂.IsEven Λ₂ →
  ((CAt W₁ Y₁ Λ₁).tens (CAt W₂ Y₂ Λ₂)).IsQuasiIso₂ (CAt W (sumSub P₁ P₂ Y₁ Y₂) (sumLat P₁ P₂ Λ₁ Λ₂)) (tot (box P₁ P₂))

def SpannedCharacterAcyclic : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n] (W : Herm n X) (𝕏 : Submodule k (n → k)) (Λ : Submodule (𝓞 k) (n → k)) (N : ℕ) (χ : (n → k) → O X), Isotropic W 𝕏 →
  IsLattice n Λ → W.IsEven Λ → ¬ p ∣ N → (∃ x ∈ 𝕏, N • x ∈ Λ ∧ χ x ≠ 1) → (∀ x, χ x ^ N = 1) → ∀ d,
  ((CAt W 𝕏 Λ).eig (fun x : {x // x ∈ 𝕏 ∧ N • x ∈ Λ} => rho W x) (fun x => χ x)).Z d ≤
    ((CAt W 𝕏 Λ).eig (fun x : {x // x ∈ 𝕏 ∧ N • x ∈ Λ} => rho W x) (fun x => χ x)).Bd d

def SpannedCoversSpanOfCover : Prop := T1_cover → SpannedCoversSpan
def SpannedTorsionFreeOfSpan : Prop := SpannedCoversSpan → SpannedComplexTorsionFree
def N_Rho : Prop := IntegersValuationRing → T1_rhoMul → T1_pairIm → SpannedCoversSpan → Rho
def SpannedPullbackOfCover : Prop := T1_cover → SpannedCoversSpan → PullC
def SpannedExteriorProductOfSpan : Prop := SpannedCoversSpan → SpannedExteriorProduct
def CoverComputesComplexAtLevelOfCover : Prop := T1_cover → SpannedCoversSpan → SpannedComplexTorsionFree → Indep → CoverComputesComplexAtLevel
def N_Vanish : Prop := T1_cover → T1_vanish → T1_rank → SpannedCoversSpan → SpannedComplexTorsionFree → CoverComputesComplexAtLevel → Vanish
def N_Bridge : Prop := T1_cover → SubquotientMapSpec → SpannedCoversSpan → SpannedComplexTorsionFree → FinCov → Indep → CoverComputesComplexAtLevel → Bridge
def N_BridgeAct : Prop := T1_cover → T1_rhoMul → T1_pairIm → T1_rhoZ → T1_geoZ → T1_moveChart → SubquotientMapSpec → IntegersValuationRing → SpannedCoversSpan → SpannedComplexTorsionFree →
  Rho → PullC → FinCov → Indep → CoverComputesComplexAtLevel → Bridge → BridgeAct
def N_Kunneth : Prop := T1_cover → IntegersValuationRing → SpannedCoversSpan → SpannedComplexTorsionFree → SpannedExteriorProduct → FinCov → ProdSec → Affine → Indep → CoverComputesComplexAtLevel → Kunneth
def SpannedCharacterAcyclicOfKunneth : Prop := IntegersValuationRing → AlgVan → SpannedCoversSpan → SpannedComplexTorsionFree → Rho → PullC → SpannedExteriorProduct → Kunneth → Const → SpannedCharacterAcyclic
def N_Triv : Prop := IntegersValuationRing → AlgVan → SpannedCoversSpan → SpannedComplexTorsionFree → Rho → PullC → SpannedExteriorProduct → Kunneth → SpannedCharacterAcyclic → Triv
def N_Avg : Prop := IntegersValuationRing → SpannedCoversSpan → Rho → Avg
def N_Exact : Prop := IntegersValuationRing → SpannedCoversSpan → SpannedComplexTorsionFree → Rho → Avg → Exact
def N_DFacts : Prop := SubquotientMapSpec → Fib → SpannedCoversSpan → SpannedComplexTorsionFree → Vanish → Triv → Exact → DFacts
def SpannedCovarianceOfPullback : Prop := SubquotientMapSpec → SpannedCoversSpan → PullC → DFacts → CoinvariantCovariance
def N_Coinv : Prop := SubquotientMapSpec → IntegersValuationRing → T1_heis → SpannedCoversSpan → Rho → PullC → Exact → Vanish → Bridge → BridgeAct → CoinvariantCovariance → Coinv
def SpannedProductOfExteriorProduct : Prop := SubquotientMulSpec → SpannedCoversSpan → SpannedComplexTorsionFree → Exact → SpannedExteriorProduct → CoinvariantProduct
def N_MulBij : Prop := SubquotientMapSpec → SubquotientMulSpec → IntegersValuationRing → AlgOne → T1_smooth → T1_heis → SpannedCoversSpan → SpannedComplexTorsionFree → Rho → SpannedExteriorProduct → Vanish → Kunneth →
  Bridge → BridgeAct → Coinv → CoinvariantProduct → MulBij
def N_RelExt : Prop := SubquotientMapSpec → SubquotientMulSpec → PullC → SpannedExteriorProduct → DFacts → CoinvariantCovariance → CoinvariantProduct → RelExt
def N_Theta0 : Prop := SubquotientMapSpec → IntegersValuationRing → AlgCoef → T1_moveChart → T1_geoZ → SpannedCoversSpan → SpannedComplexTorsionFree → PullC → FinCov → Indep → CoverComputesComplexAtLevel → Vanish →
  Bridge → BridgeAct → DFacts → CoinvariantCovariance → ListBase → RelExists → RelCob → Theta0

end ArtinGalois.SmoothComplexQuotients.SpannedCharts
