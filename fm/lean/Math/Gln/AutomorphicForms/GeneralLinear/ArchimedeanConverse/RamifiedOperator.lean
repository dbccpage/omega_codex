import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FactorisableVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

structure CompactSubgroupCharacter (S : Finset (Pl k)) (u₀ : Pl k) (δ ϖ₀ : (u₀.adicCompletion k)ˣ) (M : (Ad k)ˣ) (X : Subgroup (G k m)) (χ : G k m → ℂ) (M₁ : (Ad k)ˣ) : Prop where
  on : ∀ x ∈ X, IsTrivialOffPlaces S x
  cpt : IsCompact (X : Set (G k m))
  mul : ∀ x ∈ X, ∀ y ∈ X, χ (x * y) = χ x * χ y
  abs : ∀ x ∈ X, ‖χ x‖ = 1
  md : IsModulus₂ S M₁ ∧ ∀ v, ‖pv v M₁.val‖ ≤ ‖pv v M.val‖
  lev : ∀ y, Near S 0 M₁ y → y ∈ X ∧ χ y = 1
  uni : ∀ y ∈ X, Uni y → χ y = psi (sup 0 y)
  ps1 : ∀ z : Ad k, pinf z = 0 → (∀ v, ‖pv v z‖ ≤ ‖pv v M₁.val‖) → (∀ v ∉ S, pv v z = 0) → psi z = 1
  inj : ∀ e x, InJ u₀ δ e x → finitePlaceEmbedding u₀ x ∈ X ∧ (x.val.det = 1 → χ (finitePlaceEmbedding u₀ x) = chi u₀ δ ϖ₀ e x)
  par : ∀ u ∈ S, ∀ i, 0 < i → i ≤ m → ∃ (t : (u.adicCompletion k)ˣ) (c : ℂ), c ≠ 1 ∧ ‖t.val - 1‖ ≤ ‖pv u M.val‖ ∧ ‖t.val - 1‖ < 1 ∧
    ∀ o ∈ KO u m, finitePlaceEmbedding u (o⁻¹ * blockScalarDiagonal i t * o) ∈ X ∧ χ (finitePlaceEmbedding u (o⁻¹ * blockScalarDiagonal i t * o)) = c
def IsCut (S : Finset (Pl k)) (M₁ : (Ad k)ˣ) (μc : G k (m + 1) →₀ ℂ) (M' : (Ad k)ˣ) (U : Set (G k (m + 1))) : Prop :=
  IsModulus₂ S M' ∧ (∀ y ∈ μc.support, IsTrivialOffPlaces S y ∧ Uni y) ∧ (∀ η ∈ U, Near S 0 M₁ η) ∧
   (∀ η, Near S 0 M' η → IsUnipotentFromRow m η → ∃ b, ∃ η' ∈ U, IsUnipotentFromRow 0 b ∧ Near S 0 M₁ b ∧ η = b * η') ∧ ∀ Λ : G k (m + 1) → ℂ, Lev S M₁ Λ → Lev S M' (act μc Λ) ∧
   ∀ g x, IsTrivialOffPlaces S g → IsUnipotentFromRow m g → Ofs S x → (∀ p, 0 < p → p ≤ m → IsPartialWhittakerType 1 S p Λ → act μc Λ (g * x) = 0) ∧ (IsPartialWhittakerType 1 S 0 Λ →
    (∀ b, ∀ η ∈ U, IsUnipotentFromRow 0 b → g = b * η → act μc Λ (g * x) = Λ (b * x)) ∧ ((∀ b, ∀ η ∈ U, IsUnipotentFromRow 0 b → g ≠ b * η) → act μc Λ (g * x) = 0))
def IsMean (S : Finset (Pl k)) (X : Subgroup (G k m)) (χ : G k m → ℂ) (μX : G k (m + 1) →₀ ℂ) (M' : (Ad k)ˣ) : Prop :=
  (∀ y ∈ μX.support, ∃ x ∈ X, y = uh x ∧ μX y = conj (χ x)) ∧ 1 ∈ μX.support ∧ ∀ F : G k (m + 1) → ℂ, Lev S M' F → ∀ x ∈ X, ∀ g, act μX F (g * uh x) = χ x * act μX F g

def UnipotentTranslateCombinationExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) (u₀ : Pl k) (M : (Ad k)ˣ), u₀ ∈ S → IsModulus₂ (S.erase u₀ : Finset (Pl k)) M →
  ∃ (μ₀ : G k (m + 1) →₀ ℂ) (M' : (Ad k)ˣ), (∀ y ∈ μ₀.support, IsTrivialOffPlaces {u₀} y ∧ Uni y) ∧ IsModulus₂ S M' ∧ (∀ v, ‖pv v M'.val‖ ≤ ‖pv v M.val‖) ∧ (∀ Λ : G k (m + 1) → ℂ, Lev S M Λ → Lev S M' (act μ₀ Λ)) ∧
  (∀ Λ : G k (m + 1) → ℂ, IsPartialWhittakerType 1 S 0 Λ → Lev S M Λ → Λ 1 ≠ 0 → act μ₀ Λ 1 ≠ 0) ∧
  ∀ Θ : G k (m + 1) → ℂ, Continuous Θ → IsInvariantRationalUnipotentFromRow (m + 1) Θ → Lev Set.univ M Θ → ∀ ν : G k (m + 1) →₀ ℂ, (∀ y ∈ ν.support, IsUnipotentFromRow m (gv u₀ y)) → ColumnMeansVanishOn 1 {g | IsUnipotentFromRow m (gv u₀ g)} (act ν (act μ₀ Θ))
def RamifiedGroupAndCharacterExist : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) (u₀ : Pl k) (M : (Ad k)ˣ), 2 ≤ m → u₀ ∈ S → IsUnramifiedCharacterOff (1 : k) (S.erase u₀ : Finset (Pl k)) → IsModulus₂ S M →
  ∃ (δ ϖ₀ : (u₀.adicCompletion k)ˣ) (X : Subgroup (G k m)) (χ : G k m → ℂ) (M₁ : (Ad k)ˣ), HasAddCharConductorMaximalIdeal u₀ δ ∧ Unif u₀ ϖ₀ ∧ ‖δ.val‖ * ‖ϖ₀.val‖ = 1 ∧ CompactSubgroupCharacter S u₀ δ ϖ₀ M X χ M₁
def RamifiedMeanExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) (u₀ : Pl k) δ ϖ₀ (M : (Ad k)ˣ) X χ M₁ μc M' U, CompactSubgroupCharacter (m := m) S u₀ δ ϖ₀ M X χ M₁ → IsCut (m := m) S M₁ μc M' U →
  ∃ μX, IsMean S X χ μX M'
def RamifiedOperatorDirectSide : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) (u₀ : Pl k) δ ϖ₀ (M : (Ad k)ˣ) X χ M₁ μc M' U μX, u₀ ∈ S → CompactSubgroupCharacter (m := m) S u₀ δ ϖ₀ M X χ M₁ → IsCut S M₁ μc M' U →
  IsMean S X χ μX M' → ∀ Λ : G k (m + 1) → ℂ, IsPartialWhittakerType 1 S 0 Λ → Lev S M Λ → IsWhittakerTypeWeight S 1 (fun h => act μX (act μc Λ) (uh (EisensteinSums.cS S h))) ∧ (Λ 1 ≠ 0 → act μX (act μc Λ) 1 ≠ 0)
def RamifiedOperatorDualSide : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) (u₀ : Pl k) δ ϖ₀ (M : (Ad k)ˣ) X χ M₁ μc M' U μX, u₀ ∈ S → CompactSubgroupCharacter (m := m) S u₀ δ ϖ₀ M X χ M₁ → IsCut S M₁ μc M' U →
  IsMean S X χ μX M' → ∀ Λ : G k (m + 1) → ℂ, IsPartialWhittakerType 1 S 0 Λ → Lev S M Λ → IsWhittakerTypeWeight S (-1) (fun h => act μX (act μc Λ) (wl (m + 1) * transposeInverse₃ (uh (EisensteinSums.cS S h))))
def St_muZd : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) (u₀ : Pl k) δ ϖ₀ (M : (Ad k)ˣ) X χ M₁ μX M', u₀ ∈ S → CompactSubgroupCharacter (m := m) S u₀ δ ϖ₀ M X χ M₁ →
  IsMean S X χ μX M' → ∀ Θ : G k (m + 1) → ℂ, Continuous Θ → IsInvariantRationalUnipotentFromRow (m + 1) Θ → Lev Set.univ M Θ → ∀ ν : G k (m + 1) →₀ ℂ, Lev S M' (act ν Θ) → ColumnMeansVanishOn 1 {g | IsUnipotentFromRow m (gv u₀ g)} (act μX (act ν Θ) ∘ transposeInverse₃)

end GeneralLinearForms.ArchimedeanConverse
