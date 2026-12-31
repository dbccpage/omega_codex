import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.SmoothComplex.Defs
set_option autoImplicit false
noncomputable section
open Matrix NumberField ArtinSoluble.Z.K TensorProduct
open scoped ComplexOrder Real Classical
namespace ArtinGalois.SmoothComplexQuotients
open ArtinGalois.T

section Defs
variable {R : Type} [CommRing R] {A A' A'' : Type} [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup A''] [Module R A''] (C : Cx R A) (C' : Cx R A')

def Cx.HasTorsionFreeTerms : Prop := ∀ i (r : R), r ≠ 0 → ∀ x ∈ C.T i, r • x ∈ C.B i → x ∈ C.B i
def Cx.CohomologyTorsionFree (i : ℕ) : Prop := ∀ r : R, r ≠ 0 → ∀ x ∈ C.Z i, r • x ∈ C.Bd i → x ∈ C.Bd i

def Cx.tens : Cx R (ℕ × ℕ →₀ A ⊗[R] A') where
  T i := ⨆ (e : ℕ × ℕ) (_ : e.1 + e.2 = i), (Submodule.map₂ (TensorProduct.mk R A A') (C.T e.1) (C'.T e.2)).map (Finsupp.lsingle e)
  B i := ⨆ (e : ℕ × ℕ) (_ : e.1 + e.2 = i), (Submodule.map₂ (TensorProduct.mk R A A') (C.B e.1) (C'.T e.2) ⊔
    Submodule.map₂ (TensorProduct.mk R A A') (C.T e.1) (C'.B e.2)).map (Finsupp.lsingle e)
  δ := Finsupp.lsum ℕ fun e => Finsupp.lsingle (e.1 + 1, e.2) ∘ₗ C.δ.rTensor A' +
    (-1 : R) ^ e.1 • (Finsupp.lsingle (e.1, e.2 + 1) ∘ₗ C'.δ.lTensor A)

def tot (μ : ℕ → ℕ → A →ₗ[R] A' →ₗ[R] A'') : (ℕ × ℕ →₀ A ⊗[R] A') →ₗ[R] A'' :=
  Finsupp.lsum ℕ fun e => TensorProduct.lift (μ e.1 e.2)

def Cx.eig {I : Type} (ρ : I → A →ₗ[R] A) (χ : I → R) : Cx R A where
  T d := C.T d ⊓ ⨅ i, (C.B d).comap (ρ i - χ i • LinearMap.id)
  B := C.B
  δ := C.δ
end Defs

def SubquotientMapSpec : Prop := ∀ (R : Type) [CommRing R] (A A' : Type) [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] (φ : A →ₗ[R] A') (T B : Submodule R A) (T' B' : Submodule R A'),
  T ≤ T'.comap φ → B ⊓ T ≤ B'.comap φ → Subquotient₄.Induces φ (Subquotient₄.map φ T B T' B')

def SubquotientMulSpec : Prop := ∀ (R : Type) [CommRing R] (A A' : Type) [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] (A'' : Type) [AddCommGroup A''] [Module R A'']
  (μ : A →ₗ[R] A' →ₗ[R] A'') (T B : Submodule R A) (T' B' : Submodule R A') (T'' B'' : Submodule R A''),
  (∀ x ∈ T, ∀ y ∈ T', μ x y ∈ T'' ∧ ((x ∈ B ∨ y ∈ B') → μ x y ∈ B'')) → Subquotient₄.Induces₂ μ (Subquotient₄.mul μ T B T' B' T'' B'')

def Fib : Prop := ∀ (R : Type) [CommRing R] (A : Type) [AddCommGroup A] [Module R A] (C₁ C₂ C₃ : Cx R A),
  C₁.Good → C₂.Good → C₃.Good → C₁.δ = C₂.δ → C₃.δ = C₂.δ → C₁.IsHom C₂ LinearMap.id → C₃.IsQuasiIso₂ C₂ LinearMap.id →
  (∀ i, C₂.T i ≤ C₃.T i ⊔ C₂.B i) →
  (Cx.fib C₁ C₂ C₃).Good ∧ (Cx.fib C₁ C₂ C₃).IsQuasiIso₂ C₁ (LinearMap.fst R A A) ∧
    (Cx.fib C₁ C₂ C₃).IsHom C₃ (LinearMap.snd R A A) ∧ (C₁.HasTorsionFreeTerms → C₃.HasTorsionFreeTerms → (Cx.fib C₁ C₂ C₃).HasTorsionFreeTerms)

def IntegersValuationRing : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (X : CMTypeData k p), ValuationRing (O X) ∧ ¬ IsUnit ((p : ℕ) : O X) ∧ (∀ l : ℕ, ¬ p ∣ l → IsUnit (l : O X)) ∧
  ∀ z : ℂ, (∃ N : ℕ, 0 < N ∧ z ^ N = 1) → z ∈ complexPadicIntegers X.ι

def AlgVan : Prop := ∀ (R : Type) [CommRing R] (A A' : Type) [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] [IsDomain R] [ValuationRing R] [Module.IsTorsionFree R A] [Module.IsTorsionFree R A']
  (C : Cx R A) (C' : Cx R A'), C.Good → C'.Good → C.HasTorsionFreeTerms → C'.HasTorsionFreeTerms → (C.tens C').Good ∧ (C.tens C').HasTorsionFreeTerms ∧
  ∀ i i' m, (∀ a < i, C.Z a ≤ C.Bd a) → (∀ b < i', C'.Z b ≤ C'.Bd b) → (m + 1 < i + i' ∨ (m + 1 = i + i' ∧ C.CohomologyTorsionFree i)) →
    (C.tens C').Z m ≤ (C.tens C').Bd m

def AlgOne : Prop := ∀ (R : Type) [CommRing R] (A A' : Type) [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] [IsDomain R] [ValuationRing R] [Module.IsTorsionFree R A] [Module.IsTorsionFree R A']
  (A'' : Type) [AddCommGroup A''] [Module R A''] (C : Cx R A) (C' : Cx R A') (C'' : Cx R A'')
  (μ : ℕ → ℕ → A →ₗ[R] A' →ₗ[R] A'') (j j' : ℕ), C.Good → C'.Good → C''.Good → C.HasTorsionFreeTerms → C'.HasTorsionFreeTerms → C.OnlyIn j → C'.OnlyIn j' →
  C.CohomologyTorsionFree j → (C.tens C').IsQuasiIso₂ C'' (tot μ) →
  C''.OnlyIn (j + j') ∧ Function.Bijective (TensorProduct.lift (C.hmul C' C'' μ j j'))

def AlgCoef : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [ValuationRing R] (A M : Type) [AddCommGroup A] [Module R A]
  [AddCommGroup M] [Module R M] (C : Cx R A) (j : ℕ), C.Good → C.HasTorsionFreeTerms → C.OnlyIn j → C.CohomologyTorsionFree j →
  (0 < j → Function.Injective ((C.d 0).rTensor M)) ∧
  (∀ b, b + 1 < j → Function.Exact ((C.d b).rTensor M) ((C.d (b + 1)).rTensor M)) ∧
  Function.Injective ((Subquotient₄.map LinearMap.id (C.Z j) (C.B j) (C.T j) (C.B j)).rTensor M) ∧
  Function.Surjective ((Subquotient₄.map LinearMap.id (C.Z j) (C.B j) (C.Z j) (C.Bd j)).rTensor M) ∧
  (∀ b, b + 1 = j → Function.Exact ((Subquotient₄.map C.δ (C.T b) (C.B b) (C.Z j) (C.B j)).rTensor M)
    ((Subquotient₄.map LinearMap.id (C.Z j) (C.B j) (C.Z j) (C.Bd j)).rTensor M) ∧
    ∀ b', b' + 1 = b → Function.Exact ((Subquotient₄.map C.δ (C.T b') (C.B b') (C.T b) (C.B b)).rTensor M)
      ((Subquotient₄.map C.δ (C.T b) (C.B b) (C.Z j) (C.B j)).rTensor M)) ∧
  (j = 0 → Function.Injective ((Subquotient₄.map LinearMap.id (C.Z j) (C.B j) (C.Z j) (C.Bd j)).rTensor M))

def N_Fib : Prop := SubquotientMapSpec → Fib
def N_AlgOne : Prop := SubquotientMapSpec → SubquotientMulSpec → AlgVan → AlgOne
def N_AlgCoef : Prop := SubquotientMapSpec → AlgCoef

end ArtinGalois.SmoothComplexQuotients
