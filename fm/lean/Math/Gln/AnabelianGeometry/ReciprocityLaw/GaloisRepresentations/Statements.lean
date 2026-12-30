import Gln.AnabelianGeometry.ReciprocityLaw.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Statement
import Gln.Results.Clauses.IntegralRepresentations.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
open NumberField Filter Topology Matrix Polynomial

section
variable {K : Type} [Field K] [NumberField K] {ℓ N : ℕ} [Fact ℓ.Prime]

def extend (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]) : AbelianCuspForms.Rep K ℓ N where
  toMonoidHom := (GeneralLinearGroup.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).comp ρ.toMonoidHom
  continuous_toFun :=
    (Continuous.units_map _ (continuous_id.matrix_map (continuous_algebraMap _ _))).comp ρ.continuous

@[simp] theorem extend_apply (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]) (σ : GaloisGroup K) :
    (extend ρ σ).val = matrixOver ρ _ σ := rfl

def IsAbelianRep (t : AbelianCuspForms.Rep K ℓ N) : Prop :=
  ∃ (r : ℕ) (P : Fin r → AbelianCuspForms.Pair K (PadicAlgCl ℓ)) (n d : Fin r → ℕ)
    (s : ∀ i, AbelianCuspForms.Rep K ℓ (n i)), (∀ i, AbelianCuspForms.Constituent (P i).A (P i).φ (d i) (s i)) ∧
    ∀ σ, (t σ).val.charpoly = ∏ i, (s i σ).val.charpoly

def IsSubquotient {n : ℕ} (s : AbelianCuspForms.Rep K ℓ n) (t : AbelianCuspForms.Rep K ℓ N) : Prop :=
  ∃ (V : Submodule (PadicAlgCl ℓ) (Fin N → PadicAlgCl ℓ))
    (π : (Fin N → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] (Fin n → PadicAlgCl ℓ)),
    AbelianCuspForms.Stable t V ∧ V.map π = ⊤ ∧ ∀ σ, ∀ x ∈ V, π ((t σ).val *ᵥ x) = (s σ).val *ᵥ π x

end

def JordanHolder : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ N : ℕ) [Fact ℓ.Prime] (t : AbelianCuspForms.Rep K ℓ N),
    ∃ (r : ℕ) (n : Fin r → ℕ) (s : ∀ i, AbelianCuspForms.Rep K ℓ (n i)),
      (∀ i, AbelianCuspForms.Irreducible (s i) ∧ IsSubquotient (s i) t) ∧
      ∀ σ, (t σ).val.charpoly = ∏ i, (s i σ).val.charpoly

def AbelianSubquotient : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ n N : ℕ) [Fact ℓ.Prime] (s : AbelianCuspForms.Rep K ℓ n)
    (t : AbelianCuspForms.Rep K ℓ N), IsSubquotient s t → IsAbelianRep t → IsAbelianRep s

def AbelianProduct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ N r : ℕ) [Fact ℓ.Prime] (t : AbelianCuspForms.Rep K ℓ N)
    (n : Fin r → ℕ) (s : ∀ i, AbelianCuspForms.Rep K ℓ (n i)), (∀ i, IsAbelianRep (s i)) →
    (∀ σ, (t σ).val.charpoly = ∏ i, (s i σ).val.charpoly) → IsAbelianRep t

def AbelianIffWeil : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ N : ℕ) [Fact ℓ.Prime] (t : AbelianCuspForms.Rep K ℓ N),
    (IsAbelianRep t ↔ ∃ t' : AbelianCuspForms.Rep K ℓ N, AbelianCuspForms.Semisimple t' ∧
      (∀ σ, (t' σ).val.charpoly = (t σ).val.charpoly) ∧ AbelianCuspForms.WeilOfWeightOne t') ∧
    (AbelianCuspForms.WeilOfWeightOne t → IsAbelianRep t)

def TameRelation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : Place K) (τ : GaloisGroup K), IsInertia v τ →
    ∃ φ, IsFrobenius v φ ∧ IsInertia v (φ * τ * φ⁻¹ * (τ ^ v.asIdeal.absNorm)⁻¹) ∧
      Tendsto (fun k : ℕ => (φ * τ * φ⁻¹ * (τ ^ v.asIdeal.absNorm)⁻¹) ^ v.asIdeal.absNorm ^ k)
        atTop (𝓝 1)

def FormsOfAbelian : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ N : ℕ) [Fact ℓ.Prime]
    (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]) (ι : PadicAlgCl ℓ ≃+* ℂ), IsAbelianRep (extend ρ) →
    ∃ (r : ℕ) (π : Fin r → AbelianCuspForms.WeightForm K), MatchesForms ρ ι π

def AbelianOfForms : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ N r : ℕ) [Fact ℓ.Prime]
    (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]) (ι : PadicAlgCl ℓ ≃+* ℂ)
    (π : Fin r → AbelianCuspForms.WeightForm K) (S : Set (Place K)), S.HasDirichletDensity 1 →
    (∀ᶠ v in cofinite, v ∈ S → ∀ σ, IsFrobenius v σ →
      (matrixOver ρ _ σ).charpoly.map ι.toRingHom = AbelianCuspForms.polynomial (∑ i, (π i).α) 1 v) →
    IsAbelianRep (extend ρ)

def AbelianDescent : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (ℓ N : ℕ) [Fact ℓ.Prime]
    (e : AlgebraicClosure L ≃+* AlgebraicClosure K) (f : GaloisGroup L →ₜ* GaloisGroup K)
    (t : AbelianCuspForms.Rep K ℓ N), (∀ σ x, f σ (e x) = e (σ x)) → IsAbelianRep (t.comp f) → IsAbelianRep t

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
