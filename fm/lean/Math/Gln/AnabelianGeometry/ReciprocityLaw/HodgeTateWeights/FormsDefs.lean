import Gln.AnabelianGeometry.ReciprocityLaw.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
open NumberField Filter Topology Matrix

def hodgeTateForms {K : Type} [Field K] [NumberField K] {ℓ N : ℕ} [Fact ℓ.Prime]
    (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]) (ι : AlgebraicClosure K →+* ℂ_[ℓ]) (w : ℕ) :
    Submodule ℂ_[ℓ] (Fin N → ℂ_[ℓ]) :=
  Submodule.span ℂ_[ℓ] {x | ∀ᶠ σ : GaloisGroup K in 𝓝 1, ∀ σ' : ℂ_[ℓ] ≃+* ℂ_[ℓ], Continuous σ' →
    (∀ y, σ' (ι y) = ι (σ y)) → x ᵥ* matrixOver ρ ℂ_[ℓ] σ =
      algebraMap ℚ_[ℓ] ℂ_[ℓ] (cyclotomicCharacter _ ℓ σ.toRingEquiv : ℤ_[ℓ]) ^ w • (σ' ∘ x)}

def FormsOfCurve : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → X.Model K →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (Y : X.Level) (V : Y.Layer ℓ) (ι : AlgebraicClosure Y.L →+* ℂ_[ℓ]),
      hodgeTateForms V.ρ ι 0 ⊔ hodgeTateForms V.ρ ι 1 = ⊤

def BothWeights : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ N : ℕ) [Fact ℓ.Prime]
    (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]) (ι : AlgebraicClosure K →+* ℂ_[ℓ]), N ≠ 0 →
    (∀ᶠ v : Place K in cofinite, ∃ P, IsWeilPolynomial v.asIdeal.absNorm P ∧
      FrobeniusPolynomial ρ v P) →
    hodgeTateForms ρ ι 0 ⊔ hodgeTateForms ρ ι 1 = ⊤ → HodgeTateZeroOne ρ ι

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
