import Gln.AnabelianGeometry.ReciprocityLaw.ProofDefs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
open Filter Matrix CategoryTheory ProPGrothendieck.FW

def QuotientOfJacobian : Prop :=
  ∀ (K k : Type) [Field K] [NumberField K] [Field k] (τ : AlgebraicClosure K ≃+* k)
    (A : AbelianCuspForms.AbelianVariety K), A.Simple → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (T : AbelianCuspForms.Tate ℓ A),
    ∃ (J : AbelianCuspForms.AbelianVariety K) (U : AbelianCuspForms.Tate ℓ J)
      (q : Matrix (Fin T.N) (Fin U.N) ℚ_[ℓ]) (C : Fam k) (b : (Fin U.N → ℚ_[ℓ]) →+ C.T),
      Function.Surjective q.mulVec ∧ (∀ σ, q * (U.ρ σ).val = (T.ρ σ).val * q) ∧
      C.r = 1 ∧ Fam.Bs b ∧
      (∀ σ : GaloisGroup K, ∃ u, C.Ga (τ.symm.trans (σ.toRingEquiv.trans τ)) u ∧
        Fam.On b b u (U.ρ σ).val.toLin') ∧
      ∀ (f : J.X ⟶ J.X) (M : Matrix (Fin U.N) (Fin U.N) ℚ_[ℓ]), IsMonHom f →
        (∀ x, U.p (.ofAdd (M *ᵥ x)) = U.p (.ofAdd x) ≫ f) →
        ∃ (n : ℕ) (φ : C.T →+ C.T), n ≠ 0 ∧ Fam.Mx φ ∧ Fam.On b b φ ((n : ℚ_[ℓ]) • M.toLin')

def IsCorrespondenceTrace {k Γ : Type} [Field k] {ℓ : ℕ} [Fact ℓ.Prime] (g : Γ → RingAut k)
    (f : Γ → ℚ_[ℓ]) : Prop :=
  ∃ (C : Fam k) (w : ℕ) (b : (Fin w → ℚ_[ℓ]) →+ C.T) (φ : C.T →+ C.T)
    (N : Module.End ℚ_[ℓ] (Fin w → ℚ_[ℓ])), C.r = 1 ∧ Fam.Bs b ∧ Fam.Mx φ ∧ Fam.On b b φ N ∧
    ∀ γ, ∃ u M, C.Ga (g γ) u ∧ Fam.On b b u M ∧ Commute N M ∧ f γ = LinearMap.trace _ _ (N * M)

def RationalCombination : Prop :=
  ∀ (K k : Type) [Field K] [NumberField K] [Field k] (τ : AlgebraicClosure K ≃+* k) (ℓ N : ℕ)
    [Fact ℓ.Prime] (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]), IsAbelian ρ →
    ∃ f ∈ Submodule.span ℚ {f : GaloisGroup K → ℚ_[ℓ] |
        IsCorrespondenceTrace (fun σ : GaloisGroup K => τ.symm.trans (σ.toRingEquiv.trans τ)) f},
      ∀ᶠ v in cofinite, ∀ σ, IsFrobenius v σ → ∀ t : ℚ, (ρ σ).val.trace = t → f σ = t

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
