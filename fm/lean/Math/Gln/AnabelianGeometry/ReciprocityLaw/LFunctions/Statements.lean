import Gln.AnabelianGeometry.ReciprocityLaw.EulerProducts
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
open NumberField Filter

section
open Polynomial
variable {K : Type} [Field K] [NumberField K] {ℓ N : ℕ} [Fact ℓ.Prime]
  (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ])

def HasCyclotomicPart : Prop :=
  ∃ (U : OpenSubgroup (GaloisGroup K)) (a b r : ℕ) (n : Fin r → ℕ)
    (t : ∀ i, AbelianCuspForms.Rep K ℓ (n i)), 0 < b ∧ (∀ i, Galois.IsAbelianRep (t i)) ∧
    ∀ σ ∈ U, (matrixOver ρ (PadicAlgCl ℓ) σ).charpoly = (X - 1) ^ a *
      (X - C (algebraMap ℚ_[ℓ] _ (cyclotomicCharacter _ ℓ σ.toRingEquiv : ℤ_[ℓ]))) ^ b *
        ∏ i, (t i σ).val.charpoly

def HasZetaFactor (ι : PadicAlgCl ℓ ≃+* ℂ) : Prop :=
  ∃ b, 0 < b ∧ ∀ᶠ v : Place K in cofinite, ∀ σ, IsFrobenius v σ → ∃ Z : Multiset ℂ,
    ((matrixOver ρ _ σ).charpoly.map ι.toRingHom).roots =
      Multiset.replicate b (v.asIdeal.absNorm : ℂ) + Z ∧ ∀ z ∈ Z, ‖z‖ ≤ √(v.asIdeal.absNorm : ℝ)

end

def AbelianOrCyclotomic : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime], X.IsHyperbolic →
    X.IsAdmissible p → ∀ R : OpenSubgroup X.E, ∃ (Y : X.Level) (V : Y.Layer p),
      Y.R ≤ R ∧ (IsAbelian V.ρ ∨ HasCyclotomicPart V.ρ)

def ZetaFactorOfCyclotomic : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime], X.IsHyperbolic →
    ∀ (Y : X.Level) (V : Y.Layer p) ι, HasCyclotomicPart V.ρ →
      ∃ (Y' : X.Level) (V' : Y'.Layer p), HasZetaFactor V'.ρ ι

def PoleOfZetaFactor : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ N : ℕ) [Fact ℓ.Prime]
    (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]) ι, HasZetaFactor ρ ι → ¬ HasNoPoleAtTwo ρ ι

def AbelianOfNoPole : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime] ι,
    X.IsHyperbolic → X.IsAdmissible p → (∀ (Y : X.Level) (V : Y.Layer p), HasNoPoleAtTwo V.ρ ι) →
    X.Abelian p

theorem abelianOfNoPole_of (basis : Step.AbelianOfBasis) (either : AbelianOrCyclotomic)
    (zeta : ZetaFactorOfCyclotomic) (pole : PoleOfZetaFactor) : AbelianOfNoPole := by
  intro K _ _ X p _ ι hX hp h
  refine basis K X p hX fun R => ?_
  obtain ⟨Y, V, hR, hV⟩ := either K X p hX hp R
  refine ⟨Y, V, hR, hV.resolve_right fun hV => ?_⟩
  obtain ⟨Y', V', hV'⟩ := zeta K X p hX Y V ι hV
  exact pole _ _ _ _ ι hV' (h Y' V')

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
