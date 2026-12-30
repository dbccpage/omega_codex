import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Words.Words

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
open NumberField IsDedekindDomain IsLocalRing Filter Matrix Polynomial

def ActsAsPower {κ : Type} [Field κ] (O : ValuationSubring κ) (q : ℕ) (g : κ → κ) : Prop :=
  ∀ x ∈ O, O.valuation (g x - x ^ q) < 1

section
variable (K κ : Type) {F : Type} [Field K] [Field κ] [Field F] [Algebra K κ] [Algebra κ F]
  (J : Finset F)

variable {K κ} in
def Lifts (σ : κ ≃ₐ[K] κ) (t : RingAut F) : Prop :=
  (∀ c, t (algebraMap κ F c) = algebraMap κ F (σ c)) ∧ ∀ z ∈ J, t z = z

structure IsForm : Prop where
  fn : ProPGrothendieck.FW.Fn κ F
  adjoin : IntermediateField.adjoin κ (J : Set F) = ⊤
  lifts : ∀ σ : κ ≃ₐ[K] κ, ∃ t, Lifts J σ t

structure TateModule (ℓ : ℕ) [Fact ℓ.Prime] where
  N : ℕ
  b : (Fin N → ℚ_[ℓ]) →+ ProPGrothendieck.FW.To κ F
  ker : ∀ v, b v = 0 ↔ ∀ j, ‖v j‖ ≤ 1
  range : ∀ x (n : ℕ), ℓ ^ n • x = 0 → x ∈ b.range
  ρ : (κ ≃ₐ[K] κ) → Matrix (Fin N) (Fin N) ℚ_[ℓ]
  acts : ∀ σ t, Lifts J σ t → ∀ v, ProPGrothendieck.FW.Ph t.symm.toRingHom (b v) (b (ρ σ *ᵥ v))

end

def ClassGroupLocal : Prop :=
  ∀ (R K κ F : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [Finite (ResidueField R)] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K] [Field κ]
    [Algebra K κ] [IsAlgClosure K κ] [Field F] [Algebra κ F] (O : ValuationSubring κ) (J : Finset F)
    (p : ℕ) [Fact p.Prime], (∀ a : K, algebraMap K κ a ∈ O ↔ a ∈ (algebraMap R K).range) →
    IsForm K κ J → IsUnit (p : R) →
    (∀ (T : TateModule K κ J p) (σ : κ ≃ₐ[K] κ), ActsAsPower O 1 σ → T.ρ σ = 1) →
    ∃ P : ℤ[X], P.Monic ∧ (∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = Nat.card (ResidueField R)) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], IsUnit (ℓ : R) → ∃ T : TateModule K κ J ℓ, ∀ σ : κ ≃ₐ[K] κ,
        (ActsAsPower O 1 σ → T.ρ σ = 1) ∧ (ActsAsPower O (Nat.card (ResidueField R)) σ →
          (T.ρ σ).charpoly = P.map (Int.castRingHom _))

def ClassGroupGlobal : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra (AlgebraicClosure K) F] (J : Finset F)
    (ℓ : ℕ) [Fact ℓ.Prime], IsForm K (AlgebraicClosure K) J →
    ∃ T : TateModule K (AlgebraicClosure K) J ℓ, ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime → 𝔓.LiesOver v.asIdeal →
        ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
          (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ∈ 𝔓) → T.ρ σ = 1

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
