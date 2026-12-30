import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Words
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Tails
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
open NumberField Filter Topology IntermediateField Module

structure LocalCurve {K : Type} [Field K] (X : Extension K) (p : ℕ) [Fact p.Prime] where
  Ω : Type
  [field : Field Ω]
  [algebra : Algebra (PadicAlgCl p) Ω]
  [isAlgClosed : IsAlgClosed Ω]
  M : IntermediateField (PadicAlgCl p) Ω
  g : ℕ
  h : ProPGrothendieck.Ge M →* X.Δ
  ι : AlgebraicClosure K →+* PadicAlgCl p
  ne_two : p ≠ 2
  two_le : 2 ≤ g
  type : X.HasType g 0
  genus : ProPGrothendieck.IsFunctionFieldOfGenus (PadicAlgCl p) M g
  group : ProPGrothendieck.SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ {{1}} M ∅ h
  action : ProPGrothendieck.CurveTowers.Lo ι h X.Δ.subtype X.proj

attribute [instance] LocalCurve.field LocalCurve.algebra LocalCurve.isAlgClosed

section
variable {K : Type} [Field K] {X : Extension K} {p : ℕ} [Fact p.Prime] (Y : LocalCurve X p)

def LocalCurve.HasGoodReduction : Prop := ∃ v, ProPGrothendieck.MotivicMarkedExtensions.T1.HasGoodReductionAt₂ Y.M v

def LocalCurve.HasTails (T : Finset Y.Ω) (O : Subgroup X.E) (θ : X.E → ℂ_[p]) (N : ℕ) : Prop :=
  ∃ (L : Subfield Y.Ω) (B : Finset Y.Ω) (y : Y.Ω) (ζ : L) (d : ProPGrothendieck.Ge Y.M), T ⊆ B ∧
    L = padicSubfield p B ∧ (∀ u, (Y.h u : X.E) ∈ O ↔ ∀ z ∈ L, u.1 z = z) ∧ y ≠ 0 ∧ y ^ N ∈ L ∧
    IsPrimitiveRoot ζ N ∧ (Y.h d : X.E) ∈ O ∧ d.1 y = ζ * y ∧ IsPrimitiveRoot (θ (Y.h d)) N ∧
    (∀ u, (Y.h u : X.E) ∈ O → (θ (Y.h u) = 1 ↔ u.1 y = y)) ∧
    Tails (inertialOver p L) (adjoin (PadicAlgCl p) (insert y L)) d.1.toRingEquiv N
      (O.relIndex X.Δ * (2 * Y.g - 2))

def LocalCurve.IsRigid (θ : X.E → ℂ_[p]) : Prop :=
  ∃ T : Finset Y.Ω, ∀ᶠ e : X.E in 𝓝 1, ∀ γ : RingAut Y.Ω, (∀ z ∈ T, γ z = z) →
    ProPGrothendieck.CurveTowers.ExtendsImageOnConstants Y.ι X.proj γ e →
    ProPGrothendieck.CurveTowers.ActsByRelation Y.h γ fun a b => θ a = 1 → ∀ l ∈ part θ, l b = l (e * a * e⁻¹)

variable (X) in
def IsMotivic (θ : X.E → ℂ_[p]) : Prop :=
  ∀ (Γ : Subgroup X.E) (η : Γ →* End ℂ_[p] (part θ)), (∀ e, e ∈ Γ ↔ conj e θ = θ) →
    (∀ e l, (η e l).1 = conj e.1 l.1) → part θ ≠ ⊥ → Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ →
    ProPGrothendieck.AbsoluteGenusZero.IsCutOutOfCurves (fun e : Γ => X.proj e) η (Subfield.closure (Set.range θ))

end

def PrimesExist : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → X.cuspGroups = ∅ →
    X.HasGoodPlaces → ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), Nonempty (LocalCurve X ℓ) ∧
      ∀ n : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime) (Y : LocalCurve X p), n < p ∧ Y.HasGoodReduction ∧
        ∀ a m : ℕ, Irreducible (Polynomial.cyclotomic (ℓ ^ a * p ^ m) ℚ_[p])

def ChevalleyWeil : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (g p : ℕ) [Fact p.Prime]
    (O : Subgroup X.E) (θ : X.E → ℂ_[p]), 2 ≤ g → X.HasType g 0 → X.IsCover O → IsCharacter O θ →
    (∃ x ∈ O, θ x ≠ 1) → finrank ℂ_[p] (part θ) = O.relIndex X.Δ * (2 * g - 2)

def OneOrbit : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime]
    (Y : LocalCurve X p) (T : Finset Y.Ω) (S : Subgroup X.E), Y.HasGoodReduction →
    adjoin (PadicAlgCl p) (T : Set Y.Ω) = Y.M → X.IsCover S → S.relIndex X.Δ < p →
    ∃ (O : Subgroup X.E) (μ : X.E → ℤ_[p]), X.IsCover O ∧ O ≤ S ∧ IsAdditiveOn O μ ∧
      ∀ (η : X.E → ℂ_[p]) (f : ℕ), IsCharacter S η → ¬ p ∣ f → (∀ x ∈ S, η x ^ f = 1) →
        ∀ᶠ m in atTop, ∃ (ζ : ℂ_[p]) (N : ℕ), IsPrimitiveRoot ζ (p ^ m) ∧
          Y.HasTails T O (η * power O μ m ζ) N

def MotivicOfRamification : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime]
    (O : Subgroup X.E) (θ : X.E → ℂ_[p]), X.IsHyperbolic → X.cuspGroups = ∅ → X.HasGoodPlaces →
    p ≠ 2 → X.IsCover O → IsCharacter O θ →
    (∀ θ' : X.E → ℂ_[p], IsCharacter O θ' → (∀ x, θ' x = 1 ↔ θ x = 1) → X.PartFinitelyRamified θ') →
    IsMotivic X θ

def RigidOfTails : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime]
    (Y : LocalCurve X p), ∃ T : Finset Y.Ω, adjoin (PadicAlgCl p) (T : Set Y.Ω) = Y.M ∧
      ∀ (O : Subgroup X.E) (θ : X.E → ℂ_[p]) (N : ℕ), X.IsCover O → IsCharacter O θ →
        Irreducible (Polynomial.cyclotomic N ℚ_[p]) → Y.HasTails T O θ N → IsMotivic X θ →
        Y.IsRigid θ

def Specialisation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime]
    (Y : LocalCurve X p) (O : Subgroup X.E) (n : ℕ), X.IsCover O → n ≠ 0 →
    ∃ N : Subgroup (GaloisGroup K), N.Normal ∧ IsClosed (N : Set (GaloisGroup K)) ∧
      (∀ᶠ v : Place K in cofinite, ∀ σ, IsInertia v σ → ∃ k : ℕ, k ≠ 0 ∧ σ ^ k ∈ N) ∧
      ∀ (θ : X.E → ℂ_[p]) (k : ℕ), IsCharacter O θ → (∀ x ∈ O, θ x ^ n ^ k = 1) → Y.IsRigid θ →
        ∀ᶠ e : X.E in 𝓝 1, X.proj e ∈ N → Fixes θ e

def Untwisting : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (g p f : ℕ) [Fact p.Prime]
    (S O N : Subgroup X.E) (μ : X.E → ℤ_[p]) (η : X.E → ℂ_[p]), p ≠ 2 → 2 ≤ g → X.HasType g 0 →
    X.IsCover S → X.IsCover O → O ≤ S → IsAdditiveOn O μ → IsCharacter S η → ¬ p ∣ f →
    (∀ x ∈ S, η x ^ f = 1) → (∃ x ∈ O, η x ≠ 1) → N.Normal →
    (∀ e ∈ N, ∀ x ∈ O, e * x * e⁻¹ ∈ O ∧ μ (e * x * e⁻¹) = μ x) →
    (∀ᶠ m in atTop, ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ m) ∧
      ∀ᶠ e : X.E in 𝓝 1, e ∈ N → Fixes (η * power O μ m ζ) e) →
    ∀ τ ∈ N, ∀ᶠ e : X.E in 𝓝 1, trace (conj τ η) e = trace η e

def TraceTransfer : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (i : AlgebraicClosure ℚ →+* ℂ_[p]) (j : AlgebraicClosure ℚ →+* ℂ_[ℓ]) (S : Subgroup X.E)
    (η η' : X.E → AlgebraicClosure ℚ), X.IsHyperbolic → X.cuspGroups = ∅ → X.HasGoodPlaces →
    X.IsCover S → IsCharacter S η → IsCharacter S η' →
    (∀ᶠ e : X.E in 𝓝 1, trace (i ∘ η) e = trace (i ∘ η') e) →
    ∀ᶠ e : X.E in 𝓝 1, trace (j ∘ η) e = trace (j ∘ η') e

def Separation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime], LocalCurve X ℓ →
    ∀ S₀, X.IsCover S₀ → ∃ S ≤ S₀, X.IsCover S ∧ ∀ (μ₀ : X.E → ℤ_[ℓ]) (k : ℕ), IsAdditiveOn S μ₀ →
      ∀ᶠ τ : X.E in 𝓝 1,
        (∀ μ : X.E → ℤ_[ℓ], IsAdditiveOn S μ → (∀ x ∈ S, (ℓ : ℤ_[ℓ]) ^ k ∣ μ x - μ₀ x) →
          ∀ᶠ a in atTop, ∀ ζ : ℂ_[ℓ], IsPrimitiveRoot ζ (ℓ ^ a) →
            ∀ᶠ e : X.E in 𝓝 1, trace (conj τ (power S μ a ζ)) e = trace (power S μ a ζ) e) →
        ∀ μ : X.E → ℤ_[ℓ], IsAdditiveOn S μ → ∀ x ∈ S, μ (τ * x * τ⁻¹) = μ x

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
