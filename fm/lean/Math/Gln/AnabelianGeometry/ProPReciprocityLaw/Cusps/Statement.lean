import Gln.AnabelianGeometry.ProPReciprocityLaw.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open CategoryTheory AlgebraicGeometry NumberField Filter SectionsAndComplements AnabelianReciprocityLaw

variable (p : ℕ)

def IsProSurfacePresentation {P : Type} [Group P] [TopologicalSpace P] {g n : ℕ} (a b : Fin g → P)
    (c : Fin n → P) : Prop :=
  (∀ N : OpenNormalSubgroup P, IsPGroup p (P ⧸ N.toSubgroup)) ∧ surfaceWord a b c = 1 ∧
    ∀ (Q : Type) [Group Q] [Finite Q] (a' b' : Fin g → Q) (c' : Fin n → Q), IsPGroup p Q →
      surfaceWord a' b' c' = 1 → ∃! f : P →* Q, IsLocallyConstant f ∧ f ∘ a = a' ∧ f ∘ b = b' ∧ f ∘ c = c'

variable {K : Type} [Field K] (X : Extension K)

def HasProType (g n : ℕ) : Prop :=
  ∃ (a b : Fin g → X.Δ) (c : Fin n → X.Δ), IsProSurfacePresentation p a b c ∧
    X.cuspGroups = {I | ∃ (i : Fin n) (d : X.Δ),
      I = (Subgroup.zpowers ((d * c i * d⁻¹ : X.Δ) : X.E)).topologicalClosure}

structure IsProHyperbolic : Prop where
  type : ∃ g n, 2 < 2 * g + n ∧ HasProType p X g n
  conj_mem : ∀ e : X.E, ∀ x ∈ X.cuspidal, e * x * e⁻¹ ∈ X.cuspidal

def IsGroupOfCurve {k : Type} [Field k] [Algebra K k] (θ : AlgebraicClosure K →ₐ[K] AlgebraicClosure k)
    (C : Over (Spec (.of k))) : Prop :=
  SmoothOfRelativeDimension 1 C.hom ∧ IsSeparated C.hom ∧ QuasiCompact C.hom ∧ GeometricallyConnected C.hom ∧
    ∃ (ξ : GeomPoint C) (f : EtaleFundamentalGroup ξ →ₜ* X.E) (D : Subgroup (EtaleFundamentalGroup ξ)),
      (∀ (γ : EtaleFundamentalGroup ξ) σ, Above γ σ → ∀ y, θ (X.proj (f γ) y) = σ (θ y)) ∧
      (∀ γ, γ ∈ D ↔ Above γ 1) ∧ f '' D = X.Δ ∧
      (∀ γ : D, f γ = 1 ↔ ∀ N : OpenNormalSubgroup D, IsPGroup p (D ⧸ N.toSubgroup) → γ ∈ N) ∧
      SetLike.coe '' X.cuspGroups = Set.image f '' cuspidalInertia ξ

def IsPuncturedCurve : Prop := ∃ C, IsGroupOfCurve p X (AlgHom.id K (AlgebraicClosure K)) C

variable [NumberField K]

def IsGeometricWithCusps : Prop :=
  (∀ᶠ v in cofinite, IsUnramifiedAt X v) ∧ ∀ v : Place K, (p : 𝓞 K) ∈ v.asIdeal →
    ∃ (θ : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)) (C : _), IsGroupOfCurve p X θ C

def ProPLawWithCusps : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K), p.Prime → p ≠ 2 →
    IsProHyperbolic p X → IsGeometricWithCusps p X → IsPuncturedCurve p X

def PuncturedCurvesAreGeometric : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K), p.Prime →
    IsProHyperbolic p X → IsPuncturedCurve p X → IsGeometricWithCusps p X

def PuncturedCurveIsUnique : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K) (C C' : Over (Spec (.of K))), p.Prime →
    IsProHyperbolic p X → IsGroupOfCurve p X (.id K _) C → IsGroupOfCurve p X (.id K _) C' → Nonempty (C ≅ C')

def BothCasesOccurWithCusps : Prop :=
  ∀ p g n : ℕ, p.Prime → 2 < 2 * g + n → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (X X' : Extension K),
    IsProHyperbolic p X ∧ HasProType p X g n ∧ IsPuncturedCurve p X ∧
    IsProHyperbolic p X' ∧ HasProType p X' g n ∧ (∀ v, IsUnramifiedAt X' v) ∧ ¬ IsPuncturedCurve p X'

end MainClauses.AnabelianReciprocity.ProP
