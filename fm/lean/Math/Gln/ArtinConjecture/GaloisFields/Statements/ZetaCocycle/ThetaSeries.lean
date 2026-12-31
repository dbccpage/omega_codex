import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.SimplicialCycles
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.Z
section theta
variable {J : Type} [Fintype J] [DecidableEq J]
def theta (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) : ℂ := ∑' l : J → ℂ,
  α l (Matrix.of H *ᵥ star l) * cexp (-herm (Matrix.of H) l l) * (Matrix.of fun i => Matrix.of (A i) *ᵥ star l).det
def Good (α : Frac J) : Prop := ∃ (Λ : Submodule ℤ (J → ℂ)) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ) (n : ℕ)
  (x : Fin n → J → ℂ) (P : Fin n → MvPolynomial (J ⊕ J) ℂ),
  ∀ l u, α l u = ∑ i, if l - x i ∈ Λ then MvPolynomial.eval (Sum.elim u (star l)) (P i) else 0
def Dom (J : Type) [Fintype J] : Set (J → J → ℂ) := {H | (Matrix.of H + (Matrix.of H)ᴴ).PosDef}
def ray (j₀ : J) (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ) : ℂ :=
  ∫ r in Set.Ioi (0 : ℝ), theta α (r • H) (Function.update (r • A) j₀ H)
end theta
def AllJ (P : ∀ (J : Type) [Fintype J] [DecidableEq J], Frac J → Prop) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (α : Frac J), Good α → P J α
def T1a : Prop := AllJ fun J _ _ α => DifferentiableOn ℂ (fun z : (J → J → ℂ) × (J → J → J → ℂ) => theta α z.1 z.2)
    (Dom J ×ˢ Set.univ) ∧ ∀ C ⊆ Dom J, IsCompact C → (∃ b : (J → ℂ) → ℝ, Summable b ∧ ∀ H ∈ C, ∀ l,
      ‖α l (Matrix.of H *ᵥ star l) * cexp (-herm (Matrix.of H) l l)‖ * (1 + ‖l‖) ^ Fintype.card J ≤ b l) ∧
    ∀ M : ℕ, ∃ c : ℝ, ∀ H ∈ C, ∀ A, ‖A‖ ≤ 1 → ∀ r : ℝ, 1 ≤ r → ‖theta α (r • H) A‖ ≤ c / r ^ M
def ThetaDecayAtZero : Prop := AllJ fun J _ _ α => ∀ C ⊆ Dom J, IsCompact C → ∀ M : ℕ, ∃ c : ℝ, ∀ H ∈ C, ∀ A, ‖A‖ ≤ 1 →
  ∀ r : ℝ, 0 < r → r ≤ 1 → ‖theta α (r • H) A‖ ≤ c * r ^ M
def T2 : Prop := T1a → ThetaDecayAtZero → AllJ fun J _ _ α => ∀ j₀ : J,
  DifferentiableOn ℂ (fun z : (J → J → ℂ) × (J → J → J → ℂ) => ray j₀ α z.1 z.2) (Dom J ×ˢ Set.univ) ∧
  ∀ H ∈ Dom J, ∀ B : J → J → J → ℂ, fderiv ℂ (fun G => ray j₀ α G B) H (B j₀) =
    ∑ j with j ≠ j₀, fderiv ℂ (fun G => ray j₀ α G (Function.update B j (B j₀))) H (B j)
namespace Setup
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
def formDerivative (x x' : X.H) (w : X.H × X.H) : X.ι → X.ι → ℂ := fun i j => if i.1 = j.1 then
  hm (w.2 i.1) i.2.2 j.2.2 * (hm (x i.1))⁻¹ j.2.1 i.2.1 -
    hm (x' i.1) i.2.2 j.2.2 * ((hm (x i.1))⁻¹ * hm (w.1 i.1) * (hm (x i.1))⁻¹) j.2.1 i.2.1 else 0
structure Eqv (dual : Bool) {n : ℕ} (η : X.ValuedDifferentialForm n) : Prop where
  smooth : ∀ a, ContDiffOn ℝ ∞ (η · a) X.cone
  eqv : ∀ g, ∀ x ∈ X.cone, ∀ a v, η (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) = X.ρ dual g *ᵥ η x a v
  lev : ∀ u ∈ X.U, ∀ x ∈ X.cone, ∀ a, η x (a * u) = η x a
  scale : ∀ r : ℝ, 0 < r → ∀ x ∈ X.cone, ∀ a v, η (r • x) a (r • v) = η x a v
  basic : ∀ x ∈ X.cone, ∀ a v i, v i = x → η x a v = 0
def Exact {n : ℕ} (dual : Bool) (η : X.ValuedDifferentialForm n) : Prop := (n = 0 → ∀ x ∈ X.cone, ∀ a, η x a = 0) ∧ ∀ m (h : m + 1 = n),
  ∃ β : X.ValuedDifferentialForm m, X.Eqv dual β ∧ ∀ x ∈ X.cone, ∀ a v, η x a v = extDeriv (β · a) x fun i => v (i.cast h)
def IsKernelOperatorImage (η : X.ValuedDifferentialForm X.q) (s : ℂ) (A : X.ValuedDifferentialForm X.q) : Prop := ∀ x ∈ X.cone, ∀ a v, A x a v = ∫ x' in X.cone,
  (((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
    cexp (-∑ σ, (X.u x x' 1 σ).trace)) • ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q),
    let w : _ → X.H × X.H := fun j => Sum.elim (fun i => (0, X.e i)) (fun i => (v i, 0)) (τ j)
    (((Equiv.Perm.sign τ : ℤ) : ℂ) * (Matrix.of fun i j : X.ι => X.du x x' 1 (w (.inl i)) j.1 j.2.1 j.2.2).det) •
      X.Q x x' 1 *ᵥ η x' a fun i => (w (.inr i)).2
end Setup
def ForallSetups (P : ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), Setup K N → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N), P K N X
def Pull : Prop := ForallSetups fun K _ _ N X => (∃ P, X.IsPol P) ∧ ∀ P φ a a' v' v, X.IsPol P → X.IsTest φ →
  Good (X.frac P φ a a' v' v) ∧ ∀ x ∈ X.cone, ∀ x' ∈ X.cone, X.form x x' ∈ Dom X.ι ∧ ∀ w : X.ι → X.H × X.H,
    ∑' l : GL (Fin N) K, φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x x' l σ * l.val.map σ.1).trace) *
      (Matrix.of fun i j : X.ι => X.du x x' l (w i) j.1 j.2.1 j.2.2).det * (v' ⬝ᵥ X.Q x x' l *ᵥ v) =
    (-1) ^ (X.Φ.card * (N * (N - 1) / 2)) * theta (X.frac P φ a a' v' v) (X.form x x') fun i => X.formDerivative x x' (w i)
def Quo : Prop := ForallSetupsDomainsForms fun K _ _ N X D η' η => (∀ A : X.ValuedDifferentialForm X.q', X.Eqv true A →
    IntegrableOn (fun z : X.Z => X.top z.1 (A z.1 z.2.out) (η z.1 z.2.out)) (X.slab D) X.μ) ∧ ∀ A : X.ValuedDifferentialForm X.q, X.Eqv false A →
  IntegrableOn (fun z : X.Z => X.top z.1 (η' z.1 z.2.out) (A z.1 z.2.out)) (X.slab D) X.μ ∧
  (∀ D', X.IsStrictFundamentalDomain D' → X.pair D' η' A = X.pair D η' A) ∧
  ∀ F : X.H → FiniteAdelicGeneralLinear₂ K N → ℂ, (∀ a, ∀ u ∈ X.U, ∀ x, F x (a * u) = F x a) →
    Integrable (fun z : X.Z => X.cone.indicator (F · z.2.out) z.1) X.μ →
    ∫ z : X.Z, X.cone.indicator (F · z.2.out) z.1 ∂X.μ = ∫ z in D, ∑' g : GL (Fin N) K,
      ((Algebra.norm ℚ g.val.det : ℚ) ^ 2 : ℂ) ^ ((N : ℂ) / 2) * F (X.act g z.1) (iK K N g * z.2.out) ∂X.μ
def QuotientUnfoldingLintegral : Prop := ForallSetups fun K _ _ N X => ∀ D, X.IsStrictFundamentalDomain D → ∀ F : X.Z → ENNReal, Measurable F →
  ∫⁻ z in {z : X.Z | z.1 ∈ X.cone}, F z ∂X.μ = ∫⁻ z in D, ∑' g : GL (Fin N) K,
    ENNReal.ofReal (|(Algebra.norm ℚ g.val.det : ℚ)| ^ N) * F (X.act g z.1, iK K N g • z.2) ∂X.μ
def S1N : Prop := T1a → ThetaDecayAtZero → Pull → Quo → QuotientUnfoldingLintegral → S1
def S2N : Prop := S0 → Quo → QuotientUnfoldingLintegral → S2
def StY : Prop := Quo → QuotientUnfoldingLintegral → ForallSetupsDomainsForms fun _ _ _ _ X D η' η => (∀ A : X.ValuedDifferentialForm X.q, X.Eqv false A → X.Exact false A → X.pair D η' A = 0) ∧
  ∀ A : X.ValuedDifferentialForm X.q', X.Eqv true A → X.Exact true A → X.pair D A η = 0
def SchurLemmaGindikinIntegral : Prop := AutZ.ArchimedeanIntegralFormula → ForallSetups fun _ _ _ _ X => ∃ r : ℝ, ∀ s : ℂ, r < s.re → ∀ x ∈ X.cone, ∀ a b,
  ∫ x' in X.cone, ((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * cexp (-∑ σ, (X.u x x' 1 σ).trace) *
    (Matrix.of fun i j : X.ι => X.du x x' 1 (0, X.e i) j.1 j.2.1 j.2.2).det * X.Q x x' 1 a b = if a = b then X.gam s else 0
def S3a : Prop := Quo → QuotientUnfoldingLintegral → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N), ∃ ε : ℤˣ, ∀ X : Setup K N, Fix X X₀ →
  ∃ r : ℝ, ∀ η, X.Closed false η → ∀ s : ℂ, r < s.re → ∃ A, X.Eqv false A ∧ X.IsKernelOperatorImage η s A ∧
    ∀ D η', X.IsStrictFundamentalDomain D → X.Closed true η' → X.KernelIntegral₂ D η' η s = ((ε : ℤ) : ℂ) * X.pair D η' A
def S3b : Prop := SchurLemmaGindikinIntegral → AutZ.ArchimedeanIntegralFormula → ForallSetups fun _ _ _ _ X => ∃ r : ℝ, ∀ η, X.Closed false η → ∀ s : ℂ, r < s.re → ∀ A,
  X.Eqv false A → X.IsKernelOperatorImage η s A → X.Exact false fun x a => A x a - X.gam s • η x a
def S3N : Prop := Quo → QuotientUnfoldingLintegral → StY → SchurLemmaGindikinIntegral → S3a → S3b → S3
def DualCycleIntegralOfTheta : Prop := T1a → ThetaDecayAtZero → T2 → Pull → Quo → QuotientUnfoldingLintegral → StY → DualCycleIntegral
def LinearConeReplacementOfTheta : Prop := T1a → ThetaDecayAtZero → T2 → Pull → LinearConeReplacement
end ArtinGalois.Z
