module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Statements.Basic
public import Gln.AbcConjecture.Foundations.WittJets.WittPolynomials.Defs
public import Gln.AbcConjecture.Foundations.JetTheory.BandUniqueness

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Height Module

structure Cone where
  θ : Type
  η : Type
  Φ : Type
  A : Type
  [fθ : Fintype θ]
  [fη : Fintype η]
  [fΦ : Fintype Φ]
  [fA : Fintype A]
  [dθ : DecidableEq θ]
  [dη : DecidableEq η]
  wt : η → ℕ
  I : Ideal (MvPolynomial (θ ⊕ η) ℤ)
  graded : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ I
  k₁ : ℕ
  W : Φ → MvPolynomial (θ ⊕ η) ℤ
  W_homogeneous : ∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) k₁
  bound : A → Finset (θ ⊕ η)
  eqn : ∀ α, bound α → MvPolynomial (θ ⊕ η) ℤ
  eqn_mem : ∀ α i, eqn α i ∈ I
  Δ : A → MvPolynomial (θ ⊕ η) ℤ
  Δ_homogeneous : ∀ α, ∃ m, (Δ α).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) m
  minor_dvd : ∀ α, (Matrix.of fun i j : bound α => pderiv (j : θ ⊕ η) (eqn α i)).det ∣ Δ α
  span : ∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (eqn α))

attribute [instance] Cone.fθ Cone.fη Cone.fΦ Cone.fA Cone.dθ Cone.dη

namespace Cone

variable (𝒞 : Cone)

def weight : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt

def IsPoint {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (x : Pt p (𝒞.θ ⊕ 𝒞.η) S) : Prop :=
  (∀ G ∈ 𝒞.I, aeval x G = 0) ∧ ∃ α, IsUnit ((aeval x (𝒞.Δ α)).coeff 0)

def depth : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 2) fun _ => 1

def Sections (g e b : ℕ) : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∀ x : Fin d → Pt p (𝒞.θ ⊕ 𝒞.η) (JetTheory.Kb p), (∀ j, 𝒞.IsPoint (x j)) →
      ∃ P : 𝒞.Φ → O (JetTheory.Kb p) 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.weight v.1.1 * p ^ v.1.2) (p * e + b) ∧
          (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev (JetTheory.Kb p) _ (x j) (P f) ≠ 0) ∧
        ∀ (S : Type) [CommRing S] [Algebra (JetTheory.Kb p) S] (y : Pt p (𝒞.θ ⊕ 𝒞.η) S),
          𝒞.IsPoint y →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (JetTheory.Kb p) _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (JetTheory.Kb p) _ y (P f')) ∧
          ∀ f (t : WittVector p S), t.coeff 0 = 1 →
            ev (JetTheory.Kb p) _ (fun l => t ^ 𝒞.weight l * y l) (P f) =
              ev (JetTheory.Kb p) _ y (P f)

def thetaPoint {g M : ℕ} (eθ : 𝒞.θ ≃ Characteristic g M) (value : 𝒞.η → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  Sum.elim (fun a => thetaConstant M τ (eθ a)) value

def IsTheta (g M : ℕ) : Prop :=
  𝒞.k₁ = frameDegree g ∧
    ∃ (eθ : 𝒞.θ ≃ Characteristic g M) (eΦ : 𝒞.Φ ≃ Frame g M)
      (value : 𝒞.η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        (∀ G ∈ 𝒞.I, aeval (𝒞.thetaPoint eθ (fun y => value y τ) τ) G = 0) ∧
        (∃ α, aeval (𝒞.thetaPoint eθ (fun y => value y τ) τ) (𝒞.Δ α) ≠ 0) ∧
        (∃ f, aeval (𝒞.thetaPoint eθ (fun y => value y τ) τ) (𝒞.W f) ≠ 0) ∧
        ∀ f, aeval (𝒞.thetaPoint eθ (fun y => value y τ) τ) (𝒞.W f) = c * frameJacobian M τ (eΦ f)

end Cone

def ThetaSection : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ (𝒞 : Cone) (b : ℕ), 𝒞.IsTheta g M ∧ 𝒞.Sections g (g * frameDegree g - 2) b

end AbcNumberFields.ThetaHeights
