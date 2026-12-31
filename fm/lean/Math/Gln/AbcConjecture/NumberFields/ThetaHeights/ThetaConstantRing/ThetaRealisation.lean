module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Statements.Basic
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.Normalisation

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.Ring

open MvPolynomial

variable {g M : ℕ} {ε : Type}

def siegelRelations {σ : Type} (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial σ ℚ) :=
  RingHom.ker (aeval (R := ℚ) fun s (τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ}) => F s τ.1)

def thetaGenerators (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Characteristic g M ⊕ (Frame g M ⊕ ε) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
  Sum.elim (fun c τ => thetaConstant M τ c) (Sum.elim (fun f τ => frameJacobian M τ f) E)

def thetaWeights (g M : ℕ) (wE : ε → ℕ) : Characteristic g M ⊕ (Frame g M ⊕ ε) → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => frameDegree g) wE)

abbrev thetaRelations (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial (Characteristic g M ⊕ (Frame g M ⊕ ε)) ℚ) :=
  siegelRelations (thetaGenerators M E)

abbrev ThetaQuotient (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) : Type :=
  MvPolynomial (Characteristic g M ⊕ (Frame g M ⊕ ε)) ℚ ⧸ thetaRelations M E

def ThetaAnalytic (g M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (wE : ε → ℕ) : Prop :=
  ∃ _ : (thetaRelations M E).IsPrime,
    (∀ P ∈ thetaRelations M E, ∀ m,
      weightedHomogeneousComponent (thetaWeights g M wE) m P ∈ thetaRelations M E) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ thetaRelations M E) ∧
    (∀ s, ContinuousOn (thetaGenerators M E s) {τ | Siegel τ}) ∧
    (∀ Q ∉ thetaRelations M E, ∀ τ, Siegel τ →
      τ ∈ closure {τ' | Siegel τ' ∧ aeval (fun s => thetaGenerators M E s τ') Q ≠ 0}) ∧
    ∀ P Q : MvPolynomial (Characteristic g M ⊕ (Frame g M ⊕ ε)) ℚ,
      Q ∉ thetaRelations M E →
      IsIntegral (ThetaQuotient M E)
        (algebraMap (ThetaQuotient M E) (FractionRing (ThetaQuotient M E))
            (Ideal.Quotient.mk _ P) /
          algebraMap (ThetaQuotient M E) (FractionRing (ThetaQuotient M E))
            (Ideal.Quotient.mk _ Q)) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | Siegel τ} ∧ ∀ τ, Siegel τ →
        aeval (fun s => thetaGenerators M E s τ) Q * v τ =
          aeval (fun s => thetaGenerators M E s τ) P

def ThetaRing (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (I : Ideal (MvPolynomial (Characteristic g M ⊕ η) ℤ))
    (W : Frame g M → MvPolynomial (Characteristic g M ⊕ η) ℤ)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧ I.IsPrime ∧
    (∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ I) ∧
    (∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) (frameDegree g)) ∧
    (∀ G, G ∈ I ↔ ∀ τ, Siegel τ →
      aeval (Sum.elim (fun a => thetaConstant M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, Siegel τ → ∀ f,
      aeval (Sum.elim (fun a => thetaConstant M τ a) fun y => value y τ) (W f) =
        c * frameJacobian M τ f) ∧
    IsIntegrallyClosed
      (MvPolynomial (Characteristic g M ⊕ η) ℚ ⧸ Ideal.map (map (Int.castRingHom ℚ)) I)

def ThetaRingRational (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (J : Ideal (MvPolynomial (Characteristic g M ⊕ η) ℚ)) (frameGen : Frame g M → η)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ), J.IsPrime ∧
    (∀ G ∈ J, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ J) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ J) ∧
    (∀ f, wt (frameGen f) = frameDegree g) ∧
    (∀ G, G ∈ J ↔ ∀ τ, Siegel τ →
      aeval (Sum.elim (fun a => thetaConstant M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, Siegel τ → ∀ f, value (frameGen f) τ = frameJacobian M τ f) ∧
    IsIntegrallyClosed (MvPolynomial (Characteristic g M ⊕ η) ℚ ⧸ J)

def ThetaRingRationalOf : Prop :=
  GradedNormalisation → ∀ (g M : ℕ) (ε : Type) [Finite ε]
    (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (wE : ε → ℕ), ThetaAnalytic g M E wE →
    ThetaRingRational g M

def ThetaRingOfRational : Prop :=
  ∀ g M : ℕ, ThetaRingRational g M → ThetaRing g M

theorem thetaRing_of (h₁ : ThetaRingRationalOf) (h₂ : ThetaRingOfRational)
    (hN : GradedNormalisation) (g M : ℕ) (ε : Type) [Finite ε]
    (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (wE : ε → ℕ) (hA : ThetaAnalytic g M E wE) :
    ThetaRing g M :=
  h₂ g M (h₁ hN g M ε E wE hA)

end AbcNumberFields.ThetaHeights.Ring
