import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

variable {F : Type} [Field F] {N m : ℕ}

def BorelWeilPolynomials.ent (τ : Fin m → F →+* ℂ) {d : Fin m → ℕ} (ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ) (x : GL (Fin N) F)
    (p q : ∀ i, Fin (d i)) : ℂ :=
  ∏ i, ξ i (Matrix.GeneralLinearGroup.map (τ i) x) (p i) (q i)

def BorelWeilPolynomials.act (τ : Fin m → F →+* ℂ) {d : Fin m → ℕ} (ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ) (x : GL (Fin N) F)
    (v : (∀ i, Fin (d i)) → ℂ) : (∀ i, Fin (d i)) → ℂ :=
  fun p => ∑ q, BorelWeilPolynomials.ent τ ξ x p q * v q

def BorelWeilPolynomials.lam (τ : Fin m → F →+* ℂ) (c : Fin m → Fin N → ℤ) (t : GL (Fin N) F) : ℂ :=
  ∏ i, ∏ j, (τ i (t.val j j)) ^ (c i j)

def BorelWeilPolynomials.IsPol (τ : Fin m → F →+* ℂ) (f : GL (Fin N) F → ℂ) : Prop :=
  ∃ (D : ℕ) (P : MvPolynomial (Fin m × Fin N × Fin N) ℂ), ∀ x : GL (Fin N) F,
    f x * (∏ i, τ i x.val.det) ^ D = MvPolynomial.eval (fun z => τ z.1 (x.val z.2.1 z.2.2)) P

def BorelWeilPolynomials.IsEqv (τ : Fin m → F →+* ℂ) (c : Fin m → Fin N → ℤ) (f : GL (Fin N) F → ℂ) : Prop :=
  (∀ x n : GL (Fin N) F, n.val.BlockTriangular id → (∀ j, n.val j j = 1) → f (x * n) = f x) ∧
  (∀ x t : GL (Fin N) F, t.val.IsDiag → f (x * t) = BorelWeilPolynomials.lam τ c t * f x)

def BorelWeil : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (N m : ℕ) (τ : Fin m → F →+* ℂ), Function.Injective τ →
    ∀ (c : Fin m → Fin N → ℤ) (d : Fin m → ℕ) (ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ),
    (∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (c i) (ξ i)) →
    ∀ v : (∀ i, Fin (d i)) → ℂ, v ≠ 0 →
    (∀ b : GL (Fin N) F, b.val.BlockTriangular id → BorelWeilPolynomials.act τ ξ b v = BorelWeilPolynomials.lam τ c b • v) →
    ∀ f : GL (Fin N) F → ℂ,
      (BorelWeilPolynomials.IsPol τ f ∧ BorelWeilPolynomials.IsEqv τ c f) ↔ ∃ ℓ : ((∀ i, Fin (d i)) → ℂ) →ₗ[ℂ] ℂ, ∀ x, f x = ℓ (BorelWeilPolynomials.act τ ξ x v)

end ArtinAllFieldsProofs.P3_11
