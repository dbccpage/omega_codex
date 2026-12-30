import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family
open Matrix MvPolynomial

variable {g : ℕ} {R : Type} [CommRing R]

abbrev Level (g n : ℕ) := Fin g → ZMod n

def toLevel (n : ℕ) (a : Fin g → ℤ) : Level g n := fun i => a i

def thetaSeries (n : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (a : Level g n) : ℂ :=
  ∑' m : Fin g → ℤ, letI k : Fin g → ℂ := fun i => m i
    if toLevel n m = a then Complex.exp (Real.pi * Complex.I * (k ⬝ᵥ Ω *ᵥ k / n + 2 * (k ⬝ᵥ z)))
    else 0

def IsNull {n : ℕ} (θ : Level g n → R) : Prop :=
  ∀ P : MvPolynomial (Level g n) ℤ,
    (∀ Ω (c : ℂ), IsPeriodMatrix Ω → aeval (c • thetaSeries n Ω 0) P = 0) → aeval θ P = 0

def shift (n k : ℕ) (η : Fin g → ZMod 2) : Level g n := fun i => (k * (η i).val : ℕ)

def productSum (n : ℕ) (u v : Level g (2 * n) → R) (a b : Fin g → ℤ) : R :=
  ∑ η, u (toLevel _ (a + b) + shift _ n η) * v (toLevel _ (a - b) + shift _ n η)

def classPart {n : ℕ} (θ : Level g n → R) (c χ : Fin g → ZMod 2) (a : Level g n) : R :=
  if (fun i => ((a i).val : ZMod 2)) = c then ∑ η, (-1) ^ (χ ⬝ᵥ η).val * θ (a + shift n (n / 2) η)
  else 0

def IsNondegenerate {n : ℕ} (θ : Level g n → R) : Prop :=
  ∀ c χ, Ideal.span (Set.range (classPart θ c χ)) = ⊤

def riemannSum (f : Fin 4 → Level g 16 → R) (a : Fin 4 → Level g 16) : R :=
  ∑ η, ∏ j, f j (a j + shift 16 8 η)

def IsHadamardPair (S S' : (Fin 4 → Level g 16) → R) : Prop :=
  ∀ (a : Fin 4 → Level g 16) (m : Level g 16), ∑ j, a j = m + m → S a = S' fun j => m - a j

def IsOnQuadrics (θ X : Level g 16 → R) : Prop :=
  IsHadamardPair (riemannSum ![X, X, θ, θ]) (riemannSum ![θ, θ, X, X])

def IsTangent (θ v : Level g 16 → R) : Prop :=
  IsHadamardPair (riemannSum ![v, θ, θ, θ] + riemannSum ![θ, v, θ, θ])
    (riemannSum ![θ, θ, v, θ] + riemannSum ![θ, θ, θ, v])

def IsDeformation (θ q : Level g 16 → R) : Prop :=
  letI S := riemannSum ![q, θ, θ, θ] + riemannSum ![θ, q, θ, θ] + riemannSum ![θ, θ, q, θ] +
    riemannSum ![θ, θ, θ, q]
  (∀ a, q (-a) = q a) ∧ IsHadamardPair S S

def HasDimLE {σ : Type} (S : Set (σ → R)) (r : ℕ) : Prop :=
  ∀ I : Fin (r + 1) → σ, ∃ f : MvPolynomial (Fin (r + 1)) R, f ≠ 0 ∧ ∀ x ∈ S, eval (x ∘ I) f = 0

abbrev siegelDim (g : ℕ) : ℕ := g * (g + 1) / 2

def MultiplicationFormula : Prop :=
  ∀ (g n : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), n ≠ 0 → IsPeriodMatrix Ω → ∀ z w a b,
    thetaSeries n Ω (z + w) (toLevel n a) * thetaSeries n Ω (z - w) (toLevel n b) =
      productSum n (thetaSeries (2 * n) Ω z) (thetaSeries (2 * n) Ω w) a b

def RiemannRelation : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), IsPeriodMatrix Ω →
    ∀ (z : Fin 4 → Fin g → ℂ) (s : Fin g → ℂ), ∑ j, z j = s + s →
      IsHadamardPair (riemannSum fun j => thetaSeries 16 Ω (z j))
        (riemannSum fun j => thetaSeries 16 Ω (s - z j))

def NullsLift : Prop :=
  ∀ (g n : ℕ) (k : Type) [Field k] [IsAlgClosed k] (θ : Level g n → k), n ≠ 0 → 4 ∣ n → (2 : k) ≠ 0 →
    IsNull θ → ∃ u : Level g (2 * n) → k, IsNull u ∧
      ∀ a b, θ (toLevel n a) * θ (toLevel n b) = productSum n u u a b

def ComplexNulls : Prop :=
  ∀ (g : ℕ) (θ : Level g 16 → ℂ), IsNull θ ∧ IsNondegenerate θ ↔
    ∃ Ω, ∃ c : ℂ, IsPeriodMatrix Ω ∧ c ≠ 0 ∧ θ = c • thetaSeries 16 Ω 0

def NullDimension : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k], HasDimLE {θ : Level g 16 → k | IsNull θ} (siegelDim g + 1)

def TangentBound : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [IsAlgClosed k] (θ : Level g 16 → k), (2 : k) ≠ 0 → IsNull θ →
    IsNondegenerate θ → Module.finrank k (Submodule.span k {v | IsTangent θ v}) ≤ g + 1

def DeformationBound : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [IsAlgClosed k] (θ : Level g 16 → k), (2 : k) ≠ 0 → IsNull θ →
    IsNondegenerate θ →
      Module.finrank k (Submodule.span k {q | IsDeformation θ q}) ≤ siegelDim g + 1

def BoundaryDimension : Prop :=
  ∀ (g p : ℕ) (k : Type) [Field k] [CharP k p], p.Prime → p ≠ 2 →
    HasDimLE {θ : Level g 16 → k | IsNull θ ∧ ¬IsNondegenerate θ} (siegelDim g)

variable (g R) in
structure Frame where
  e : Level g 16 → R
  o : Fin g → Level g 16 → R
  t : Fin (siegelDim g) → MvPolynomial (Level g 16) R
  e_neg : ∀ a, e (-a) = e a
  o_neg : ∀ j a, o j (-a) = -o j a

structure Frame.IsUnramifiedAt (F : Frame g R) {k : Type} [Field k] (f : R →+* k)
    (θ : Level g 16 → k) : Prop where
  nondegenerate : IsNondegenerate θ
  tangent : ∀ v, IsTangent θ v → (f ∘ F.e) ⬝ᵥ v = 0 → (∀ j, (f ∘ F.o j) ⬝ᵥ v = 0) → v = 0
  deformation : ∀ q, IsDeformation θ q → (f ∘ F.e) ⬝ᵥ q = 0 →
    (∀ j, ∑ a, eval₂ f θ (pderiv a (F.t j)) * q a = 0) → q = 0

def ProjectionExists : Prop :=
  ∀ (g p : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (θ₀ : Level g 16 → k), p.Prime →
    p ≠ 2 → IsNull θ₀ → IsNondegenerate θ₀ → ∃ (F : Frame g k) (D : ℕ), D ≠ 0 ∧
      (∀ j, (F.t j).IsHomogeneous D ∧ eval θ₀ (F.t j) = 0) ∧
      ∀ θ, IsNull θ → θ ≠ 0 → (∀ j, eval θ (F.t j) = 0) →
        F.e ⬝ᵥ θ ≠ 0 ∧ F.IsUnramifiedAt (RingHom.id k) θ

variable (g R) in
structure Chart extends Frame g R where
  a : MvPolynomial (Level g 16) R
  d : MvPolynomial (Fin (siegelDim g)) R
  A : Polynomial (MvPolynomial (Fin (siegelDim g)) R)
  P : Level g 16 → Polynomial (MvPolynomial (Fin (siegelDim g)) R)
  monic : A.Monic
  separable : ∃ u w, u * A + w * A.derivative = Polynomial.C d
  spec : ∀ (k : Type) [Field k] (f : R →+* k) (θ : Level g 16 → k), IsNull θ → (f ∘ e) ⬝ᵥ θ = 1 →
    letI y := eval₂Hom f fun j => eval₂ f θ (t j)
    y d ≠ 0 → toFrame.IsUnramifiedAt f θ ∧ A.eval₂ y (eval₂ f θ a) = 0 ∧
      ∀ i, y d * θ i = (P i).eval₂ y (eval₂ f θ a)

end MainClauses.AnabelianReciprocity.ProP.Family
