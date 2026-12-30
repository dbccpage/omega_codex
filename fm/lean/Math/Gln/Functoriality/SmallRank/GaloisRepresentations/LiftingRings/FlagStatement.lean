import Mathlib

namespace LiftingRingComputation

open Matrix AlgebraicGeometry TensorProduct IsLocalRing

universe u

section Defs
variable {G : Type u} [Group G] {m : ℕ}

def Upper {A : Type u} [CommRing A] (M : Matrix (Fin m) (Fin m) A) : Prop :=
  ∀ i j, j < i → M i j = 0

def SameFlag {A : Type u} [CommRing A] (g g' : GL (Fin m) A) : Prop := Upper (g⁻¹ * g').val

def IsPt {O : Type u} [CommRing O] (ε : G →* Oˣ) {A : Type u} [CommRing A] [Algebra O A]
    (g : GL (Fin m) A) (ρ : G →* GL (Fin m) A) : Prop :=
  ∀ s, Upper (g⁻¹ * ρ s * g).val ∧
    ∀ i, (g⁻¹ * ρ s * g).val i i = algebraMap O A (((ε s)⁻¹ ^ i.val : Oˣ) : O)

def push {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (ρ : G →* GL (Fin m) A) :
    G →* GL (Fin m) B := (GeneralLinearGroup.map φ).comp ρ

variable [TopologicalSpace G] {E : Type u} [Field E] [TopologicalSpace E]

def IsCanonicallyContinuous (E : Type u) [Field E] [TopologicalSpace E] {A : Type u} [CommRing A] [Algebra E A]
    (ρ : G →* GL (Fin m) A) : Prop :=
  ∀ (l : A →ₗ[E] E) i j, Continuous fun s => l ((ρ s).val i j)

def HZeroVanishes (χ : G →* Eˣ) : Prop := ∀ a : E, (∀ s, (χ s : E) * a = a) → a = 0

def HTwoVanishes (χ : G →* Eˣ) : Prop :=
  ∀ c : G → G → E, (Continuous fun p : G × G => c p.1 p.2) →
    (∀ s t w, (χ s : E) * c t w - c (s * t) w + c s (t * w) - c s t = 0) →
    ∃ b : G → E, Continuous b ∧ ∀ s t, c s t = (χ s : E) * b t - b (s * t) + b s

def Tate (ε : G →* Eˣ) : Prop :=
  (Continuous fun s => (ε s : E)) ∧ ¬ IsOfFinOrder ε ∧
    ∀ j : ℕ, HZeroVanishes (ε ^ (1 - (j : ℤ))) → HTwoVanishes (ε ^ j)

def IsArtinLocalAlgebra (E A : Type u) [Field E] [CommRing A] [Algebra E A] : Prop :=
  Module.Finite E A ∧ IsLocalRing A ∧ Nonempty (A →ₐ[E] E)

def ProRep (m : ℕ) (ε : G →* Eˣ) (R : Type u) [CommRing R] [Algebra E R] : Prop :=
  ∃ (x : R →ₐ[E] E) (Φ : ∀ (A : Type u) [CommRing A] [Algebra E A],
      (R →ₐ[E] A) → GL (Fin m) A × (G →* GL (Fin m) A)),
    (∀ (A : Type u) [CommRing A] [Algebra E A], IsArtinLocalAlgebra E A → ∀ f,
      IsPt ε (Φ A f).1 (Φ A f).2 ∧ IsCanonicallyContinuous E (Φ A f).2) ∧
    (∀ (B A : Type u) [CommRing B] [Algebra E B] [CommRing A] [Algebra E A], IsArtinLocalAlgebra E B → IsArtinLocalAlgebra E A →
      ∀ (φ : B →ₐ[E] A) f, push (φ : B →+* A) (Φ B f).2 = (Φ A (φ.comp f)).2 ∧
        SameFlag (GeneralLinearGroup.map (φ : B →+* A) (Φ B f).1) (Φ A (φ.comp f)).1) ∧
    (∀ (A : Type u) [CommRing A] [Algebra E A], IsArtinLocalAlgebra E A → ∀ f f',
      (Φ A f).2 = (Φ A f').2 → SameFlag (Φ A f).1 (Φ A f').1 → f = f') ∧
    (∀ (A : Type u) [CommRing A] [Algebra E A], IsArtinLocalAlgebra E A → ∀ (a : A →ₐ[E] E) g ρ,
      IsPt ε g ρ → IsCanonicallyContinuous E ρ → push (a : A →+* E) ρ = (Φ E x).2 →
      SameFlag (GeneralLinearGroup.map (a : A →+* E) g) (Φ E x).1 →
      ∃ f, (Φ A f).2 = ρ ∧ SameFlag (Φ A f).1 g)

def Adm {O : Type u} [CommRing O] (l : O) (ε : G →* Oˣ) {A : Type u} [CommRing A] [Algebra O A]
    (g : GL (Fin m) A) (ρ : G →* GL (Fin m) A) : Prop :=
  ∃ π : A, IsAdicComplete (Ideal.span {π}) A ∧ π ∣ algebraMap O A l ∧
    (∃ a : ℕ, algebraMap O A l ∣ π ^ a) ∧ (∀ s i j, π ∣ ((ρ s).val - 1) i j) ∧
    (∀ n : ℕ, IsOpen {s | ∀ i j, π ^ n ∣ ((ρ s).val - 1) i j}) ∧ IsPt ε g ρ

def Moduli (m : ℕ) {O : Type u} [CommRing O] (l : O) (ε : G →* Oˣ) (Z : Type u)
    [TopologicalSpace Z] : Prop :=
  ∃ z : ∀ (A : Type u) [CommRing A] [Algebra O A],
      GL (Fin m) A → (G →* GL (Fin m) A) → PrimeSpectrum A → Z,
    (∀ (A : Type u) [CommRing A] [Algebra O A] g ρ, Adm l ε g ρ →
      ContinuousOn (z A g ρ) {p | algebraMap O A l ∉ p.asIdeal}) ∧
    (∀ (A B : Type u) [CommRing A] [Algebra O A] [CommRing B] [Algebra O B] (φ : A →ₐ[O] B) g ρ,
      Adm l ε g ρ → Adm l ε (GeneralLinearGroup.map (φ : A →+* B) g) (push (φ : A →+* B) ρ) →
      ∀ p : PrimeSpectrum B, algebraMap O B l ∉ p.asIdeal →
        z A g ρ (p.comap (φ : A →+* B)) =
          z B (GeneralLinearGroup.map (φ : A →+* B) g) (push (φ : A →+* B) ρ) p) ∧
    (∀ x : Z, IsClosed ({x} : Set Z) →
      ∃ (O' E' : Type u) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
        (_ : Algebra O O') (_ : Field E') (_ : Algebra O' E') (_ : IsFractionRing O' E')
        (_ : Algebra O E') (_ : IsScalarTower O O' E')
        (ρ : G →* GL (Fin m) O') (g : GL (Fin m) E'),
        IsAdicComplete (maximalIdeal O') O' ∧ algebraMap O O' l ≠ 0 ∧
        algebraMap O O' l ∈ maximalIdeal O' ∧
        (∀ s i j, ((ρ s).val - 1) i j ∈ maximalIdeal O') ∧
        (∀ n : ℕ, IsOpen {s | ∀ i j, ((ρ s).val - 1) i j ∈ maximalIdeal O' ^ n}) ∧
        IsPt ε g (push (algebraMap O' E') ρ) ∧
        ∀ g₀ : GL (Fin m) O', SameFlag (GeneralLinearGroup.map (algebraMap O' E') g₀) g →
          z O' g₀ ρ ⊥ = x)

def CompleteDvrTrivialResidualCharacter {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (l : O)
    (ε : G →* Oˣ) : Prop :=
  IsAdicComplete (maximalIdeal O) O ∧ l ≠ 0 ∧ l ∈ maximalIdeal O ∧
    (∀ s, (ε s : O) - 1 ∈ maximalIdeal O) ∧
    ∀ n : ℕ, IsOpen {s | (ε s : O) - 1 ∈ maximalIdeal O ^ n}

end Defs

def UpperTriangularLiftUnobstructed : Prop :=
  ∀ (G E : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field E]
    [TopologicalSpace E] [IsTopologicalRing E] (m : ℕ) (ε : G →* Eˣ)
    (B A : Type u) [CommRing B] [Algebra E B] [CommRing A] [Algebra E A] (φ : B →ₐ[E] A)
    (g : GL (Fin m) A) (ρ : G →* GL (Fin m) A), Tate ε → IsArtinLocalAlgebra E B → IsArtinLocalAlgebra E A →
    Function.Surjective φ → IsPt ε g ρ → IsCanonicallyContinuous E ρ →
    ∃ (g' : GL (Fin m) B) (ρ' : G →* GL (Fin m) B), IsPt ε g' ρ' ∧ IsCanonicallyContinuous E ρ' ∧
      GeneralLinearGroup.map (φ : B →+* A) g' = g ∧ push (φ : B →+* A) ρ' = ρ

def FlagSchemeRegular : Prop :=
  ∀ (G E : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field E]
    [TopologicalSpace E] [IsTopologicalRing E] (m : ℕ) (ε : G →* Eˣ)
    (S : Type u) [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    [Algebra E (AdicCompletion (maximalIdeal S) S)], Tate ε →
    ProRep m ε (AdicCompletion (maximalIdeal S) S) →
    (∃ n : ℕ, Nonempty (AdicCompletion (maximalIdeal S) S ≃ₐ[E] MvPowerSeries (Fin n) E)) ∧
      IsRegularLocalRing S ∧ IsDomain S

def FlagSchemeConnected : Prop :=
  ∀ (G O : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (m : ℕ) (l : O) (ε : G →* Oˣ) (Z : Type u) [TopologicalSpace Z]
    [JacobsonSpace Z], CompleteDvrTrivialResidualCharacter l ε → Moduli m l ε Z → ConnectedSpace Z

def IntegralOfRegularConnected : Prop :=
  ∀ (Z : Scheme.{u}) [AlgebraicGeometry.IsNoetherian Z] [JacobsonSpace Z] [ConnectedSpace Z],
    (∀ x : Z, IsClosed ({x} : Set Z) → IsDomain (Z.presheaf.stalk x)) → IsIntegral Z

def FlagSchemeIntegral : Prop :=
  ∀ (G O : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (m : ℕ) (l : O) (ε : G →* Oˣ) (Z : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian Z] [JacobsonSpace Z] (S : Type u) [CommRing S] (J : Ideal S)
    (f : Z → PrimeSpectrum S), CompleteDvrTrivialResidualCharacter l ε → Moduli m l ε Z →
    (∀ x : Z, IsClosed ({x} : Set Z) →
      ∃ (E' : Type u) (_ : Field E') (_ : TopologicalSpace E') (_ : IsTopologicalRing E')
        (_ : Algebra O E') (_ : Algebra E' (AdicCompletion (maximalIdeal (Z.presheaf.stalk x))
          (Z.presheaf.stalk x))),
        Tate ((Units.map (algebraMap O E' : O →* E')).comp ε) ∧
        ProRep m ((Units.map (algebraMap O E' : O →* E')).comp ε)
          (AdicCompletion (maximalIdeal (Z.presheaf.stalk x)) (Z.presheaf.stalk x))) →
    Continuous f → (∀ x : Z, IsClosed ({x} : Set Z) → J ≤ (f x).asIdeal) →
    IsIntegral Z ∧ (∀ x : Z, IsClosed ({x} : Set Z) → IsRegularLocalRing (Z.presheaf.stalk x)) ∧
      ∃ P : Ideal S, P.IsPrime ∧ J ≤ P ∧ ∀ x, P ≤ (f x).asIdeal

def SameComponentOverAlgebraicClosure : Prop :=
  ∀ (E Ω T : Type u) [Field E] [Field Ω] [Algebra E Ω] [Algebra.IsAlgebraic E Ω] [CommRing T]
    [Algebra E T] (x₁ x₂ : T →ₐ[E] E),
    (∀ E' : IntermediateField E Ω, FiniteDimensional E E' → ∃ P : Ideal (E' ⊗[E] T), P.IsPrime ∧
      P ≤ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id E E') x₁) ∧
      P ≤ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id E E') x₂)) →
    ∃ P ∈ minimalPrimes (Ω ⊗[E] T),
      P ≤ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id E Ω) x₁) ∧
      P ≤ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id E Ω) x₂)

end LiftingRingComputation
