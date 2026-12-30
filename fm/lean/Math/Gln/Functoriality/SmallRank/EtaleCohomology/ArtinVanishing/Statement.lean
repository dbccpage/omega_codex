import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory

def TDu {κ : Type} [Field κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) (d : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (x : Sp Ω ⟶ X), x ≫ f = specMapOfRingHom₂ (algebraMap κ Ω) → IsPreimmersion x →
    Algebra.trdeg κ Ω ≤ d

def AffSt : Prop :=
  ∀ {κ : Type} [Field κ] {A : SmallScheme₂} {m : ℕ} {a : A ⟶ Sp κ} {t : Fin m → Γ(A, ⊤)}, IsAff a t →
    IsAffine A ∧ LocallyOfFiniteType a ∧ TDu a m

def ProEtBCSt : Prop :=
  ∀ {T S S' T' : SmallScheme₂} {s : T ⟶ S} {g : S' ⟶ S} {s' : T' ⟶ S'} {g' : T' ⟶ T}, IsProEt s → IsPullback g' s' s g →
    IsProEt s'

def ProEtFieldSt : Prop :=
  ∀ {S : SmallScheme₂} [IsIntegral S] (A : Type) [CommRing A] [IsLocalRing A] (s : Sp A ⟶ S), IsProEt s →
    s (IsLocalRing.closedPoint A) = genericPoint S → IsField A

def RadSt : Prop :=
  ∀ (ℓ K : Type) [Field ℓ] [IsSepClosed ℓ] [Field K] [Algebra ℓ K] [Algebra.IsAlgebraic ℓ K],
    IsIntegralHom (specMapOfRingHom₂ (algebraMap ℓ K)) ∧ UniversallyInjective (specMapOfRingHom₂ (algebraMap ℓ K)) ∧
      Surjective (specMapOfRingHom₂ (algebraMap ℓ K))

def EtaleTrdegBound : Prop :=
  ∀ {κ : Type} [Field κ] {X V : SmallScheme₂} (f : X ⟶ Sp κ) (e : V ⟶ X) [LocallyQuasiFinite e] (d : ℕ), TDu f d →
    TDu (e ≫ f) d

def GenericFibreTrdegBound : Prop :=
  ∀ {κ : Type} [Field κ] (c : ℕ) {V : SmallScheme₂} (f : V ⟶ Sp κ) (h : V ⟶ Sp (Polynomial κ)),
    h ≫ specMapOfRingHom₂ (algebraMap κ (Polynomial κ)) = f → TDu f (c + 1) → ∀ (Ω : Type) [Field Ω] [Algebra (RatFunc κ) Ω],
    TDu (pullback.snd h (specMapOfRingHom₂ ((algebraMap (RatFunc κ) Ω).comp (algebraMap (Polynomial κ) (RatFunc κ))))) c

def KPushSt : Prop :=
  ∀ (κ : Type) [Field κ] (A : Type) [CommRing A] [IsLocalRing A] [Algebra (Polynomial κ) A],
    algebraMap (Polynomial κ) A Polynomial.X ∈ IsLocalRing.maximalIdeal A →
    ∃ _ : Algebra (RatFunc κ) (Localization.Away (algebraMap (Polynomial κ) A Polynomial.X)),
      ∃ _ : IsScalarTower (Polynomial κ) (RatFunc κ) (Localization.Away (algebraMap (Polynomial κ) A Polynomial.X)),
      Algebra.IsPushout (Polynomial κ) (RatFunc κ) A (Localization.Away (algebraMap (Polynomial κ) A Polynomial.X))

end EtaleCohomologyTheory
