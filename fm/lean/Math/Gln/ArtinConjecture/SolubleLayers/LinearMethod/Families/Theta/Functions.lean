import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
namespace ArtinSoluble.L.Fam
open Filter Ultra Topology
open Z (Form IsSetSeq)
variable {p : ℕ} [Fact p.Prime]

structure Values (B : Base p) (W : Basic) where
  per : Bool → ℤ → ℂ_[p]
  per_ne : ∀ t k, per t k ≠ 0
  z : Roots p ℂ_[p]
  u : ∀ (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K], Bool → Chars Kˣ ℂ_[p] → ℕ → Chars Kˣ ℂ_[p] → ℂ_[p]

section
variable (B : Base p) (W : Basic) (L : LimitField p) [B.Over L.toSubgroup] (S : Set (Place p)) [h : Fact (IsLevel L.toSubgroup S)]

instance : IsFiniteZpModule p (Cl L.toSubgroup S) :=
  ⟨Fact.out, inferInstance, inferInstance, inferInstance, fun U g => (Cl.exists_pow_mem U).imp fun _ e => e g,
    (Cl.fg h.1.1).imp fun _ e => dense_iff_closure_eq.2 (congrArg SetLike.coe e)⟩

abbrev edge : Edge p (Cl L.toSubgroup S) := B.edge (toCl L.toSubgroup S)

variable {L}

def perAt (per : ℤ → ℂ_[p]) (n : ℕ) (k : ℤ) : ℂ_[p] := per k * (p : ℂ_[p]) ^ (n / 2 * (2 * k - 1).toNat)

structure IsCriticalTwistSequence (δ : Bool → ℕ → Ch L) (δ₀ : Ch L) : Prop where
  lim : ∀ t g, Tendsto (fun i => (δ t i g : ℂ_[p])) atTop (𝓝 (δ₀ g))
  alg : ∃ χ₀ k₀, IsLift B δ₀ χ₀ k₀ ∧ ∀ t i, ∃ χ k, IsLift B (δ t i) χ k ∧ Crit B W t k ∧
    Set.EqOn k k₀ (type B t) ∧ ∀ g, (p - 1 : ℤ) ∣ k g - k₀ g

def IsSharp {A : Type} [CommRing A] [IsLocalRing A] (per : Bool → ℤ → ℂ_[p]) (z : Roots p ℂ_[p]) (x : A →+* Ultra ℂ_[p]) (π : ℕ → Form) (ν : Ch L)
    (Θ : Bool → (edge B L S).𝔸 A) : Prop :=
  ∀ (δ : Bool → ℕ → Chars (Cl L.toSubgroup S) ℂ_[p]) (δ₀ : Chars (Cl L.toSubgroup S) ℂ_[p]),
    IsCriticalTwistSequence B W (fun t i => tw 1 (δ t i)) (tw 1 δ₀) → Sharp _ x z δ Θ fun t j χ => HasL B π (perAt (per t) j.factorial) S (tw ν χ)
end

namespace Values
variable {B : Base p} {W : Basic} (V : Values B W) {L : LimitField p} [B.Over L.toSubgroup] {A : Type} [CommRing A] [IsLocalRing A]

def scal (t : Bool) (ϰ : Ch L) (n : ℕ) (χ : Ch L) : ℂ_[p] := ∏ v : B.PrimesAboveP L, V.u v.K t (B.comp v.emb ϰ) n (B.comp v.emb χ)

def IsVal (π : ℕ → Form) (t : Bool) (S : Set (Place p)) (n : ℕ) (χ : Ch L) (a : Ultra ℂ_[p]) : Prop :=
  IsCrit B W t χ → HasL B π (V.per t) S χ (V.scal t (cen B L π) n χ • a)

structure IsTheta (x : A →+* Ultra ℂ_[p]) (π : ℕ → Form) (ν : Ch L) (S : Set (Place p)) [Fact (IsLevel L.toSubgroup S)] (t : Bool)
    (Θ : (edge B L S).𝔸 A) : Prop where
  overAt : OverAt _ x Θ
  val : (edge B L S).Far fun n δ => ∀ z : Roots p ℂ_[p],
    V.IsVal π t S n (tw ν ((edge B L S).θ z n * δ)) (valAt _ x Θ ((edge B L S).θ z n * δ))

variable (X : Forms B W L A) (ν : Ch L) (S : Set (Place p)) [Fact (IsLevel L.toSubgroup S)]

structure IsΘ (Θ : Bool → (edge B L S).𝔸 A) : Prop where
  fix : IsFix ν
  out : ∀ x ∈ X.pts, ∀ t, V.IsTheta x (X.π x) ν S t (Θ t)

def Θ : Bool → (edge B L S).𝔸 A := Classical.epsilon (V.IsΘ X ν S)

abbrev HasΘ : Prop := V.IsΘ X ν S (V.Θ X ν S)

variable {V X ν S} in
theorem IsΘ.hasΘ {Θ} (h : V.IsΘ X ν S Θ) : V.HasΘ X ν S := Classical.epsilon_spec ⟨Θ, h⟩

end Values
end ArtinSoluble.L.Fam
