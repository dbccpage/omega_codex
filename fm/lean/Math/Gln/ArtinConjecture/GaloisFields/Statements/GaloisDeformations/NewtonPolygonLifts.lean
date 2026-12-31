import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.Obstructions.NewtonMethod
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift Filter
noncomputable section
namespace ArtinGalois.Newton
variable {p : ℕ} [Fact p.Prime]
def pa (p i : ℕ) {B : Type} [CommRing B] (𝔞 : Ideal B) : Ideal B := Ideal.span {(p : B) ^ i} * 𝔞
theorem pa_add_le_span_pow (p i j : ℕ) {B : Type} [CommRing B] (𝔞 : Ideal B) : pa p (i + j) 𝔞 ≤ Ideal.span {(p : B) ^ i} :=
  Ideal.mul_le_left.trans (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_add_right i j)))

structure NewtonLiftingData (p : ℕ) [Fact p.Prime] where
  E : Cf p
  δ : Qb
  s : Qb
  F₀ : Fld
  F : Fld
  W : Fld
  V : Finset (Ideal Zb)
  B : CompleteNoetherianLocalAlgebra E
  𝔞 : Ideal B.R
  ρl : Ideal Zb → Rep p B.R
  ν : ℕ
  r' : Rep p (B.R ⧸ pa p (2 * ν + 1 + 2 * ν) 𝔞)
  fd : FiniteDimensional ℚ_[p] E
  fd0 : FiniteDimensional ℚ F₀
  le : F₀ ≤ F
  pl : Places p δ s F₀ V
  loc : ∀ P ∈ V, IsHom (loc (kF δ F₀) P) (ρl P) ∧ Cont (loc (kF δ F₀) P) (Ring.jacobson B.R) (ρl P)
  lift : IsLift δ s F r'
  unr : UnrOff δ F (fun P => (p : Zb) ∈ P) r'
  std : Std δ F₀ F V ρl (Ideal.Quotient.mk _) r'
  mod : Mod p (2 * ν + 1) ν δ s F W (push (Ideal.Quotient.factor (pa_add_le_span_pow p (2 * ν + 1) (2 * ν) 𝔞)) r')
namespace NewtonLiftingData
variable (S : NewtonLiftingData p)
def m : ℕ := 2 * S.ν + 1
def rb : Rep p (S.B.R ⧸ Ideal.span {(p : S.B.R) ^ (2 * S.ν + 1)}) :=
  push (Ideal.Quotient.factor (pa_add_le_span_pow p (2 * S.ν + 1) (2 * S.ν) S.𝔞)) S.r'
def Full {ι : Type} (φ : ι → G) : Prop := Newton.Full p S.m S.δ S.s S.F S.W S.rb φ
structure IsTameProjectorLift {ι : Type} (Q : FrobeniusTameData ι) (J : Ideal S.B.R) (ρ : Rep p (S.B.R ⧸ J)) : Prop where
  lift : IsLift S.δ S.s S.F ρ
  unr : UnrOff S.δ S.F (Q.S p S.F) ρ
  std : Std S.δ S.F₀ S.F S.V S.ρl (Ideal.Quotient.mk J) ρ
  loc : ∀ i, ∃ d : S.B.R, d - 1 ∈ pa p S.m S.𝔞 ∧ IsTameProjectorForm (ρ (Q.φ i)) (ρ (Q.τ i)) (Ideal.Quotient.mk J d)
end NewtonLiftingData

def PropB7_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : NewtonLiftingData p) (n : ℕ) (ι : Type) [Finite ι] (Q : FrobeniusTameData ι) (𝔟 : Ideal S.B.R),
  S.m + 2 * S.ν ≤ n → Q.Ok p n S.F → S.Full Q.φ → 𝔟 ≤ S.𝔞 → Module.Finite (OE S.E) (S.B.R ⧸ 𝔟) →
  Module.Free (OE S.E) (S.B.R ⧸ 𝔟) →
  ∃ ρ : Rep p (S.B.R ⧸ (𝔟 ⊔ pa p n S.𝔞)), S.IsTameProjectorLift Q _ ρ ∧ Agree (Gal S.F) _ _ (𝔟 ⊔ pa p S.m S.𝔞) ρ S.r'

def EventuallyGaloisSequences (F : Fld) : Subgroup (ℕ → G) where
  carrier := {g | ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), g n ∈ Gal F}
  one_mem' := Eventually.of_forall fun _ => one_mem _
  mul_mem' ha hb := (ha.and hb).mono fun _ h => mul_mem h.1 h.2
  inv_mem' ha := ha.mono fun _ h => inv_mem h
def ultralimitQuadraticCharacter (x : Qb) (g : ℕ → G) : ℤˣ := if ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), g n x = x then 1 else -1
structure LimLift (p : ℕ) {N : ℕ} {A ι : Type} [CommRing A] (δ s : Qb) (F : Fld) (Q : ℕ → FrobeniusTameData ι)
    (ρ : (ℕ → G) → GL (Fin N) A) : Prop where
  hom : IsTwistedGroupHom (ultralimitQuadraticCharacter δ) (EventuallyGaloisSequences F) ρ
  lev : ∀ j : ℕ, ∃ σ : ℕ → Rep N (A ⧸ Ring.jacobson A ^ j),
    (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), IsLift δ s F (σ n) ∧ UnrOff δ F ((Q n).S p F) (σ n)) ∧
    ∀ g ∈ EventuallyGaloisSequences F, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk _) (ρ g) = σ n (g n)
def LimAt {N : ℕ} {A : Type} [CommRing A] {E : Cf p} (F : Fld) (ρ : (ℕ → G) → GL (Fin N) A) (x : A →+* OE E)
    (r : Rep N (OE E)) : Prop := ∀ g ∈ EventuallyGaloisSequences F, ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
  Cong (Ideal.span {(p : OE E) ^ j}) ((ρ g).val.map x) (r (g n)).val
structure IsLink (S : NewtonLiftingData p) (x₀ x₁ : S.B.R →ₐ[OE S.E] OE S.E) (r₀ r₁ : Rep p (OE S.E)) {ι : Type} (Q : ℕ → FrobeniusTameData ι)
    (ρ : (ℕ → G) → GL (Fin p) S.B.R) : Prop where
  lim : LimLift p S.δ S.s S.F Q ρ
  at0 : LimAt S.F ρ (x₀ : S.B.R →+* OE S.E) r₀
  at1 : LimAt S.F ρ (x₁ : S.B.R →+* OE S.E) r₁
  std : Std S.δ S.F₀ S.F S.V S.ρl (RingHom.id _) fun g => ρ fun _ => g
  loc : ∀ i, ∃ d, d - 1 ∈ S.𝔞 ∧ IsTameProjectorForm (ρ fun n => (Q n).φ i) (ρ fun n => (Q n).τ i) d
structure Pts (S : NewtonLiftingData p) (x₀ x₁ : S.B.R →ₐ[OE S.E] OE S.E) (r₀ r₁ : Rep p (OE S.E)) : Prop where
  dom : IsDomain S.B.R
  ker : S.𝔞 = RingHom.ker x₀ ⊓ RingHom.ker x₁
  onto : ∀ a b : OE S.E, rs S.E a = rs S.E b → ∃ d, x₀ d = a ∧ x₁ d = b
  at0 : AtPt (Gal S.F) _ S.r' (x₀ : S.B.R →+* OE S.E) r₀
  at1 : AtPt (Gal S.F) _ S.r' (x₁ : S.B.R →+* OE S.E) r₁
def TheoremB7_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : NewtonLiftingData p) x₀ x₁ r₀ r₁ (ι : Type) [Finite ι] (Q : ℕ → FrobeniusTameData ι),
  Pts S x₀ x₁ r₀ r₁ → (∀ᶠ n in atTop, (Q n).Ok p n S.F ∧ S.Full (Q n).φ) → ∃ ρ, IsLink S x₀ x₁ r₀ r₁ Q ρ
end ArtinGalois.Newton
