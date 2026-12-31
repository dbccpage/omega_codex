import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.RamificationBreaks

set_option autoImplicit false

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton Filter ArtinGalois.Data
noncomputable section
namespace ArtinGalois.B8
variable {p : ℕ} [Fact p.Prime]

structure Jet (E : Cf p) (A : Type) [CommRing A] [IsLocalRing A] [Algebra E A] : Prop where
  fin : FiniteDimensional E A
  res : ∀ a : A, ∃ e : E, a - algebraMap E A e ∈ IsLocalRing.maximalIdeal A

structure DeformationOfType (E : Cf p) (A : Type) [CommRing A] [IsLocalRing A] [Algebra E A] (δ s : Qb) (F : Fld) {ι : Type} (Q : ℕ → FrobeniusTameData ι)
    (r0 : Rep p (OE E)) (d : ι → A) (ρ : (ℕ → G) → GL (Fin p) A) : Prop where
  model : ∃ (A₀ : CompleteNoetherianLocalAlgebra E) (f : A₀.R →+* A) (ρ₀ : (ℕ → G) → GL (Fin p) A₀.R),
    (∀ o : OE E, f (algebraMap (OE E) A₀.R o) = algebraMap E A ⟨o, o.2.1⟩) ∧ LimLift p δ s F Q ρ₀ ∧
    (∀ g ∈ EventuallyGaloisSequences F, ρ g = Matrix.GeneralLinearGroup.map f (ρ₀ g)) ∧
    ∀ i, ∃ e₀, IsProj (ρ₀ fun n => (Q n).φ i) e₀ ∧ (ρ fun n => (Q n).τ i).val = 1 + (d i - 1) • e₀.map f
  red : ∀ g ∈ EventuallyGaloisSequences F, ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a b, ∃ o : OE E,
    o - (r0 (g n)).val a b ∈ Ideal.span {(p : OE E) ^ j} ∧
    (ρ g).val a b - algebraMap E A ⟨o, o.2.1⟩ ∈ IsLocalRing.maximalIdeal A
  crys : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → CrysAAt E A F P fun g => ρ fun _ => g

def LemmaB8_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁,
  ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ → ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) →
  (∀ m, (Q m).Ok p m d9.F) →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A], Jet S.E A → ∀ (d : d11.gs → A), (∀ i, d i - 1 ∈ IsLocalRing.maximalIdeal A) →
  ∀ ρ ρ', DeformationOfType S.E A S.δ S.s d9.F Q r₀ d ρ → DeformationOfType S.E A S.δ S.s d9.F Q r₀ d ρ' →
    ∃ X : GL (Fin p) A, ∀ g ∈ EventuallyGaloisSequences d9.F, ρ' g = X * ρ g * th (ultralimitQuadraticCharacter S.δ g) X⁻¹


def PolExt : Prop := ∀ (N : ℕ) (Γ : Type) [Group Γ] (η : Γ →* ℤˣ) (c : Γ) (K : Type) [Field K] (A : Type) [CommRing A]
  [IsLocalRing A] [Algebra K A] (π : A →ₐ[K] K), FiniteDimensional K A → (2 : K) ≠ 0 → η c = -1 → c * c = 1 →
  ∀ (ρ : Γ → GL (Fin N) A) (r : Γ → GL (Fin N) K),
  (∀ a b, η a = 1 → η b = 1 → ρ (a * b) = ρ a * ρ b) → IsTwistedGroupHom (fun g => η g) ⊤ r →
  (∀ g, η g = 1 → Matrix.GeneralLinearGroup.map π.toRingHom (ρ g) = r g) →
  Submodule.span K ((fun g => (r g).val) '' {g | η g = 1}) = ⊤ →
  (∃ X : GL (Fin N) A, ∀ g, η g = 1 → ρ (c * g * c) = X * inverseTranspose₆ (ρ g) * X⁻¹) →
  ∃ ρ' : Γ → GL (Fin N) A, IsTwistedGroupHom (fun g => η g) ⊤ ρ' ∧ (∀ g, η g = 1 → ρ' g = ρ g) ∧
    ∀ g, Matrix.GeneralLinearGroup.map π.toRingHom (ρ' g) = r g


def ThorneAdjointSelmerVanishing : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (E : Cf p) (ι : Ql p ≃+* ℂ) (r0 : Rep p (OE E)),
  7 ≤ p → Ok δ s F → FiniteDimensional ℚ F → FiniteDimensional ℚ_[p] E → IsLift δ s F r0 → RegularReciprocity.St.IrrInf (kF δ F) (push (toPadicAlgClosure E) r0) →
  (∃ (_ : NumberField ↥(kF δ F)) (_ : NumberField.IsCMField ↥(kF δ F)) (f : RamanujanSelberg.Form ↥(kF δ F)) (h : p = f.n),
    ArtinGalois.Aut.Polarised f ∧ ArtinGalois.Aut.Belongs ι f (h ▸ push (toPadicAlgClosure E) r0)) →
  ∀ ρ : Rep p (DualNumber E), IsTwistedGroupHom (chi δ) (Gal F) ρ →
    ContinuousOn (fun g => (ρ g).val.map fun x => ((x.snd : E) : Ql p)) (Gal F) →
    (∀ g ∈ Gal F, (ρ g).val.map TrivSqZeroExt.fst = (r0 g).val.map fun o => (⟨o, o.2.1⟩ : E)) →
    UnrOff δ F (fun P => (p : Zb) ∈ P) ρ → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → CrysAAt E (DualNumber E) F P ρ) →
    ∃ X : GL (Fin p) (DualNumber E), X.val.map TrivSqZeroExt.fst = 1 ∧ ∀ g ∈ Gal F,
      (ρ g).val = X.val * (r0 g).val.map (fun o => algebraMap E (DualNumber E) ⟨o, o.2.1⟩) * (th (chi δ g) X⁻¹).val

end ArtinGalois.B8
