import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.Ring
noncomputable section
namespace ArtinSoluble.G
open IsLocalRing
variable {p d : ℕ} [Fact p.Prime]

structure Values (A : R.SliceRing p d) where
  O : Type
  Ω : Type
  κ : Type
  [commRing : CommRing O]
  [isDomain : IsDomain O]
  [valuationRing : ValuationRing O]
  [charZero : CharZero O]
  [algebra : Algebra A.Λ O]
  [fieldΩ : Field Ω]
  [algebraΩ : Algebra O Ω]
  [isFractionRing : IsFractionRing O Ω]
  [charZeroΩ : CharZero Ω]
  [isAlgClosedΩ : IsAlgClosed Ω]
  [uncountableΩ : Uncountable Ω]
  [fieldκ : Field κ]
  [charP : CharP κ p]
  [isAlgClosedκ : IsAlgClosed κ]
  [uncountableκ : Uncountable κ]
  red : O →+* κ
  red_surjective : Function.Surjective red
  isUnit_iff : ∀ x, IsUnit x ↔ red x ≠ 0
  injective : Function.Injective (algebraMap A.Λ O)
  red_algebraMap : ∀ a, red (algebraMap A.Λ O a) = 0 ↔ a ∈ A.𝔓
  dvd_pow : ∀ x : O, x ≠ 0 → ∃ k : ℕ, x ∣ (p : O) ^ k
  Small : Subalgebra A.Λ O → Prop
  cnl : ∀ {R}, Small R → CA.IsCNL R
  isLocalHom : ∀ {R}, Small R → IsLocalHom (algebraMap A.Λ R)
  residue : ∀ {R}, Small R → ∀ x : R, ∃ a, ¬ IsUnit (x - algebraMap A.Λ R a)
  directed : ∀ {R R'}, Small R → Small R' → ∃ R'', Small R'' ∧ R ≤ R'' ∧ R' ≤ R''
  integral : ∀ x : O, IsIntegral A.Λ x → ∃ R, Small R ∧ x ∈ R
  gauss : ∀ {R}, Small R → ∀ (σ : Type) [Finite σ], ∃ j : MvPowerSeries σ R →+* O, (∀ r, j (.C r) = r) ∧
    (∃ R', Small R' ∧ ∀ f, j f ∈ R') ∧ ∀ x f, x ∣ j f ↔ ∀ n, x ∣ (f.coeff n : R)
  gauss_stable : ∀ {R}, Small R → ∀ (σ : Type) [Finite σ], ∃ t : σ → O, ∀ s : Finset O, (∀ z ∈ s, IsIntegral A.Λ z) →
    ∃ R₁, Small R₁ ∧ R ≤ R₁ ∧ (∀ z ∈ s, z ∈ R₁) ∧ ∃ j : MvPowerSeries σ R₁ →+* O, (∀ i, j (.X i) = t i) ∧ (∀ r, j (.C r) = r) ∧
      (∃ R', Small R' ∧ ∀ f, j f ∈ R') ∧ ∀ x f, x ∣ j f ↔ ∀ n, x ∣ (f.coeff n : R₁)

namespace Values
attribute [instance] commRing isDomain valuationRing charZero algebra fieldΩ algebraΩ isFractionRing charZeroΩ isAlgClosedΩ
  uncountableΩ fieldκ charP isAlgClosedκ uncountableκ
variable {A : R.SliceRing p d} (V : Values A)

abbrev inc : V.O →+* V.Ω := algebraMap V.O V.Ω

theorem inc_injective : Function.Injective V.inc := IsFractionRing.injective _ _

def bar : A.Λbar →+* V.κ := Ideal.Quotient.lift _ (V.red.comp (algebraMap A.Λ V.O)) fun a => (V.red_algebraMap a).2

def OneUnit (u : V.O) : Prop := ∃ R, V.Small R ∧ ∃ x : R, ¬ IsUnit x ∧ u = 1 + x

end Values
end ArtinSoluble.G
