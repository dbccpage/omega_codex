import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Statements
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Chart.Residue

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model
open Matrix ProP.Family
open ProP.Count (Mat)
open ProP.Comparison (BoundedBy evalAt)

variable (ι : ℂ ≃+* ℂ_[2])

def FormsAreBasis : Prop := ∀ (g : ℕ) (Ω : Mat g ℂ), IsPeriodMatrix Ω →
  Function.Injective (thetaForm Ω) ∧ LinearMap.range (thetaForm Ω) = ofDegree Ω 1

def LefschetzImmersionAtOrigin₂ : Prop := ∀ (g : ℕ) (Ω : Mat g ℂ) v (c : ℂ), IsPeriodMatrix Ω →
  (∀ s, fderiv ℂ (thetaForm Ω s) 0 v = c * thetaForm Ω s 0) → periods Ω *ᵥ v = 0

section
open MvPolynomial
variable {g : ℕ} (Ω : Mat g ℂ)

def Generates {κ : Type} (w : κ → (Fin (g + g) → ℂ) → ℂ) : Prop :=
  ∀ f, f ∈ Submodule.span (Charts.integers ι) (Set.range w) ↔ f ∈ ofDegree Ω 1 ∧ SupLE ι 1 f

structure HasCoordinates : Prop where
  interpolation : ∀ (k l : ℕ) [Fact l.Prime], l ≠ 2 →
    ∃ (n a : ℕ) (t : Fin n → Fin (g + g) → ℤ_[l]) (e : Fin n → (Fin (g + g) → ℂ) → ℂ),
      (∀ i, e i ∈ ofDegree Ω k ∧ SupLE ι 1 (e i)) ∧ ∀ f ∈ ofDegree Ω k, ∑ i, f (labelPoint a (t i)) • e i = f
  generators : ∃ (n : ℕ) (s : Fin n → Quarter g → ℂ), Generates ι Ω fun i => thetaForm Ω (s i)
  unit : ∀ x, ∃ s, SupLE ι 1 (thetaForm Ω s) ∧ thetaForm Ω s (toComplex x) = 1
  even : ∃ s, SupLE ι 1 (thetaForm Ω s) ∧ thetaForm Ω s 0 = 1 ∧ (thetaForm Ω s).Even
  generation : ∀ (κ : Type) (w : κ → _), Generates ι Ω w → ∀ k, ∀ f ∈ ofDegree Ω k, SupLE ι 1 f →
    ∃ (n : ℕ) (P Q : MvPolynomial κ (Charts.integers ι)), P.IsHomogeneous (n + k) ∧ Q.IsHomogeneous n ∧
      aeval w Q 0 = 1 ∧ aeval w Q * f = aeval w P
  jacobian : ∀ (κ : Type) [Fintype κ] (w : κ → _), Generates ι Ω w → ∀ c : κ → ℂ, (∀ i, ‖ι (c i)‖ ≤ 1) →
    (∑ i, c i • w i) 0 = 0 → fderiv ℂ (∑ i, c i • w i) 0 = 0 →
    ∃ (n : ℕ) (P : MvPolynomial κ (Charts.integers ι)), P.IsHomogeneous n ∧ aeval w P = 0 ∧
      ∀ i, aeval w (pderiv i P) 0 = c i
  difference : ∀ (κ : Type) (w : κ → _), Generates ι Ω w → ∀ x y (c : ℂ),
    (∀ i, ‖ι (w i (toComplex x) - c * w i (toComplex y))‖ < 1) → ReducesToZero ι Ω (x - y)

end

def CoordinatesExist : Prop := ∀ (g : ℕ) (Ω : Mat g ℂ), IsPeriodMatrix Ω →
  GoodReduction (ι : ℂ →+* ℂ_[2]) Ω → HasCoordinates ι Ω

def ParametersGiveModels : Prop := ∀ (g : ℕ) (Ω : Mat g ℂ) r, IsPeriodMatrix Ω →
  GoodReduction (ι : ℂ →+* ℂ_[2]) Ω → AreParameters ι Ω r → ∃ M : Model ι Ω, M.r = r

def GeneratorsAreAlgebraic : Prop := ∀ (g : ℕ) (Ω : Mat g ℂ), IsPeriodMatrix Ω →
  GoodReduction (ι : ℂ →+* ℂ_[2]) Ω → ∀ β, null Ω β ≠ 0 → ∃ (n : ℕ) (s : Fin n → Quarter g → ℂ),
    (∀ i β', IsAlgebraic ℚ (s i β' * null Ω β)) ∧ Generates ι Ω fun i => thetaForm Ω (s i)

def JetsAreRational : Prop := ∀ (g : ℕ) (Ω : Mat g ℂ) (M : Model ι Ω) K, M.IsOver K →
  ∀ s, (∀ β β', ι (s β * null Ω β') ∈ K) → ∀ d, ι ((frameGerm M.per (thetaForm Ω s)).coeff d) ∈ K

structure HasSeries {ι} {g : ℕ} {Ω : Mat g ℂ} (M : Model ι Ω) : Prop where
  boundedBy : ∀ k C, ∀ f ∈ ofDegree Ω k, SupLE ι C f → BoundedBy C (M.quotient f (M.form none ^ k))
  norm : ∀ x, ReducesToZero ι Ω x → ‖M.point x‖ < 1 ∧ ‖ι (M.form none (toComplex x))‖ = 1
  evalAt_eq : ∀ x, ReducesToZero ι Ω x → ∀ k, ∀ f ∈ ofDegree Ω k,
    evalAt (M.point x) (M.quotient f (M.form none ^ k)) = ι (f (toComplex x) / M.form none (toComplex x) ^ k)

def ModelsHaveSeries : Prop := ∀ (g : ℕ) (Ω : Mat g ℂ) (M : Model ι Ω), HasSeries M

def CongruencesRepresent : Prop :=
  ∀ (g l : ℕ) [Fact l.Prime] (Ω Ω' : Mat g ℂ) (M : Model ι Ω) (M' : Model ι Ω') (γ : Mat (g + g) ℤ_[l])
    (c : ℕ → (Fin (g + g) → ℤ_[l]) → ℂ), l ≠ 2 → (∀ a t, ‖ι (c a t)‖ = 1) →
    letI R s s' := ∀ a t,
      ‖ι (thetaForm Ω s (labelPoint a t) - c a t * thetaForm Ω' s' (labelPoint a (γ *ᵥ t)))‖ < 1
    (∀ j, R (M.r j) (M'.r j)) → (∀ s', SupLE ι 1 (thetaForm Ω' s') → ∃ s, SupLE ι 1 (thetaForm Ω s) ∧ R s s') →
    M.Represents M' γ MvPowerSeries.X

end MainClauses.AnabelianReciprocity.ProP.Two.Model
