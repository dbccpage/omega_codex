import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Transport
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.System

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Matrix MvPowerSeries ProP.Family
open ProP.Count (Mat firstKind)
open ProP.Comparison (ThetaSystem ThetaLaw BoundedBy)

variable {d g g' : ℕ} (ι : ℂ ≃+* ℂ_[2]) (Ω : Mat g ℂ)

namespace Model

def toComplex : (Fin d → ℚ) →+ Fin d → ℂ := .mk' (fun x i => x i) fun x y => by ext; simp

def cocycle (B : Mat d ℤ) (a x : Fin d → ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (a ⬝ᵥ B.map Int.cast *ᵥ x))

def thetaFunctions (B : Mat (g + g) ℤ) : Submodule ℂ ((Fin (g + g) → ℂ) → ℂ) where
  carrier := {f | (∀ x, AnalyticAt ℂ f x) ∧
    (∀ v, periods Ω *ᵥ v = 0 → ∀ x, f (x + v) = cocycle B v x * f x) ∧
    ∀ (n : Fin (g + g) → ℤ) x, cocycle B (fun i => 4 * n i) x * f (x + fun i => (4 * n i : ℂ)) = f x}
  zero_mem' := ⟨fun _ => analyticAt_const, by simp⟩
  add_mem' h k := ⟨fun x => (h.1 x).add (k.1 x), fun v hv x => by simp [h.2.1 v hv, k.2.1 v hv, mul_add],
    fun n x => by simp [mul_add, h.2.2, k.2.2]⟩
  smul_mem' c f h := ⟨fun x => (h.1 x).const_smul, fun v hv x => by simp [h.2.1 v hv, mul_left_comm],
    fun n x => by simp [mul_left_comm _ c, h.2.2]⟩

abbrev ofDegree (k : ℕ) := thetaFunctions Ω (k • riemannForm ℤ g)

def thetaForm : (Quarter g → ℂ) →ₗ[ℂ] (Fin (g + g) → ℂ) → ℂ :=
  Fintype.linearCombination ℂ (thetaGerm Ω 1 0)

def SupLE (C : ℝ) (f : (Fin d → ℂ) → ℂ) : Prop := ∀ x, ‖ι (f (toComplex x))‖ ≤ C

def ReducesToZero (x : Fin (g + g) → ℚ) : Prop :=
  ∀ s, SupLE ι 1 (thetaForm Ω s) → thetaForm Ω s 0 = 0 → ‖ι (thetaForm Ω s (toComplex x))‖ < 1

variable (r : Option (Fin g) → Quarter g → ℂ) (per : Mat (g + g) ℂ)

structure AreParameters : Prop where
  value : ∀ j, thetaForm Ω (r j) 0 = if j = none then 1 else 0
  even : (thetaForm Ω (r none)).Even
  integral : ∀ j, SupLE ι 1 (thetaForm Ω (r j))
  span : ∀ s, SupLE ι 1 (thetaForm Ω s) → thetaForm Ω s 0 = 0 → ∃ c : Fin g → ℂ,
    (∀ a, ‖ι (c a)‖ ≤ 1) ∧ fderiv ℂ (thetaForm Ω (s - ∑ a, c a • r (some a))) 0 = 0

def recentre (j : Option (Fin g)) : Quarter g → ℂ :=
  (r none ⬝ᵥ null Ω)⁻¹ •
    j.elim (r none) fun a => r (some a) - (r (some a) ⬝ᵥ null Ω / r none ⬝ᵥ null Ω) • r none

def frameGerm (f : (Fin (g + g) → ℂ) → ℂ) : MvPowerSeries (Fin g) ℂ :=
  MumfordTateTateForms.tc fun z => f (per⁻¹ *ᵥ Fin.append z 0)

structure IsNormalFrame : Prop where
  legendre : perᵀ * riemannForm ℂ g * per = (2 * Real.pi * Complex.I : ℂ) • riemannForm ℂ g
  filtration : ∃ A : Mat g ℂ, IsUnit A ∧ firstKind per = A * periods Ω
  value : ∀ j, constantCoeff (frameGerm per (thetaForm Ω (r j))) = if j = none then 1 else 0
  deriv : ∀ j k, constantCoeff (pderiv k (frameGerm per (thetaForm Ω (r j)))) = if j = some k then 1 else 0
  hessian : ∀ k k', constantCoeff (pderiv k (pderiv k' (frameGerm per (thetaForm Ω (r none))))) = 0

end Model

structure Model where
  r : Option (Fin g) → Quarter g → ℂ
  per : Mat (g + g) ℂ
  isPeriodMatrix : IsPeriodMatrix Ω
  good : GoodReduction (ι : ℂ →+* ℂ_[2]) Ω
  parameters : Model.AreParameters ι Ω r
  frame : Model.IsNormalFrame Ω r per

namespace Model
variable {ι Ω} {Ω' : Mat g' ℂ} (M : Model ι Ω) (M' : Model ι Ω')

def form (j : Option (Fin g)) : (Fin (g + g) → ℂ) → ℂ := thetaForm Ω (M.r j)

def system : ThetaSystem ℂ_[2] (Option (Fin g)) g where
  theta j := map (ι : ℂ →+* ℂ_[2]) (frameGerm M.per (M.form j))
  weight j i := if j = i then 1 else 0

theorem system_form (j) : M.system.form j = map (ι : ℂ →+* ℂ_[2]) (frameGerm M.per (M.form j)) := by
  simp [ThetaSystem.form, system, -Fintype.sum_option]

theorem isNormalised : M.system.IsNormalised :=
  ⟨fun j => by simp [system_form, form, M.frame.value],
    fun j k => by simp [system_form, form, ← ProP.Comparison.Model.map_pderiv, M.frame.deriv]⟩

def law : ThetaLaw ℂ_[2] g := M.isNormalised.law

def series (f : (Fin (g + g) → ℂ) → ℂ) : MvPowerSeries (Fin g) ℂ_[2] :=
  M.isNormalised.isTangent.expand (map (ι : ℂ →+* ℂ_[2]) (frameGerm M.per f))

def quotient (f u : (Fin (g + g) → ℂ) → ℂ) : MvPowerSeries (Fin g) ℂ_[2] := M.series f * (M.series u)⁻¹

def integrals (i : Fin (g + g)) : MvPowerSeries (Fin g) ℂ_[2] := ∑ j, ι (M.per⁻¹ i j) • M.law.quasiLog j

def point (x : Fin (g + g) → ℚ) (a : Fin g) : ℂ_[2] :=
  ι (M.form (some a) (toComplex x) / M.form none (toComplex x))

def mapSeries (φ : Matrix (Fin (g' + g')) (Fin (g + g)) ℤ) (a : Fin g') : MvPowerSeries (Fin g) ℂ_[2] :=
  M.quotient (fun x => M'.form (some a) (φ.map Int.cast *ᵥ x)) fun x => M'.form none (φ.map Int.cast *ᵥ x)

def IsOver (K : IntermediateField ℚ_[2] ℂ_[2]) : Prop :=
  (∀ ζ : ℂ, ζ ^ 32 = 1 → ι ζ ∈ K) ∧ ∀ j β β', ι (M.r j β * null Ω β') ∈ K

def Conjugates {Ω' : Mat g ℂ} (σ : ℂ ≃+* ℂ) (M' : Model ι Ω') : Prop :=
  IsConjugate σ Ω Ω' ∧ ∀ j β β', σ (M.r j β * null Ω β') = M'.r j β * null Ω' β'

variable {l : ℕ} [Fact l.Prime]

def labelPoint (a : ℕ) (t : Fin d → ℤ_[l]) : Fin d → ℂ :=
  toComplex fun i => 8 * (PadicInt.toZModPow a (t i)).val / l ^ a

def HasExpansion (f : ℕ → (Fin (g + g) → ℤ_[l]) → ℂ) (h : MvPowerSeries (Fin g) ℂ_[2]) : Prop :=
  ∃ k, ∃ s ∈ ofDegree Ω k, ∃ u ∈ ofDegree Ω k, SupLE ι 1 s ∧ SupLE ι 1 u ∧ u 0 = 1 ∧
    (∃ ρ < 1, BoundedBy ρ (h - M.quotient s u)) ∧
    ∀ a t, ‖ι (u (labelPoint a t))‖ = 1 → ‖ι (f a t - s (labelPoint a t) / u (labelPoint a t))‖ < 1

structure Represents (γ : Matrix (Fin (g' + g')) (Fin (g + g)) ℤ_[l])
    (ψ : Fin g' → MvPowerSeries (Fin g) ℂ_[2]) : Prop where
  constantCoeff_eq : ∀ a, constantCoeff (ψ a) = 0
  integral : ∀ a, BoundedBy 1 (ψ a)
  pullback : ∀ f h, M'.HasExpansion f h → M.HasExpansion (fun a t => f a (γ *ᵥ t)) (subst ψ h)

end Model
end MainClauses.AnabelianReciprocity.ProP.Two
