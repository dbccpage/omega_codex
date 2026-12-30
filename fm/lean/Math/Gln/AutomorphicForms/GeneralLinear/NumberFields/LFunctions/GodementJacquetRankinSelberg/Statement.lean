import Mathlib

open Matrix MeasureTheory Filter
open scoped Classical

noncomputable section
namespace WeightedShifting
abbrev Mx (n : ℕ) (F : Type) : Type := Fin n → Fin n → F
variable {F : Type} [NormedField F] {n j : ℕ}

def mul (x y : Mx n F) : Mx n F := of.symm (of x * of y)
def one : Mx n F := of.symm 1
def IsTest (Φ : Mx n F → ℂ) : Prop := IsLocallyConstant Φ ∧ HasCompactSupport Φ
def Unipotent (u : Mx n F) : Prop := ∀ i k, k ≤ i → u i k = if i = k then 1 else 0
def above (u : Mx n F) : F := ∑ i, ∑ k, if i.val + 1 = k.val then u i k else 0
def firstCol (n : ℕ) (c : Fin (j + 1) → F) : Mx n F := fun i k =>
  if k.val = 0 then (if h : i.val < j + 1 then c ⟨i, h⟩ else 0) else if i = k then 1 else 0
def turn (g : Mx n F) : Mx n F := fun k i => g i.rev (-k)
def extend (c : GL (Fin n) F → ℂ) (x : Mx n F) : ℂ := if h : IsUnit (of x) then c h.unit else 0
def weighted (c : GL (Fin n) F → ℂ) (s : ℂ) (x : Mx n F) : ℂ := extend c x * Complex.exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖)
def inverted (c : GL (Fin n) F → ℂ) (g : GL (Fin n) F) : ℂ := c g⁻¹
def dualWhittaker (W : GL (Fin n) F → ℂ) (g : GL (Fin n) F) : ℂ := extend (inverted W) (turn (of.symm g.val))
def Moderate (c : GL (Fin n) F → ℂ) : Prop := ∃ (C : ℝ) (N : ℕ), ∀ g, ‖c g‖ ≤ C * max ‖of.symm g.val‖ ‖of.symm g⁻¹.val‖ ^ N

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) F) V)
def coef (l : Module.Dual ℂ V) (x : V) (g : GL (Fin n) F) : ℂ := l (π g x)
def Smooth (x : V) : Prop := IsOpen {h | π h x = x}
def coeffs : Set (GL (Fin n) F → ℂ) := {c | ∃ x l, Smooth π.dual l ∧ c = coef π l x}
structure IsModel (ψ : AddChar F ℂ) (Λ : Module.Dual ℂ V) : Prop where
  smooth x : Smooth π x
  finite (U : OpenSubgroup (GL (Fin n) F)) : FiniteDimensional ℂ (Submodule.span ℂ {x | ∀ h ∈ U, π h x = x})
  whittaker (u : GL (Fin n) F) x : Unipotent (of.symm u.val) → Λ (π u x) = ψ (above (of.symm u.val)) * Λ x
  inj x : coef π Λ x = 0 → x = 0
  moderate x : Moderate (coef π Λ x)
end

variable [MeasurableSpace F] (μ : Measure F) (ψ : AddChar F ℂ)
structure IsSelfDual (δ : Fˣ) : Prop where
  haar : μ.IsAddHaarMeasure
  small : ∃ t : Fˣ, ‖t.val‖ < 1
  norm x : ‖ψ x‖ = 1
  ker y : (∀ x, ‖x‖ ≤ 1 → ψ (x * y) = 1) ↔ ‖y‖ ≤ ‖δ.val‖
  ball (a : Fˣ) : μ.real {x | ‖x‖ ≤ ‖a.val‖} = ‖a.val‖ / √‖δ.val‖
def vec (n : ℕ) : Measure (Fin n → F) := Measure.pi fun _ => μ
def mat (n : ℕ) : Measure (Mx n F) := Measure.pi fun _ => vec μ n
def transform (Φ : Mx n F → ℂ) (y : Mx n F) : ℂ := ∫ x, Φ x * ψ (of x * of y).trace ∂mat μ n
def zeta (Φ W : Mx n F → ℂ) : ℂ := ∫ x, Φ x * W x ∂mat μ n
def rankin (j : ℕ) (W : Mx n F → ℂ) : ℂ := ∫ c, W (firstCol n c) ∂vec μ (j + 1)
def Equal (Φ : Mx n F → ℂ) (c : GL (Fin n) F → ℂ) (j : ℕ) (W : GL (Fin n) F → ℂ) : Prop := ∀ᶠ s in comap Complex.re atTop,
  Integrable (Φ * weighted c s) (mat μ n) ∧ Integrable (weighted W s ∘ firstCol n) (vec μ (j + 1)) ∧ zeta μ Φ (weighted c s) = rankin μ j (weighted W s)
def Agree (Φ : Mx n F → ℂ) (c : GL (Fin n) F → ℂ) (j j' : ℕ) (W : GL (Fin n) F → ℂ) : Prop :=
  Equal μ Φ c j W ∧ Equal μ (transform μ ψ Φ) (inverted c) j' (dualWhittaker W)

def Result : Prop := ∀ (F : Type) [NormedField F] [IsUltrametricDist F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F) ψ δ, IsSelfDual μ ψ δ →
  ∀ (n j j' : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) F) V) Λ, j + j' + 2 = n → IsModel π ψ Λ →
    (∀ x, ∃ Φ, IsTest Φ ∧ ∃ c ∈ coeffs π, Agree μ ψ Φ c j j' (coef π Λ x)) ∧ ∀ Φ, IsTest Φ → ∀ c ∈ coeffs π, ∃ x, Agree μ ψ Φ c j j' (coef π Λ x)

end WeightedShifting
