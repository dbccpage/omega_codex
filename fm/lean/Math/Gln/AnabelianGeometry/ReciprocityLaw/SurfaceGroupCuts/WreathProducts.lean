import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Wreath
open RegularWreathProduct

variable {A Q : Type} [AddCommGroup A] [Group Q]

def period (w : Multiplicative A ≀ᵣ Q) (q : Q) : A := (w.left q⁻¹).toAdd

def ofPeriods (μ : Q → A) (r : Q) : Multiplicative A ≀ᵣ Q := ⟨fun q => .ofAdd (μ q⁻¹), r⟩

variable (w w' : Multiplicative A ≀ᵣ Q) (μ : Q → A) (q r : Q)

omit [AddCommGroup A] in
@[simp] theorem period_ofPeriods : period (ofPeriods μ r) q = μ q := by simp [period, ofPeriods]

omit [AddCommGroup A] in
@[simp] theorem right_ofPeriods : (ofPeriods μ r).right = r := rfl

@[simp] theorem period_one : period (1 : Multiplicative A ≀ᵣ Q) q = 0 := rfl

@[simp] theorem period_inl : period (inl r : Multiplicative A ≀ᵣ Q) q = 0 := rfl

@[simp] theorem period_mul : period (w * w') q = period w q + period w' (q * w.right) := by
  simp [period]

@[simp] theorem period_inv : period w⁻¹ q = -period w (q * w.right⁻¹) := by simp [period]

variable {w w'}

omit [AddCommGroup A] in
theorem ext_period (hr : w.right = w'.right) (h : ∀ q, period w q = period w' q) : w = w' :=
  RegularWreathProduct.ext (funext fun q => by simpa [period] using h q⁻¹) hr

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Wreath
