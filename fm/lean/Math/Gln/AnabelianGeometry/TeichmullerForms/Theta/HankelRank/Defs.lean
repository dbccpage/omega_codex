import Gln.AnabelianGeometry.TeichmullerForms.Theta.Height.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open MeasureTheory Filter Topology Nil

variable (p : ℕ) [Fact p.Prime] {U : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]

structure IsMoment (h : U → Qbar) : Prop where
  height : FiniteJointHeight h
  mixtures : ∃ (c : Embedding → ℝ) (s : Set Embedding), Integrable c ∧ (∀ᵐ σ, σ ∈ s) ∧
    AreMixtures p fun (σ : s) y => Real.exp (-c σ) * σ.1 (h y)

inductive IsFraction : (U → Qbar) → Prop
  | of_isMoment {h} : IsMoment p h → IsFraction h
  | add {f g} : IsFraction f → IsFraction g → IsFraction fun y => f y + g y
  | mul {f g} : IsFraction f → IsFraction g → IsFraction fun y => f y * g y
  | inv {f} : IsFraction f → IsFraction fun y => (f y)⁻¹

def HasLimit (σ : Embedding) (f : U → Qbar) (G : U → ℂ) : Prop :=
  Tendsto (fun y => σ (f y) - G y) (conull U) (𝓝 0)

def BoundedInDensity {Γ : Type*} [AddCommGroup Γ] (F : Γ → ℂ) : Prop :=
  ∀ δ > 0, ∃ (C : ℝ) (A : Sample Γ), ∀ y, A.avg (fun a => if ‖F (y + a)‖ ≤ C then (0 : ℝ) else 1) ≤ δ

def IsRatioAt (σ : Embedding) (ζ : U → Qbar) : Prop :=
  ∃ (ω : Curvature p U) (F G : U → ℂ), IsNilsequence ω F ∧ IsNilsequence ω G ∧ G ≠ 0 ∧
    Tendsto (fun y => σ (ζ y) * G y - F y) (conull U) (𝓝 0)

variable {ι J : Type}

variable (U J) in
abbrev ArraySpace (I : ℕ) : Type := (J → U) × (Fin I → U) × (Fin I → U)

def arrayPoint {I : ℕ} (n : Fin I × Fin I) (j : J) (z : ArraySpace U J I) : U :=
  z.1 j + z.2.1 n.1 + z.2.2 n.2

def HasRelation [Fintype ι] [DecidableEq ι] (h : ι → U → Qbar) (j : ι → J) : Prop :=
  ∃ (I : ℕ) (q : (Fin I × Fin I → ι) → Qbar), q ≠ 0 ∧ ∀ᶠ z in conull (ArraySpace U J I),
    ∑ μ, q μ * ∏ n, h (μ n) (arrayPoint n (j (μ n)) z) = 0

def HasAdditionTheorem (ζ : U → Qbar) : Prop :=
  ∃ A B : MvPolynomial (U ⊕ U) Qbar, ∀ᶠ z in conull (U × U),
    let v := Sum.elim (fun a => ζ (z.1 + a)) fun b => ζ (z.2 + b)
    B.eval v ≠ 0 ∧ ζ (z.1 + z.2) = A.eval v / B.eval v

end MainClauses.AnabelianReciprocity.Forms.Theta
