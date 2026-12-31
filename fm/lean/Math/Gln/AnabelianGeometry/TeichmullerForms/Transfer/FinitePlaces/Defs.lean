import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
open Filter
open scoped Pointwise

variable {W : Type} [Field W] [Algebra Qbar W] {d : ℕ} (v : AbsoluteValue Qbar ℝ) (x : Fin d → W)

structure IsAbove (ℓ : ℕ) : Prop where
  prime : ℓ.Prime
  isNonarchimedean : IsNonarchimedean v
  apply_eq : v ℓ = (ℓ : ℝ)⁻¹

def polynomials : Subring W := .closure (algebraMap Qbar W '' {c | v c ≤ 1} ∪ Set.range x)

def integers : Subring W := (integralClosure (polynomials v x) W).toSubring

def regular : Subalgebra Qbar W :=
  (integralClosure (Algebra.adjoin Qbar (Set.range x)) W).restrictScalars Qbar

def degreeLE (j : ℕ) : Submodule Qbar W := sections ⊤ (insert 1 (Set.range x) ^ j)

def PoleLE (j : ℕ) (δ : W) : Prop :=
  ∀ m, ∀ b ∈ degreeLE x m, b * δ ∈ regular x → b * δ ∈ degreeLE x (m + j)

def InPolydisc (R : ℝ) (z : Point W) : Prop := ∀ i, x i ∈ z.ring ∧ v (z (x i)) ≤ R

structure IsGauss (w : AbsoluteValue W ℝ) : Prop where
  isNonarchimedean : IsNonarchimedean w
  apply_aeval : ∀ Q : MvPolynomial (Fin d) Qbar, w (MvPolynomial.aeval x Q) = ⨆ α, v (Q.coeff α)

def GaussLE (c : ℝ) (δ : W) : Prop := ∀ w, IsGauss v x w → w δ ≤ c

def trace : W →ₗ[Qbar] W :=
  (IntermediateField.adjoin Qbar (Set.range x)).val.toLinearMap ∘ₗ
    (Algebra.trace (IntermediateField.adjoin Qbar (Set.range x)) W).restrictScalars Qbar

def traceDual : Submodule Qbar W :=
  ⨅ b ∈ regular x, (Algebra.adjoin Qbar (Set.range x)).toSubmodule.comap
    (trace x ∘ₗ LinearMap.mulLeft Qbar b)

def InDifferent (Δ : W) : Prop :=
  ∃ (n : ℕ) (f g : Fin n → W), (∀ k, f k ∈ regular x ∧ g k ∈ regular x) ∧
    ∀ δ, Δ * δ = ∑ k, f k * trace x (g k * δ)

section closure
variable (Ω : Type) [Field Ω] [Algebra Qbar Ω] [Algebra W Ω]

def bounded : Filter (Ω →ₗ[W] W) :=
  ⨅ s ∈ integers v (algebraMap W Ω ∘ x), 𝓟 {ρ | trace x (ρ s) ∈ polynomials v x}

def ofDegree (j : ℕ) : Filter (Ω →ₗ[W] W) :=
  ⨅ (s : Ω) (q : ℕ) (m : ℕ) (_ : 0 < q) (_ : s ^ q ∈ degreeLE (algebraMap W Ω ∘ x) m),
    𝓟 {ρ | ∃ Q : MvPolynomial (Fin d) Qbar, Q.totalDegree ≤ m / q + j ∧
      MvPolynomial.aeval x Q = trace x (ρ s)}

def traces (j : ℕ) : Filter (Ω →ₗ[W] W) := bounded v x Ω ⊓ ofDegree x Ω j

def TraceBound (R : ℝ) : Prop := ∀ j, ∀ᶠ ρ in traces v x Ω j, GaussLE v x R (ρ 1)

end closure

def taylorCoeff (C : Coordinates W d) (α : Fin d →₀ ℕ) (b : W) : W :=
  (List.finRange d).foldr (fun i f => ((α i).factorial : W)⁻¹ * (C.D i)^[α i] f) b

def HasRadius (C : Coordinates W d) (w : W → ℝ) (r : ℝ) (b : W) : Prop :=
  ∃ M, ∀ α, w (taylorCoeff C α b) * r ^ α.degree ≤ M

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
