import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
noncomputable section
open Classical
namespace PadicSections.G.JacobianPrimaryTorsionStatement
open PadicSections.B PadicSections.G.LocalCurveModels

def PrimaryTorsionContainsPrufer : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [IsAlgClosed κ] (a : κ), PadicSections.V.IsAlgebraicOverFiniteField κ → (p : κ) ≠ 0 → IsLegendreParameter a →
  ∃ e : ℚ_[p] →+ Pt a, ∀ t, e t = 0 ↔ ‖t‖ ≤ 1

variable {p : ℕ} [Fact p.Prime]

def mkZ (q : ℚ_[p]) (h : ‖q‖ ≤ 1) : ℤ_[p] := Subtype.mk q h

@[simp] theorem coe_mkZ (q : ℚ_[p]) (h : ‖q‖ ≤ 1) : ((mkZ q h : ℤ_[p]) : ℚ_[p]) = q := rfl

theorem coe_mulVec {w : ℕ} (B : Matrix (Fin w) (Fin w) ℤ_[p]) (Y : Fin w → ℤ_[p]) (i : Fin w) :
    (((B.mulVec Y) i : ℤ_[p]) : ℚ_[p]) = ((B.map (PadicInt.Coe.ringHom)).mulVec (fun j => (Y j : ℚ_[p]))) i :=
  RingHom.map_mulVec (PadicInt.Coe.ringHom (p := p)) B Y i

theorem int_of_sum {w : ℕ} (r : Fin w → ℤ_[p]) (v : Fin w → ℚ_[p]) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖∑ i, (r i : ℚ_[p]) * v i‖ ≤ 1 := by
  have key : ∀ s : Finset (Fin w), ‖∑ i ∈ s, (r i : ℚ_[p]) * v i‖ ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ ih)
      rw [norm_mul]
      exact mul_le_one₀ (by rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one _) (norm_nonneg _) (hv j)
  exact key _

end PadicSections.G.JacobianPrimaryTorsionStatement
