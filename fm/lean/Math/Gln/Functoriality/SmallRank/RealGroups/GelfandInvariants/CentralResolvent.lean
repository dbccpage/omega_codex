import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.ActionOnCochains
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
def centralSquareOperator (π : UnitaryContinuousRep (GC N)) (h : Bool) (k : ℕ) (c : CH π δ) : CH π δ :=
  let z := zC (δ := δ) π h false k
  let zd := fun x => ((-1 : ℂ) ^ k) • zC (δ := δ) π (!h) true k x
  let a := cW w h false k
  zd (z c) - (starRingEnd ℂ a) • z c - a • zd c + ((starRingEnd ℂ a) * a) • c
def Yop (π : UnitaryContinuousRep (GC N)) (c : CH π δ) : CH π δ :=
  Lap w π c + ∑ h : Bool, ∑ k ∈ Finset.range (N + 1), centralSquareOperator w π h k c
structure IsCentralResolvent (μ : Measure (GC N)) (π : UnitaryContinuousRep (GC N)) (R : CH π δ →L[ℂ] CH π δ) : Prop where
  sa : IsSelfAdjoint R
  nonneg : ∀ c, 0 ≤ RCLike.re ⟪R c, c⟫_ℂ
  le_one : ‖R‖ ≤ 1
  inv : ∀ c ∈ CoK w π, R c ∈ CoK w π
  perp : ∀ c, (∀ c' ∈ CoK w π, ⟪c', c⟫_ℂ = 0) → R c = 0
  res : ∀ c ∈ CoK w π, (∀ j ≤ 2 * N + 2, SmC π ((Yop w π)^[j] c)) → R (c + Yop w π c) = c
  comm : ∀ k, Ker w k → ∀ c ∈ CoK w π, R (opF μ π k c) = opF μ π k (R c)
  dn : ∀ v ∈ CoK w π, (∀ c ∈ CoK w π, (∀ j ≤ 2 * N + 2, SmC π ((Yop w π)^[j] c)) → ⟪v, c + Yop w π c⟫_ℂ = 0) → v = 0
def ResYEx : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)), μ.IsHaarMeasure →
  ∀ π : UnitaryContinuousRep (GC N), ∃ R, IsCentralResolvent w μ π R
def SPk : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)), μ.IsHaarMeasure →
  (∀ h r k, gelfandInvariant₂ (fun Z (M : Matrix δ δ ℂ) => -(w.dW ⟨Z, Submodule.mem_top⟩)ᵀ * M) h r k 1 = cW w h r k • (1 : Matrix δ δ ℂ)) →
  ∀ c : ℝ, 0 < c → ∃ (S : GC N → CochainMatrix N δ) (η : ℝ), 0 < η ∧ Chain w S ∧
    (∀ A, Chain w A → ∃ h, Ker w h ∧ LowersDegreeByOne h ∧ ∀ x, kernelConvolution₂ μ S A x - A x = dK w 1 h x) ∧
    ∀ (π : UnitaryContinuousRep (GC N)) (R : CH π δ →L[ℂ] CH π δ), IsCentralResolvent w μ π R → ∀ x ∈ CoK w π,
      ‖opF μ π S x‖ ≤ ‖x‖ ∧
      (∀ g : ℝ → ℝ, Continuous g → (∀ t, g t ≠ 0 → t ≤ 1 / (1 + c)) → ‖opF μ π S (cfc g R x)‖ ≤ (1 - η) * ‖cfc g R x‖) ∧
      (R x = x → opF μ π S x = x)
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange
variable {N : ℕ}
def SpQ : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)), μ.IsHaarMeasure →
  ∃ (Q : GC N → CochainMatrix N δ) (r₀ : ℝ), Ker w Q ∧ (∀ x, Q x⁻¹ = (Q x)ᴴ) ∧ r₀ < 1 ∧
    (∀ (π : UnitaryContinuousRep (GC N)) (R : CH π δ →L[ℂ] CH π δ), IsCentralResolvent w μ π R → ∀ x ∈ CoK w π, ‖opF μ π Q x‖ ≤ ‖x‖ ∧
      ∀ g : ℝ → ℝ, Continuous g → (∀ t, g t ≠ 0 → r₀ ≤ t) → x = cfc g R x → ‖x - opF μ π Q x‖ ≤ ‖x‖ / 2) ∧
    ∀ (h r : Bool) (k : ℕ), ∃ zQ : GC N → CochainMatrix N δ, Ker w zQ ∧
      ∀ (π : UnitaryContinuousRep (GC N)) (x : CH π δ), x ∈ CoK w π → opF μ π zQ x = zC π h r k (opF μ π Q x)
end TwistedTraceFormula
end
end
