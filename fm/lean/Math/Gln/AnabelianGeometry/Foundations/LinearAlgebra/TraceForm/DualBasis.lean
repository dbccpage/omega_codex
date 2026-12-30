import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.TraceForm.Part01

noncomputable section

namespace PadicSections.G.TraceFormCasimirElement

open PadicSections.G.RegularTraceForm

variable {A : Type} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]

lemma regularTrace_sum {ι : Type} (s : Finset ι) (f : ι → A) :
    regularTrace₂ (∑ i ∈ s, f i) = ∑ i ∈ s, regularTrace₂ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [regularTrace₂]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, regularTrace₂_add, ih]

abbrev traceFormBasis (A : Type) [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] :
    Module.Basis (Fin (Module.finrank ℚ A)) ℚ A := Module.finBasis ℚ A

abbrev traceFormDualBasis (hnd : (regularTraceForm₂ (A := A)).Nondegenerate) :
    Module.Basis (Fin (Module.finrank ℚ A)) ℚ A :=
  (regularTraceForm₂ (A := A)).dualBasis hnd (traceFormBasis A)

lemma regularTraceForm_dualBasis_property (hnd : (regularTraceForm₂ (A := A)).Nondegenerate) (i j : Fin (Module.finrank ℚ A)) :
    regularTrace₂ (traceFormDualBasis hnd i * traceFormBasis A j) = if j = i then 1 else 0 :=
  LinearMap.BilinForm.apply_dualBasis_left hnd _ i j

lemma traceFormDualBasis_repr (hnd : (regularTraceForm₂ (A := A)).Nondegenerate) (x : A)
    (i : Fin (Module.finrank ℚ A)) :
    (traceFormDualBasis hnd).repr x i = regularTrace₂ (x * traceFormBasis A i) :=
  LinearMap.BilinForm.dualBasis_repr_apply hnd _ x i

lemma traceFormBasis_repr (hnd : (regularTraceForm₂ (A := A)).Nondegenerate) (x : A)
    (i : Fin (Module.finrank ℚ A)) :
    (traceFormBasis A).repr x i = regularTrace₂ (traceFormDualBasis hnd i * x) := by
  conv_rhs => rw [← (traceFormBasis A).sum_repr x]
  rw [Finset.mul_sum, regularTrace_sum]
  simp_rw [mul_smul_comm, regularTrace₂_smul, regularTraceForm_dualBasis_property]
  simp

lemma regularTraceForm_casimir_identity (hnd : (regularTraceForm₂ (A := A)).Nondegenerate) {M : Type} [AddCommGroup M]
    [Module ℚ M] (β : A →ₗ[ℚ] A →ₗ[ℚ] M) (x : A) :
    ∑ i, β (x * traceFormBasis A i) (traceFormDualBasis hnd i) =
      ∑ i, β (traceFormBasis A i) (traceFormDualBasis hnd i * x) := by
  have e1 : ∀ i, x * traceFormBasis A i =
      ∑ j, regularTrace₂ (traceFormDualBasis hnd j * (x * traceFormBasis A i)) • traceFormBasis A j := by
    intro i
    conv_lhs => rw [← (traceFormBasis A).sum_repr (x * traceFormBasis A i)]
    simp_rw [traceFormBasis_repr hnd]
  have e2 : ∀ i, traceFormDualBasis hnd i * x =
      ∑ j, regularTrace₂ (traceFormDualBasis hnd i * x * traceFormBasis A j) • traceFormDualBasis hnd j := by
    intro i
    conv_lhs => rw [← (traceFormDualBasis hnd).sum_repr (traceFormDualBasis hnd i * x)]
    simp_rw [traceFormDualBasis_repr hnd]
  have h1 : ∀ i, β (x * traceFormBasis A i) (traceFormDualBasis hnd i) =
      ∑ j, regularTrace₂ (traceFormDualBasis hnd j * (x * traceFormBasis A i)) •
        β (traceFormBasis A j) (traceFormDualBasis hnd i) := by
    intro i
    conv_lhs => rw [e1 i]
    rw [map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply]
  have h2 : ∀ i, β (traceFormBasis A i) (traceFormDualBasis hnd i * x) =
      ∑ j, regularTrace₂ (traceFormDualBasis hnd i * x * traceFormBasis A j) •
        β (traceFormBasis A i) (traceFormDualBasis hnd j) := by
    intro i
    conv_lhs => rw [e2 i]
    rw [map_sum]
    simp only [map_smul]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_congr rfl (fun i _ => h2 i),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]

lemma traceForm_T_eq (hnd : (regularTraceForm₂ (A := A)).Nondegenerate) (x : A) :
    regularTrace₂ x = regularTrace₂ (x * ∑ i, traceFormBasis A i * traceFormDualBasis hnd i) := by
  classical
  rw [regularTrace₂, LinearMap.trace_eq_matrix_trace ℚ (traceFormBasis A), Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
  simp_rw [traceFormBasis_repr hnd]
  rw [Finset.mul_sum, regularTrace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [regularTrace₂_comm, mul_assoc]

lemma traceForm_casimir_one (hnd : (regularTraceForm₂ (A := A)).Nondegenerate) :
    ∑ i, traceFormBasis A i * traceFormDualBasis hnd i = 1 := by
  obtain ⟨z, hz⟩ : ∃ z, z = ∑ i, traceFormBasis A i * traceFormDualBasis hnd i := ⟨_, rfl⟩
  rw [← hz]
  have h : z - 1 = 0 := by
    apply hnd.1
    intro y
    rw [regularTraceForm₂_apply, regularTrace₂_comm, mul_sub, mul_one, sub_eq_add_neg, regularTrace₂_add,
      show -y = (-1 : ℚ) • y by simp, regularTrace₂_smul, hz, ← traceForm_T_eq hnd]
    ring
  exact sub_eq_zero.mp h

end PadicSections.G.TraceFormCasimirElement
