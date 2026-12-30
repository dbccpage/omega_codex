import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.SurjectiveDescent

noncomputable section

open Classical

namespace PadicSections.G.Mv.RegularEvaluationKernel

open PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.Mv.SubspaceAvoidance PadicSections.G.Mv.PointDivisorDegreeEll PadicSections.G.Mv.RationalPointChoice PadicSections.G.Mv.DifferentialKernelMembership
  PadicSections.G.Mv.DiagonalFunctionData

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem reg {L0 : IntermediateField K Ω} {V : C.CurvePlace₂} (hV : C.IsRationalPointOver L0 V) (hVi : V ≠ C.inf) (N : ℤ)
    {f : C.F} (hf : f ∈ LSp (C.nInf N)) : f ∈ V.1 := by
  obtain ⟨t, -, ht⟩ := hV.1
  have h := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 hf) V t ht
  rw [nInf_apply_ne hVi, neg_zero, zpow_zero] at h
  exact (ValuationSubring.valuation_le_one_iff _ _).1 h

def evM (hF : IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (L0 : IntermediateField K Ω) {n : ℕ}
    (E : Fin n → C.CurvePlace₂) (hE : ∀ i, C.IsRationalPointOver L0 (E i) ∧ E i ≠ C.inf) (N : ℤ) :
    LSp (C.nInf N) →ₗ[Ω] (Fin n → Ω) where
  toFun x j := C.vl (E j) (x : C.F)
  map_add' x y := by
    funext j
    have hx := reg (hE j).1 (hE j).2 N x.2
    have hy := reg (hE j).1 (hE j).2 N y.2
    have h := (C.placeValue_sum_algebraMap_mul hF hΩ (E j) ![1, 1] ![(x : C.F), (y : C.F)]
      (fun i => by fin_cases i <;> simpa)).2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul] at h
    simp only [Submodule.coe_add, Pi.add_apply]
    exact h
  map_smul' a x := by
    funext j
    have hx := reg (hE j).1 (hE j).2 N x.2
    have h := (C.placeValue_sum_algebraMap_mul hF hΩ (E j) ![a] ![(x : C.F)]
      (fun i => by fin_cases i; simpa)).2
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at h
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]
    exact h

theorem evalMap_apply_eq_value (hF : IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (L0 : IntermediateField K Ω) {n : ℕ}
    (E : Fin n → C.CurvePlace₂) (hE : ∀ i, C.IsRationalPointOver L0 (E i) ∧ E i ≠ C.inf) (N : ℤ) (x : LSp (C.nInf N))
    (j : Fin n) : evM hF hΩ L0 E hE N x j = C.vl (E j) (x : C.F) := rfl

theorem mem_riemannRochSpace_sub_of_value_eq_zero (hF : IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) {L0 : IntermediateField K Ω} {n : ℕ}
    {E : Fin n → C.CurvePlace₂} (hEi : Function.Injective E) (hE : ∀ i, C.IsRationalPointOver L0 (E i) ∧ E i ≠ C.inf)
    (N : ℤ) {f : C.F} (hf : f ∈ LSp (C.nInf N)) (h0 : ∀ j, C.vl (E j) f = 0) :
    f ∈ LSp (C.nInf N - ∑ i, C.pnt (E i)) := by
  rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃]
  intro V t ht
  by_cases hV : ∃ j, E j = V
  · obtain ⟨j, rfl⟩ := hV
    have e1 : (C.nInf N - ∑ i, C.pnt (E i)) (E j) = -1 := by
      rw [Finsupp.sub_apply, sum_pnt_apply_eq_one hEi, nInf_apply_ne (hE j).2, zero_sub]
    rw [e1, neg_neg, zpow_one]
    have hm := reg (hE j).1 (hE j).2 N hf
    have hs := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ (E j) hm
    rw [h0 j, map_zero, sub_zero] at hs
    exact ht.2 _ hs
  · push Not at hV
    have e1 : (C.nInf N - ∑ i, C.pnt (E i)) V = C.nInf N V := by
      rw [Finsupp.sub_apply, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_zero (fun i _ => by rw [pointDivisor_apply, if_neg (hV i)]), sub_zero]
    rw [e1]
    exact (PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 hf) V t ht

end

end PadicSections.G.Mv.RegularEvaluationKernel
