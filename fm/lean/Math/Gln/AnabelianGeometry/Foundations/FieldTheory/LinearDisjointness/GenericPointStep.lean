import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.DualFunctional

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem freeOverSet_pointField_of_generic (hLD : PlaceDivisorFirstStatement) (hGv : GenericValuesStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (F₁ F₂ : IntermediateField K Ω) (h12 : F₁ ≤ F₂)
    (P : C.CurvePlace₂) (hP : C.IsGenericPointOver F₂ P) {ι : Type} (v : ι → Ω) (hv : ∀ i, v i ∈ F₂)
    (hfr : FreeOverSet (F₁ : Set Ω) v) : FreeOverSet (C.ptF F₁ P : Set Ω) v := by
  intro s c hc hs i0 hi0
  have hF := hC.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hP1 : C.IsGenericPointOver F₁ P := Gp_antitone C h12 hP
  obtain ⟨hiff1, hex1, -⟩ := (hGv p K k Ω hp hU C hC F₁).2 P
  obtain ⟨-, hex2, -⟩ := (hGv p K k Ω hp hU C hC F₂).2 P
  have hf : ∀ i, ∃ f : C.F, f ∈ C.FunctionSubfieldOver F₁ ∧ C.vl P f = c i := fun i =>
    ((hex1 hP1 (c i) (hc i)).1).exists
  choose f hfL hfv using hf
  have hfP : ∀ i, f i ∈ P.1 := fun i => (hiff1.1 hP1) (f i) (hfL i)
  let e := s.equivFin
  let w : Fin s.card → Ω := fun t => v (e.symm t)
  let x : Fin s.card → C.F := fun t => f (e.symm t)
  have hli : LinearIndependent F₁ w :=
    (linearIndependent_of_freeOverSet F₁ v hfr).comp (fun t => ((e.symm t : s) : ι))
      (fun t t' h => e.symm.injective (Subtype.ext h))
  obtain ⟨hgP, hgv⟩ := C.placeValue_sum_algebraMap_mul hF hΩ P w x (fun t => hfP _)
  have hg0 : C.vl P (∑ t, algebraMap Ω C.F (w t) * x t) = 0 := by
    rw [hgv]
    have e1 : ∑ t, w t * C.vl P (x t) = ∑ i : s, v i * c i := by
      simp only [w, x, hfv]
      exact Equiv.sum_comp e.symm (fun i : s => v i * c i)
    rw [e1, Finset.sum_coe_sort s (fun i => v i * c i)]
    rw [← hs]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hgFL : ∑ t, algebraMap Ω C.F (w t) * x t ∈ C.FunctionSubfieldOver F₂ :=
    Subfield.sum_mem _ fun t _ => Subfield.mul_mem _
      (Subfield.subset_closure (Or.inr ⟨w t, hv _, rfl⟩)) (FL_le_FL_of_le₂ C h12 (hfL _))
  have h0 : (0 : Ω) ∈ C.ptF F₂ P := (C.ptF F₂ P).zero_mem
  have hg : ∑ t, algebraMap Ω C.F (w t) * x t = 0 :=
    (hex2 hP 0 h0).1.unique ⟨hgFL, hg0⟩ ⟨(C.FunctionSubfieldOver F₂).zero_mem, C.placeValue_zero hF hΩ P⟩
  have hsum : ∑ t, w t • x t = 0 := by simpa [Algebra.smul_def] using hg
  let t0 := e ⟨i0, hi0⟩
  obtain ⟨π, hπ⟩ := exists_dual_functional_of_independent F₁ w hli t0
  have hL := hLD p K k Ω hp hU C hC F₁ π s.card w x (fun t => FL_le_FL_of_le₂ C le_rfl (hfL _)) hsum
  simp only [hπ] at hL
  rw [Finset.sum_eq_single t0 (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h)] at hL
  have hx : x t0 = 0 := by simpa using hL
  have : f i0 = 0 := by simpa [x, t0] using hx
  rw [← hfv i0, this, C.placeValue_zero hF hΩ P]

end PadicSections.G.Mv
