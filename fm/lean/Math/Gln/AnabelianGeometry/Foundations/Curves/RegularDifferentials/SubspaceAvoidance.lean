import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.ValueAtPlace

noncomputable section

open Classical

namespace PadicSections.G.Mv.SubspaceAvoidance

open PadicSections.G.ThetaVarieties PadicSections.B

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem pointDivisor_apply (V W : C.CurvePlace₂) : C.pnt V W = if V = W then 1 else 0 := by
  unfold Cv.pnt; rw [Finsupp.single_apply]

theorem unif_of_mem (hF : IsFunField Ω C.F) {D : C.Dv} {V : C.CurvePlace₂} {v : C.F} (hv : v ∈ LSp D)
    (hv' : v ∉ LSp (D - C.pnt V)) (hD : D V = -1) : IsUnif V v := by
  have hL : InL D v := PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 hv
  have hL' : ¬ InL (D - C.pnt V) v := fun h => hv' (PadicSections.G.mem_riemannRochSpace_iff_inL₃.2 h)
  unfold InL at hL'
  push Not at hL'
  obtain ⟨V', t', ht', hlt⟩ := hL'
  by_cases hVV : V' = V
  · subst hVV
    have e2 : (D - C.pnt V') V' = -1 - 1 := by
      rw [Finsupp.sub_apply, hD, pointDivisor_apply, if_pos rfl]
    rw [e2] at hlt
    have h1 := hL V' t' ht'
    rw [hD] at h1
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le)
    obtain ⟨E, hE⟩ := PadicSections.H.exists_divisor_of_ne_zero Ω C.F hF v hv0
    have hm := hE V' t' ht'
    rw [hm] at h1 hlt
    have a1 := (PadicSections.G.PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff ht' _ _).1 h1
    have a2 : ¬ ((-(-1 - 1 : ℤ)) ≤ E V') := by
      intro h
      exact absurd hlt (not_lt.2 ((PadicSections.G.PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff ht' _ _).2 h))
    have hE1 : E V' = 1 := by omega
    have hval : V'.1.valuation v = V'.1.valuation t' := by rw [hm, hE1, zpow_one]
    refine ⟨?_, fun a ha => ?_⟩
    · rw [hval]; exact ht'.1
    · rw [hval]; exact ht'.2 a ha
  · exfalso
    have e2 : (D - C.pnt V) V' = D V' := by
      rw [Finsupp.sub_apply, pointDivisor_apply, if_neg (Ne.symm hVV), sub_zero]
    rw [e2] at hlt
    exact absurd (hL V' t' ht') (not_le.2 hlt)

theorem algebraMap_mem_functionsOver₂ (L0 : IntermediateField K Ω) {a : Ω} (ha : a ∈ L0) :
    algebraMap Ω C.F a ∈ C.FunctionSubfieldOver L0 :=
  Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)

theorem avoid {L0 : IntermediateField K Ω} [Infinite L0] {n : ℕ} (U : Submodule Ω C.F)
    (hU : U = Submodule.span Ω ((U : Set C.F) ∩ C.FunctionSubfieldOver L0)) (W : Fin n → Submodule Ω C.F)
    (hW : ∀ i, ¬ U ≤ W i) : ∃ x ∈ U, x ∈ C.FunctionSubfieldOver L0 ∧ ∀ i, x ∉ W i := by
  have ht : ∀ i, ∃ t, t ∈ U ∧ t ∈ C.FunctionSubfieldOver L0 ∧ t ∉ W i := by
    intro i
    by_contra hc
    push Not at hc
    apply hW i
    rw [hU, Submodule.span_le]
    rintro x ⟨hx1, hx2⟩
    exact hc x hx1 hx2
  choose t htU htF htW using ht
  let xs : (Fin n → L0) → C.F := fun c => ∑ j, ((c j : L0) : Ω) • t j
  let p : Fin n → Submodule L0 (Fin n → L0) := fun i =>
    { carrier := {c | xs c ∈ W i}
      zero_mem' := by simp [xs]
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, xs, Pi.add_apply, IntermediateField.coe_add, add_smul,
          Finset.sum_add_distrib] at *
        exact (W i).add_mem ha hb
      smul_mem' := by
        intro r c hc
        simp only [Set.mem_setOf_eq, xs, Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul,
          mul_smul] at *
        rw [← Finset.smul_sum]
        exact (W i).smul_mem _ hc }
  have hp : ∀ i, p i ≠ ⊤ := by
    intro i hi
    have hmem : (Pi.single i 1 : Fin n → L0) ∈ p i := by rw [hi]; trivial
    apply htW i
    have : xs (Pi.single i 1) = t i := by
      simp only [xs]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
    rw [← this]; exact hmem
  have hex : ∃ c, ∀ i, xs c ∉ W i := by
    by_contra hc
    push Not at hc
    have hcov : ⋃ i, ((p i : Submodule L0 (Fin n → L0)) : Set (Fin n → L0)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro c
      obtain ⟨i, hi⟩ := hc c
      exact Set.mem_iUnion.2 ⟨i, hi⟩
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
    exact hp i hi
  obtain ⟨c, hc⟩ := hex
  refine ⟨xs c, ?_, ?_, hc⟩
  · exact U.sum_mem (fun j _ => U.smul_mem _ (htU j))
  · exact (C.FunctionSubfieldOver L0).sum_mem (fun j _ => by
      rw [Algebra.smul_def]
      exact (C.FunctionSubfieldOver L0).mul_mem (algebraMap_mem_functionsOver₂ L0 (c j).2) (htF j))

end PadicSections.G.Mv.SubspaceAvoidance
