import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.Defs

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open scoped Classical
open Polynomial

private lemma eval_sum_C_mul_prod_erase {K : Type} [Field K] (D : Finset K) (e : K → K) (z : K) :
    (∑ u ∈ D, C (e u) * ∏ v ∈ D.erase u, (X - C v)).eval z = ∑ u ∈ D, e u * ∏ v ∈ D.erase u, (z - v) := by
  simp [Polynomial.eval_finsetSum, Polynomial.eval_prod]

private lemma sum_mul_prod_erase_eq_sum_div_mul_prod {K : Type} [Field K] (D : Finset K) (e : K → K) (z : K) (hz : z ∉ D) :
    ∑ u ∈ D, e u * ∏ v ∈ D.erase u, (z - v) = (∑ u ∈ D, e u / (z - u)) * ∏ v ∈ D, (z - v) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  have hne : z - u ≠ 0 := sub_ne_zero.mpr (fun h => hz (h ▸ hu))
  rw [← Finset.mul_prod_erase D (fun v => z - v) hu]
  field_simp

private lemma sum_mul_prod_erase_ne_zero_of_mem {K : Type} [Field K] (D : Finset K) (e : K → K) (u : K) (hu : u ∈ D) (he : e u ≠ 0) :
    ∑ w ∈ D, e w * ∏ v ∈ D.erase w, (u - v) ≠ 0 := by
  rw [Finset.sum_eq_single_of_mem u hu]
  · refine mul_ne_zero he ?_
    rw [Finset.prod_ne_zero_iff]
    intro v hv
    exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hv).1 h.symm)
  · intro w hw hwu
    have : u ∈ D.erase w := Finset.mem_erase.mpr ⟨fun h => hwu h.symm, hu⟩
    rw [Finset.prod_eq_zero this (sub_self u), mul_zero]

private lemma natDegree_sum_C_mul_prod_erase {K : Type} [Field K] (D : Finset K) (e : K → K) (hs : ∑ u ∈ D, e u ≠ 0) :
    (∑ u ∈ D, C (e u) * ∏ v ∈ D.erase u, (X - C v)).natDegree = D.card - 1 := by
  have hdeg : ∀ u ∈ D, (∏ v ∈ D.erase u, (X - C v) : K[X]).natDegree = D.card - 1 := by
    intro u hu
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun v _ => monic_X_sub_C v)]
    simp [Finset.card_erase_of_mem hu]
  have hmon : ∀ u ∈ D, (∏ v ∈ D.erase u, (X - C v) : K[X]).Monic :=
    fun u _ => Polynomial.monic_prod_of_monic _ _ (fun v _ => monic_X_sub_C v)
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro u hu
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hdeg u hu).le
  · rw [Polynomial.finsetSum_coeff]
    have : ∀ u ∈ D, (C (e u) * ∏ v ∈ D.erase u, (X - C v) : K[X]).coeff (D.card - 1) = e u := by
      intro u hu
      rw [Polynomial.coeff_C_mul, ← hdeg u hu, (hmon u hu).coeff_natDegree, mul_one]
    rw [Finset.sum_congr rfl this]
    exact hs

theorem logarithmicFormZeroCount_holds : LogarithmicFormZeroCount := by
  intro K _ _ D e hD he hs
  set F : K[X] := ∑ u ∈ D, C (e u) * ∏ v ∈ D.erase u, (X - C v) with hF
  have hdeg : F.natDegree = D.card - 1 := natDegree_sum_C_mul_prod_erase D e hs
  have hF0 : F ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  have hmem : ∀ z, z ∈ F.roots.toFinset ↔ z ∉ D ∧ ∑ u ∈ D, e u / (z - u) = 0 := by
    intro z
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot.def, hF, eval_sum_C_mul_prod_erase]
    constructor
    · intro h
      have hz : z ∉ D := fun hz => sum_mul_prod_erase_ne_zero_of_mem D e z hz (he z hz) h
      refine ⟨hz, ?_⟩
      rw [sum_mul_prod_erase_eq_sum_div_mul_prod D e z hz] at h
      rcases mul_eq_zero.mp h with h | h
      · exact h
      · exfalso
        rw [Finset.prod_eq_zero_iff] at h
        obtain ⟨v, hv, hv0⟩ := h
        exact hz ((sub_eq_zero.mp hv0) ▸ hv)
    · rintro ⟨hz, h⟩
      rw [sum_mul_prod_erase_eq_sum_div_mul_prod D e z hz, h, zero_mul]
  refine ⟨F.roots.toFinset, hmem, ?_, ?_⟩
  · have hd : F.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hF0, hdeg]
      norm_cast
      omega
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root F hd
    exact ⟨x, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF0).mpr hx)⟩
  · have h1 := Multiset.toFinset_card_le F.roots
    have h2 := Polynomial.card_roots' F
    omega

end ProPGrothendieck.AbsoluteGenusZero
