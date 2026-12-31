import Mathlib
noncomputable section
open Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels

theorem exists_aeval_denominator_of_mem_adjoin {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (t c : F) (hc : c ∈ Ω⟮t⟯) :
    ∃ a s : Polynomial Ω, aeval t s ≠ 0 ∧ c * aeval t s = aeval t a := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff Ω c).mp hc
  by_cases h : aeval t s = 0
  · exact ⟨0, 1, by simp, by simp [h]⟩
  · exact ⟨r, s, h, div_mul_cancel₀ _ h⟩

theorem exists_primitive_element_integral_over_polynomial {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (t y : F)
    [FiniteDimensional Ω⟮t⟯ F] (hy : Ω⟮t⟯⟮y⟯ = ⊤) :
    ∃ (x : F) (P : Polynomial (Polynomial Ω)), P.Monic ∧ P.natDegree = Module.finrank Ω⟮t⟯ F ∧
      P.eval₂ (Polynomial.aeval t : Polynomial Ω →ₐ[Ω] F).toRingHom x = 0 ∧
      IntermediateField.adjoin Ω {t, x} = ⊤ := by
  set K := Ω⟮t⟯ with hK
  set φ : Polynomial Ω →+* F := (Polynomial.aeval t : Polynomial Ω →ₐ[Ω] F).toRingHom with hφ
  have hyi : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  set q := minpoly K y with hq
  set n := q.natDegree with hn
  have hnF : n = Module.finrank K F := by
    have h := IntermediateField.adjoin.finrank hyi
    rw [hy, IntermediateField.finrank_top'] at h
    exact h.symm
  have hcK : ∀ i, ((q.coeff i : K) : F) ∈ Ω⟮t⟯ := fun i => (q.coeff i).2
  choose a s hs0 has using fun i => exists_aeval_denominator_of_mem_adjoin t _ (hcK i)
  set d : Polynomial Ω := ∏ i ∈ Finset.range n, s i with hd
  have hd0 : φ d ≠ 0 := by
    rw [hd, map_prod, Finset.prod_ne_zero_iff]; exact fun i _ => hs0 i
  set e : ℕ → Polynomial Ω := fun i => a i * (∏ j ∈ (Finset.range n).erase i, s j) * d ^ (n - i - 1) with he
  set Q : Polynomial F := (q.map (algebraMap K F)).scaleRoots (φ d) with hQ
  have hqm : q.Monic := minpoly.monic hyi
  have hQdeg : (q.map (algebraMap K F)).natDegree = n := natDegree_map _
  have hQc : ∀ i < n, Q.coeff i = φ (e i) := by
    intro i hi
    rw [hQ, coeff_scaleRoots, hQdeg, coeff_map]
    have h1 : n - i = (n - i - 1) + 1 := by omega
    have h2 : φ d = φ (s i) * φ (∏ j ∈ (Finset.range n).erase i, s j) := by
      rw [← map_mul, hd, Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi)]
    rw [h1, pow_succ, he]
    simp only [map_mul, map_pow]
    rw [h2]
    have h3 := has i
    simp only [hφ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h2 ⊢
    rw [← h3]
    simp only [IntermediateField.algebraMap_apply]
    ring
  have hQn : Q.coeff n = 1 := by
    rw [hQ, coeff_scaleRoots, hQdeg, coeff_map, Nat.sub_self, pow_zero, mul_one, hn,
      ← Polynomial.leadingCoeff, hqm.leadingCoeff, map_one]
  have hQdeg' : Q.natDegree = n := by rw [hQ, natDegree_scaleRoots, hQdeg]
  set x := φ d * y with hx
  have hQx : Q.eval x = 0 := by
    rw [hQ, hx, scaleRoots_eval_mul, eval_map_algebraMap, minpoly.aeval, mul_zero]
  set P : Polynomial (Polynomial Ω) := X ^ n + ∑ i : Fin n, C (e i) * X ^ (i : ℕ) with hP
  have hdeg : (∑ i : Fin n, C (e i) * X ^ (i : ℕ) : Polynomial (Polynomial Ω)).degree < n :=
    degree_sum_fin_lt _
  have hPm : P.Monic := monic_X_pow_add hdeg
  have hPd : P.natDegree = n := by
    rw [hP, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  refine ⟨x, P, hPm, hPd.trans hnF, ?_, ?_⟩
  · have hev : Q.eval x = x ^ n + ∑ i : Fin n, φ (e i) * x ^ (i : ℕ) := by
      rw [eval_eq_sum_range, hQdeg', Finset.sum_range_succ, hQn, one_mul, add_comm,
        ← Fin.sum_univ_eq_sum_range]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hQc i i.2]
    rw [hP, eval₂_add, eval₂_X_pow, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
    rw [← hev, hQx]
  · set L := IntermediateField.adjoin Ω {t, x} with hL
    have htL : t ∈ L := subset_adjoin _ _ (by simp)
    have hxL : x ∈ L := subset_adjoin _ _ (by simp)
    have hKL : K ≤ L := adjoin_simple_le_iff.mpr htL
    have hdL : φ d ∈ L := by
      apply hKL
      exact algebra_adjoin_le_adjoin Ω {t} (Polynomial.aeval_mem_adjoin_singleton Ω t)
    have hyL : y ∈ L := by
      have : y = x * (φ d)⁻¹ := by rw [hx]; field_simp
      rw [this]; exact L.mul_mem hxL (L.inv_mem hdL)
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ K⟮y⟯ := by rw [hy]; trivial
    have hle : K⟮y⟯ ≤ IntermediateField.extendScalars hKL :=
      adjoin_simple_le_iff.mpr ((IntermediateField.mem_extendScalars hKL).mpr hyL)
    exact (IntermediateField.mem_extendScalars hKL).mp (hle hz)

end PadicSections.G.LocalCurveModels
