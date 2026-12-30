import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open Polynomial IntermediateField

theorem df_holds : DecompositionFieldImmediate := by
  intro K F _ _ _ _ W y hy0 hy
  classical
  obtain ⟨e, heL, he1, heS⟩ := df_e W hy
  have hve : W.valuation e = 1 := by
    have e' : e = 1 + (e - 1) := by ring
    rw [e']; exact W.valuation.map_one_add_of_lt he1
  have he0 : e ≠ 0 := (Valuation.ne_zero_iff W.valuation).1 (by rw [hve]; exact one_ne_zero)
  have hpw : ∀ m : ℕ, W.valuation (e ^ m - 1) < 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; exact valuation_mul_sub_one_lt_one _ ih he1 hve.le
  have hB : ∀ r : F, ({n | ∃ σ : F ≃ₐ[K] F, σ y = r ∧ r ≠ y ∧
      W.valuation (σ (y * e ^ n)) = W.valuation y} : Set ℕ).Subsingleton := by
    rintro r n ⟨σ, h1, h2, h3⟩ n' ⟨σ', h1', -, h3'⟩
    have hq : W.valuation (σ' e) = W.valuation (σ e) := by
      rw [df_eq heL σ' σ (h1'.trans h1.symm)]
    rw [map_mul, map_pow, map_mul, map_pow, h1] at h3
    rw [map_mul, map_pow, map_mul, map_pow, h1', hq] at h3'
    have hr0 : W.valuation r ≠ 0 := by
      rw [← h1]; exact (Valuation.ne_zero_iff _).2 ((map_ne_zero σ).2 hy0)
    have hpow : W.valuation (σ e) ^ n = W.valuation (σ e) ^ n' :=
      mul_left_cancel₀ hr0 (h3.trans h3'.symm)
    have hq0 : 0 < W.valuation (σ e) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero σ).2 he0))
    exact (pow_right_strictAnti₀ hq0 (heS σ (h1 ▸ h2))).injective hpow
  have hfin : (⋃ r ∈ ((minpoly K y).aroots F).toFinset, {n | ∃ σ : F ≃ₐ[K] F, σ y = r ∧ r ≠ y ∧
      W.valuation (σ (y * e ^ n)) = W.valuation y} : Set ℕ).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) (fun r _ => (hB r).finite)
  obtain ⟨n, hn⟩ := hfin.exists_notMem
  have hzL : y * e ^ n ∈ K⟮y⟯ := mul_mem (mem_adjoin_simple_self K y) (pow_mem heL n)
  have hvz : W.valuation (y * e ^ n) = W.valuation y := by
    rw [map_mul, map_pow, hve, one_pow, mul_one]
  have hz0 : y * e ^ n ≠ 0 := mul_ne_zero hy0 (pow_ne_zero _ he0)
  have hyz : W.valuation (y - y * e ^ n) < W.valuation y := by
    have e2 : y - y * e ^ n = -(y * (e ^ n - 1)) := by ring
    rw [e2, Valuation.map_neg, map_mul]
    calc W.valuation y * W.valuation (e ^ n - 1) < W.valuation y * 1 :=
          mul_lt_mul_of_pos_left (hpw n) (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy0))
      _ = W.valuation y := mul_one _
  obtain ⟨z, hz⟩ : ∃ z, z = y * e ^ n := ⟨_, rfl⟩
  rw [← hz] at hzL hvz hz0 hyz
  have hiz : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  have hmon : ((minpoly K z).map (algebraMap K F)).Monic := (minpoly.monic hiz).map _
  have hprod := (IsGalois.splits K z).eq_prod_roots_of_monic hmon
  have hzr : z ∈ ((minpoly K z).map (algebraMap K F)).roots := by
    rw [mem_roots hmon.ne_zero, IsRoot.def, eval_map_algebraMap, minpoly.aeval]
  have hnd : ((minpoly K z).map (algebraMap K F)).roots.Nodup :=
    nodup_roots
      (show (minpoly K z).Separable from Algebra.IsSeparable.isSeparable K z).map
  obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem hzr
  have hzT : z ∉ T := by rw [hT] at hnd; exact (Multiset.nodup_cons.1 hnd).1
  have hTv : ∀ r ∈ T, W.valuation r ≠ W.valuation z := by
    intro r hr hv
    have hr' : r ∈ ((minpoly K z).map (algebraMap K F)).roots := by
      rw [hT]; exact Multiset.mem_cons_of_mem hr
    rw [mem_roots hmon.ne_zero, IsRoot.def, eval_map_algebraMap] at hr'
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hiz.isAlgebraic hr'
    have hσy : σ y ≠ y := fun h => by
      have h5 := df_eq hzL σ 1 (by simpa using h)
      rw [hσ, AlgEquiv.one_apply] at h5
      exact hzT (h5 ▸ hr)
    apply hn
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨σ y, ?_, σ, rfl, hσy, by rw [← hz, hσ, hv, hvz]⟩
    rw [Multiset.mem_toFinset, mem_aroots]
    exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral y),
      by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  obtain ⟨k, -, hk2⟩ := root_near_coeff_quotient_of_valuation_unique W.valuation z hz0 T hTv
  rw [← hT, ← hprod, coeff_map, coeff_map] at hk2
  refine ⟨-((minpoly K z).coeff k / (minpoly K z).coeff (k + 1)), ?_⟩
  have e1 : y - algebraMap K F (-((minpoly K z).coeff k / (minpoly K z).coeff (k + 1)))
      = (y - z) + (z + algebraMap K F ((minpoly K z).coeff k)
        / algebraMap K F ((minpoly K z).coeff (k + 1))) := by
    rw [map_neg, map_div₀]; ring
  rw [e1]
  exact lt_of_le_of_lt (W.valuation.map_add _ _) (max_lt hyz (hvz ▸ hk2))
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
