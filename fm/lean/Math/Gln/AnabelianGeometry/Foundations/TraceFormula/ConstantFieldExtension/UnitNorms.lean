import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.IndependenceOfExtension
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.UnitNormsLemmas
import Gln.AnabelianGeometry.Foundations.TraceFormula.TwistedConjugacy.Part02
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part02
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part05
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.RelativeIndex
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

theorem independentOfExtension_of_premises : E0 → ClosureApproximationDescent → TwistedClassNorms → IndependentOfExtensionClaim := by
  intro h0 _ hC ka K _ _ _ X _ _ _ k hX hk γ e δ x c hP he
  obtain ⟨t, ht⟩ := SUnitFiniteGeneration.unif_ex hX.2.1 x
  have H := localExtensionProperties_of_isUnif h0 hX ht
  obtain ⟨V, hV⟩ := H.ex
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : ∃ s, ∀ i : ℤ, (c ^ i).1.val ∈ BoundedValuationMatrices k V (V.1.valuation s) := by
      clear he
      induction h using Subgroup.closure_induction with
      | mem a ha =>
        obtain ⟨g, hg⟩ := ha
        obtain ⟨r, hr⟩ := exists_mem_boundedValuationMatrices hX.2.2.1 (H.up V hV) g.val
        obtain ⟨s, hs⟩ := exists_mem_boundedValuationMatrices hX.2.2.1 (H.up V hV) (g⁻¹).val
        rw [← map_zpow₀] at hr hs
        refine ⟨?_, fun i => ?_⟩
        on_goal 2 =>
          have := mul_mem_boundedValuationMatrices (mul_mem_boundedValuationMatrices hr (mem_boundedValuationMatrices_one_of_mem_Kx (mem_level_zero_iff_forall_over.1 (zpow_mem hg i) V hV))) hs
          rw [mul_one, ← map_mul, ← Units.val_mul, ← Units.val_mul, ← conj_zpow, show g * (g⁻¹ * a.1 * g) * g⁻¹ = a.1 by group] at this
          exact this
      | one => exact ⟨1, fun i => by rw [_root_.one_zpow, map_one]; exact one_mem_boundedValuationMatrices V⟩
      | mul a b _ _ ha hb =>
        obtain ⟨r, hr⟩ := ha
        obtain ⟨s, hs⟩ := hb
        exact ⟨r * s, fun i => by rw [Commute.mul_zpow (zc_mul_comm hC hX hP a b), map_mul]; exact mul_mem_boundedValuationMatrices (hr i) (hs i)⟩
      | inv a _ ha => exact ha.imp fun s hs i => by rw [_root_.inv_zpow']; exact hs _
    obtain ⟨s, hs⟩ := this
    obtain ⟨g, hg⟩ := lattice_exists_conj_mem_maximalCompact_of_bounded_zpow hX.2.2.1 c.1 s hs
    rw [← he] at hg
    exact ⟨charpoly_coeff_mem_of_isIntegralAtPlace_conj hV (mem_kx_iff_isIntegralAtPlace.1 hg).1, fun _ _ => ((valuation_det_conj_eq_one_iff hV).1 (valuation_det_eq_one_of_mem_kx hg)).trans (zpow_zero _).symm⟩
  · obtain ⟨u, hu⟩ := exists_conj_mem_Kx_of_vd_zero hX.2.1 ht h
    exact Subgroup.subset_closure ⟨io X u, by rw [← he, ← map_inv, ← map_mul, ← map_mul]; exact io_mem_kb_zero H hu⟩

theorem unitNorms_first_lemma_of_premises : E0 → ClosureApproximationDescent → UniformStableLatticeDepth := by
  intro h0 _ ka K _ _ _ X _ _ _ k hX hk γ x N hγ
  obtain ⟨t, ht⟩ := SUnitFiniteGeneration.unif_ex hX.2.1 x
  have H := localExtensionProperties_of_isUnif h0 hX ht
  obtain ⟨Q, hQ⟩ := (isUnit_cyclic_matrix_of_irreducible_charpoly _ hγ ⟨0, hk⟩).exists_right_inv
  obtain ⟨r, hr⟩ := exists_mem_boundedValuationMatrices H.ok.2.1 H.un Q
  refine ⟨r + (N + 1), fun κ g hc hκ hg => mem_kb_iff_cong.2 fun W hW => congruence_mono (show (N : ℤ) ≤ (N + 1 : ℕ) by omega)
    (mem_kb_iff_cong.1 (mem_congruenceSubgroup_of_sub_one_mem H (by omega) fun V hV => ?_) W hW)⟩
  have h1 := mul_mem_boundedValuationMatrices ((baseChange_mem_boundedValuationMatrices_iff H hV).2 hr) ((cong_iff_sub_one_mem_boundedValuationMatrices (H.up V hV) _ κ).1 (mem_kb_iff_cong.1 hκ V hV)).2
  rw [← zpow_add₀ (valuation_unif_pos₃ (H.up V hV)).ne', Nat.cast_add, neg_add_cancel_left] at h1
  have h2 := eq_sum_smul_pow_of_commute_cyclic (io X γ).val (MatrixBaseChangeHom X Q) (κ.val - 1) ⟨0, hk⟩ (by
    rw [← map_one (MatrixBaseChangeHom X), ← hQ, map_mul]
    congr 1
    ext i j
    show (MatrixBaseChangeHom X γ.val ^ j.1) i _ = _
    rw [← map_pow]; rfl) (hc.units_val.sub_right (Commute.one_right _))
  rw [conj_val_sub_one, h2, Finset.mul_sum, Finset.sum_mul]
  refine sum_mem fun j _ => ?_
  have h3 := pow_mem_boundedValuationMatrices (V := V) (g := 1) (fun a b => (V.1.valuation_le_one_iff _).2 (hg V hV a b)) j.1
  rw [one_pow, Units.val_mul, Units.val_mul, Units.conj_pow'] at h3
  rw [mul_smul_comm, smul_mul_assoc]
  simpa only [mul_one] using smul_mem_boundedValuationMatrices (h1 j _) h3

theorem charpolyNearUnipotent_of_localNorm : E0 → ClosureApproximationDescent → Lo.Nrm → CharpolyNearUnipotentClaim := by
  intro h0 _ _ ka K _ _ _ X _ _ _ k hX hk γ x c hc
  obtain ⟨t, ht⟩ := SUnitFiniteGeneration.unif_ex hX.2.1 x
  have H := localExtensionProperties_of_isUnif h0 hX ht
  obtain ⟨r, hr⟩ := exists_mem_boundedValuationMatrices H.ok.2.1 H.un γ⁻¹.val
  obtain ⟨M, hM⟩ := pow_eventually_bounded_of_charpoly_val_lt_one hX.2.1 ht hc (r + (c + 1))
  obtain ⟨q, q1, w, hq⟩ := exists_norm_approx_one_add_matrix hX (h0 ka K X ℚ 1 hX le_rfl).2.1 M _ (matrixTwistHom_matrixBaseChangeHom (γ.val - 1))
  have hA : ∀ V, liesOverPlace₄ X x V → ∀ p : Polynomial X.kb, MatrixBaseChangeHom X (γ.val - 1) ^ M * aeval (MatrixBaseChangeHom X (γ.val - 1)) p ∈
      BoundedValuationMatrices k V (V.1.valuation (algebraMap K X.L t) ^ ((r + (c + 1) : ℕ) : ℤ)) := fun V hV p => by
    rw [aeval_eq_sum_range, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [mul_smul_comm, ← pow_add, ← map_pow]
    exact Submodule.smul_mem _ _ ((baseChange_mem_boundedValuationMatrices_iff H hV).2 (hM i))
  rw [← io_val_sub_one] at hA hq
  obtain ⟨V, hV⟩ := H.ex
  obtain ⟨u, -, hu⟩ := exists_cong_eq_one_add_of_mem_boundedValuationMatrices (H.up V hV) (by omega) (hA V hV (-(-q) ^ M))
  obtain ⟨η, hη⟩ : IsUnit (aeval ((io X γ).val - 1) (1 + Polynomial.X * q)) := by
    obtain ⟨p, hp⟩ := one_sub_dvd_one_sub_pow (Polynomial.X * -q) M
    have : u.val = aeval ((io X γ).val - 1) (1 + Polynomial.X * q) * aeval ((io X γ).val - 1) p := by
      rw [hu, ← map_mul, ← sub_neg_eq_add 1 (_ * q), ← mul_neg, ← hp, mul_pow, map_sub, map_one, map_mul, aeval_X_pow, map_neg, mul_neg,
        ← sub_eq_add_neg]
    exact isUnit_of_mul_isUnit_left (this ▸ u.isUnit)
  rw [map_add, map_one, map_mul, aeval_X, ← sub_eq_iff_eq_add'] at hη
  refine ⟨η, ?_, mem_kb_iff_cong.2 fun W hW => congruence_mono (show (c : ℤ) ≤ (c + 1 : ℕ) by omega)
    (mem_kb_iff_cong.1 (mem_congruenceSubgroup_of_sub_one_mem H (by omega) fun V hV => ?_) W hW)⟩
  · rw [hη, aeval_eq_sum_range, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [mul_smul_comm, ← pow_succ']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have := neg_mem (mul_mem_boundedValuationMatrices (y := (io X γ)⁻¹.val) ((baseChange_mem_boundedValuationMatrices_iff H hV).2 hr) (hA V hV (Polynomial.X * w)))
    rwa [← zpow_add₀ (valuation_unif_pos₃ (H.up V hV)).ne', Nat.cast_add, neg_add_cancel_left, map_mul, aeval_X, ← (hq η hη).2, add_sub_cancel,
      mul_sub, Units.inv_mul, neg_sub] at this

theorem onePlusIdealIndexAndLang_of_localNorm : E0 → ClosureApproximationDescent → Lo.Nrm → OnePlusIdealIndexAndLang := by
  intro h0 _ _ ka K _ _ _ k x N J hJ
  by_cases h : ∃ X : Ce ka K, X.IsValidConstantExtension
  swap
  · exact ⟨0, fun X hX => (h ⟨X, hX⟩).elim⟩
  obtain ⟨Y, hY⟩ := h
  obtain ⟨t, ht⟩ := SUnitFiniteGeneration.unif_ex hY.2.1 x
  have := finite_residueField_place₂ hY x
  obtain ⟨r, b, hb⟩ := exists_isBasisModulo_of_integral ht (zero_le_one.trans hJ.1) (U := J.toSubmodule) (fun y hy => (hJ.2.1 y hy).1) le_rfl
  have z : ∀ a ∈ (⊥ : NonUnitalMatrixSubalgebra ka K k), a = 0 := fun a => NonUnitalAlgebra.mem_bot.1
  have D : CoordinatedLocalData x t N ⊥ J J (r := 0) Fin.elim0 b := ⟨hJ, hJ, (sup_eq_right.2 fun a ha => z a ha ▸ zero_mem _).symm,
    fun a ha _ _ => z a ha ▸ Commute.zero_left _, fun a ha c hc => ⟨mul_mem ha hc, mul_mem hc ha⟩,
    ⟨fun u => u.elim0, fun _ _ => Subsingleton.elim _ _, fun y hy => ⟨0, by simp [z y hy]⟩⟩, hb⟩
  refine ⟨r, fun X hX => ?_⟩
  have H := localExtensionProperties_of_isUnif h0 hX ht
  refine ⟨fun y hy => (exists_unit_sub_one_eq_of_mem_constantExtensionSpan H hJ.2.1 hy).imp fun g => sub_eq_iff_eq_add'.1,
    fun g => ⟨⟨sub_one_mem_constantExtensionSpan_of_mem_JJ H hJ, mem_onePlusExtendedSubalgebra_of_sub_one_mem_span⟩, ⟨fun h => ?_, tg_mem_JJ hX⟩, fun h => ?_⟩, fun γ => ⟨fun h => ?_, fun h => ?_⟩,
    fun _ => mem_jj_of_mem_kb H hJ, fun _ => mem_level_zero_of_mem_onePlusExtendedSubalgebra H hJ, ?_⟩
  · have := (nm_tg_mem_jj hX h (X.n - 1)).2
    rwa [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel (h0 ka K X ℚ 1 hX le_rfl).2.1, iterate_tg_degree_eq_self H] at this
  · obtain ⟨γ, j, hj, rfl⟩ := onePlus_coset_descent_hilbert90 H hJ h
    exact ⟨γ, by rwa [inv_mul_cancel_left]⟩
  · exact mem_of_matrixBaseChangeHom_mem_constantExtensionSpan hX (S := J.toSubmodule) (io_val_sub_one (X := X) γ ▸ sub_one_mem_constantExtensionSpan_of_mem_JJ H hJ h)
  · exact mem_onePlusExtendedSubalgebra_of_sub_one_mem_span (by rw [io_val_sub_one]; exact matrixBaseChangeHom_mem_constantExtensionSpan h)
  · have := hX.1
    rw [extendedConstantCombination_idx H D, Module.natCard_eq_pow_finrank (K := ka) (V := X.kb), hX.2.2.2.1, ← pow_mul, ← pow_mul, zero_add, mul_comm]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
