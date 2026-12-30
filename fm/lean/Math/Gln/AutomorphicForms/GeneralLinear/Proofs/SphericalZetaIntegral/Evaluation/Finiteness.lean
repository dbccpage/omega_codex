import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.ZetaIntegralTerm

open Matrix MeasureTheory Complex
open scoped Classical Topology ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalZetaEvaluation
open GeneralLinearForms.GodementJacquet GeneralLinearForms.Proofs₂.LocalEigenvectorZetaIntegral

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] [IsUltrametricDist K] {m : ℕ}

theorem bounded_by_one_iff_norm_le_one {x : Fin (m + 1) → Fin (m + 1) → K} : IsIntegralLastRowNear (1 : ℝ) x ↔ ∀ a b, ‖x a b‖ ≤ 1 :=
  ⟨fun h => h.1, fun h => ⟨h, fun b => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h _ _) (by rw [norm_neg]; split_ifs <;> simp))⟩⟩

theorem ball_fin (μ : Measure K) [μ.IsAddHaarMeasure] : muM μ (m + 1) (m + 1) (Metric.closedBall 0 1) ≠ ⊤ := by
  unfold muM
  have : SigmaFinite μ := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin (m + 1) => μ) := inferInstance
  exact (isCompact_closedBall _ _).measure_lt_top.ne

theorem fin_gen (μ : Measure K) [μ.IsAddHaarMeasure]
    (hlin : ∀ g : GL (Fin (m + 1)) K, (muM μ (m + 1) (m + 1)).map (fun x => of.symm (g.val * of x)) = ENNReal.ofReal (‖g.val.det‖⁻¹ ^ (m + 1)) • muM μ (m + 1) (m + 1))
    (t : ℝ) (ht : 0 < t) (S : Set (GL (Fin (m + 1)) K)) (h1 : ∀ x ∈ S, IsIntegralLastRowNear 1 (of.symm x.val) ∧ ‖x.val.det‖ = t)
    (h2 : ∀ x ∈ S, ∀ y ∈ S, ∀ κ κ' : GL (Fin (m + 1)) K, of.symm κ.val ∈ (LastRowLevelSet 1 : Set (Mx (m + 1) K)) → of.symm κ'.val ∈ (LastRowLevelSet 1 : Set (Mx (m + 1) K)) →
      x * κ = y * κ' → x = y) : S.Finite := by
  have hv := vol_pos (m := m) μ (c := 1) one_pos
  have hsub : ∀ i : S, AA 1 i.1 ⊆ Metric.closedBall (0 : Mx (m + 1) K) 1 := by
    intro i x hx
    obtain ⟨κ, hκ, e1⟩ := exists_lastRowLevelSet_factor_of_mem_coset hx
    have : IsIntegralLastRowNear 1 (of.symm (i.1 * κ).val) := PO_matrix_mul (h1 _ i.2).1 hκ.1
    rw [← e1] at this
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro a; rw [pi_norm_le_iff_of_nonneg zero_le_one]; exact this.1 a
  have hfin : ∀ i : S, muM μ (m + 1) (m + 1) (AA 1 i.1) ≠ ⊤ := fun i => ((measure_mono (hsub i)).trans_lt (ball_fin μ).lt_top).ne
  have H := Measure.finite_const_le_meas_of_disjoint_iUnion (muM μ (m + 1) (m + 1)) (ε := ENNReal.ofReal (t ^ (m + 1) * (muM μ (m + 1) (m + 1)).real (LastRowLevelSet 1)))
    (ENNReal.ofReal_pos.2 (by positivity)) (As := fun i : S => AA 1 i.1) (fun i => measurableSet_AA one_ne_zero _) ?_ ?_
  · have : {i : S | ENNReal.ofReal (t ^ (m + 1) * (muM μ (m + 1) (m + 1)).real (LastRowLevelSet 1)) ≤ muM μ (m + 1) (m + 1) (AA 1 i.1)} = Set.univ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [← (h1 _ i.2).2, ← measureReal_AA_eq_norm_det_pow_mul μ one_ne_zero i.1 (hlin _), measureReal_def, ENNReal.ofReal_toReal (hfin i)]
    rw [this] at H
    exact Set.finite_coe_iff.1 (Set.finite_univ_iff.1 H)
  · intro i i' hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    obtain ⟨κ, hκ, e1⟩ := exists_lastRowLevelSet_factor_of_mem_coset hx
    obtain ⟨κ', hκ', e2⟩ := exists_lastRowLevelSet_factor_of_mem_coset hx'
    exact Subtype.ext (h2 _ i.2 _ i'.2 κ κ' hκ hκ' (Units.ext (e1.symm.trans e2)))
  · exact ((measure_mono (Set.iUnion_subset hsub)).trans_lt (ball_fin μ).lt_top).ne

end GeneralLinearForms.Proofs₂.SphericalZetaEvaluation
