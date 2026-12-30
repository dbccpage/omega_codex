import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.CharacteristicPolynomial.MovedGrowthSpaces

namespace AbsoluteGrothendieck.DifferentialModuleFamily
noncomputable section

theorem weightSetSymmetric_of_gradedSenMatrix (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] (μ0 : ℝ) (r : ℕ) (hGr : GradedOrGrowthStatement CC μ0 r) : SymAuxiliaryStatement CC μ0 r := by
  have hCP := polynomialExistsUnique_of_gradedSenMatrix CC μ0 r hGr
  intro y σ v g hσ hv1
  have hv : ‖v‖ = 1 := by
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := v - 1) (y := (1 : CC))
      (by rw [norm_one]; exact hv1.ne)
    rw [sub_add_cancel, norm_one, max_eq_right hv1.le] at h
    exact h
  obtain ⟨h0, -, hmono, -, -⟩ := hGr y
  refine ⟨fun x lam => ⟨fun w hw => g_Gr g hv x lam w hw, fun h => ?_⟩, ?_⟩
  · refine Set.eq_singleton_iff_unique_mem.mpr ⟨zero_Gr y x lam, fun w hw => ?_⟩
    have h1 := g_Gr g hv x lam w hw
    rw [h] at h1
    exact eq_zero_of_symmetrySemilinearMap_eq_zero g w h1
  · intro x l lam e P hμ hl he hve hδ hP k hk
    have hlam : 0 ≤ lam := h0.trans hμ
    have hlpos : 0 < ‖l‖ := lt_of_le_of_lt hlam hl
    have hl0 : l ≠ 0 := norm_pos_iff.mp hlpos
    have hσl : σ l ≠ 0 := (map_ne_zero σ).mpr hl0
    obtain ⟨m, b, U, hb, hsp, hsh, hU, rfl⟩ := id hP
    have hP' := charpoly_symmetry_image_basis g hσ hv x l lam hl0 (hδ.trans hl.le) (hmono _ _ lam lam hlam le_rfl hδ)
      b U hb hsp hsh hU
    have hu := ((hCP y x l lam hμ hl).2.2 _ _ hP' hP).2
    have hdeg : U.charpoly.natDegree = m := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [hdeg] at hk ⊢
    have key := norm_charpoly_coeff_shift_sub_le m U g.τ (algebraMap CC y.Ψ (v * l / σ l)) (algebraMap CC y.Ψ ((σ x / v - x) / l))
      (algebraMap CC y.Ψ l) (algebraMap CC y.Ψ (σ l)) (algebraMap CC y.Ψ v) (μ0 / ‖l‖) e hU
      (by rw [norm_algebraMap_point, norm_div, norm_mul, hv, hσ, one_mul, div_self hlpos.ne'])
      (by rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hσl])
      (by rw [← map_one (algebraMap CC y.Ψ), ← map_sub, norm_algebraMap_point]; exact hve)
      (by rw [norm_algebraMap_point, norm_div]; exact div_le_one_of_le₀ (hδ.trans hl.le) (norm_nonneg _))
      (by rw [norm_algebraMap_point, norm_algebraMap_point, hσ]) (by rw [norm_algebraMap_point]; exact hlpos) (by positivity) he hu k hk
    rw [← map_mul, mul_div_cancel₀ _ hl0, norm_algebraMap_point] at key
    simp only [Algebra.smul_def, map_mul, map_pow, map_natCast, mul_assoc] at key ⊢
    exact key

end
end AbsoluteGrothendieck.DifferentialModuleFamily
