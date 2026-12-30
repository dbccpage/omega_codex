import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.CharacteristicPolynomial.SemilinearMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.CharacteristicPolynomial.ShiftFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.CharacteristicPolynomial.Main

namespace AbsoluteGrothendieck.DifferentialModuleFamily
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}
variable {y : Point CC μ0 r} {σ : CC ≃+* CC} {v : CC}

theorem zero_Gr (y : Point CC μ0 r) (x : CC) (lam : ℝ) : (0 : Fin r → y.Ψ) ∈ y.GrowthSpace₂ x lam :=
  fun _ _ => ⟨0, fun k => by simp⟩

theorem charpoly_symmetry_image_basis (g : Sym y σ v) (hσ : ∀ c, ‖σ c‖ = ‖c‖) (hv : ‖v‖ = 1) (x l : CC) (lam : ℝ) (hl0 : l ≠ 0)
    (hδ : ‖σ x / v - x‖ ≤ ‖l‖) (hsub : y.GrowthSpace₂ (σ x / v) lam ⊆ y.GrowthSpace₂ x lam)
    {m : ℕ} (b : Fin m → Fin r → y.Ψ) (U : Matrix (Fin m) (Fin m) y.Ψ) (hb : LinearIndependent y.Ψ b)
    (hsp : (Submodule.span y.Ψ (Set.range b) : Set (Fin r → y.Ψ)) = y.GrowthSpace₂ x lam)
    (hsh : ∀ j, y.sh x (b j) = l • ∑ i, U i j • b i) (hU : ∀ i j, ‖U i j‖ ≤ 1) :
    y.IsGrowthSpaceCharPoly x lam l ((algebraMap CC y.Ψ (v * l / σ l))⁻¹ • U.map g.τ +
      algebraMap CC y.Ψ ((σ x / v - x) / l) • (1 : Matrix (Fin m) (Fin m) y.Ψ)).charpoly := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hln : ‖l‖ ≠ 0 := norm_ne_zero_iff.mpr hl0
  have hσl : σ l ≠ 0 := (map_ne_zero σ).mpr hl0
  have hli := linearIndependent_symmetry_image g b hb
  refine ⟨m, fun j => symmetrySemilinearMap g (b j), _, hli, ?_, fun j => ?_, fun i j => ?_, rfl⟩
  · rw [← hsp]
    congr 1
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le, hsp]
      rintro _ ⟨j, rfl⟩
      refine hsub (g_Gr g hv x lam _ ?_)
      rw [← hsp]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rw [finrank_span_eq_card hli, finrank_span_eq_card hb]
  · have h1 := symmetrySemilinearMap_shifted_nabla g hv0 x (b j)
    rw [hsh, g_csmul, map_sum] at h1
    simp only [symmetrySemilinearMap_smul] at h1
    have h2 : y.sh x (symmetrySemilinearMap g (b j)) = y.sh (σ x / v) (symmetrySemilinearMap g (b j)) + (σ x / v - x) • symmetrySemilinearMap g (b j) := by
      simp only [Point.sh, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_smul]
      abel
    have h3 : y.sh (σ x / v) (symmetrySemilinearMap g (b j)) = (v⁻¹ * σ l) • ∑ i, g.τ (U i j) • symmetrySemilinearMap g (b i) := by
      rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ hv0, one_smul]
    have h4 : ∑ i, ((algebraMap CC y.Ψ (v * l / σ l))⁻¹ • U.map g.τ +
        algebraMap CC y.Ψ ((σ x / v - x) / l) • (1 : Matrix (Fin m) (Fin m) y.Ψ)) i j • symmetrySemilinearMap g (b i) =
        (v * l / σ l)⁻¹ • ∑ i, g.τ (U i j) • symmetrySemilinearMap g (b i) + ((σ x / v - x) / l) • symmetrySemilinearMap g (b j) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, add_smul,
        Finset.sum_add_distrib, ← map_inv₀, algebraMap_smul, smul_assoc, ← Finset.smul_sum]
      congr 2
      simp [Matrix.one_apply, ite_smul]
    rw [h2, h3, h4, smul_add, smul_smul, smul_smul]
    congr 2 <;> field_simp
  · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, smul_eq_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_inv, norm_algebraMap_point, norm_div, norm_mul, hv, hσ, one_mul, div_self hln, inv_one,
        one_mul, g.τ_norm]
      exact hU i j
    · rw [norm_mul, norm_algebraMap_point, norm_div]
      refine mul_le_one₀ (div_le_one_of_le₀ hδ (norm_nonneg _)) (norm_nonneg _) ?_
      rw [Matrix.one_apply]
      split_ifs <;> simp

end
end AbsoluteGrothendieck.DifferentialModuleFamily
