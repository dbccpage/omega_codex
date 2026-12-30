import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GrowthSpaces.ModelIterates

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

theorem gr_link (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] (μ0 : ℝ) (r : ℕ) : LinkStatement CC μ0 r := by
  intro y y' R _ ι φ al D A B B' hle hal hal' hD hD' hB hB'
  obtain ⟨c, hc, h⟩ := gr_model_le y y' ι φ al D A B B' hle hal hal' hD hD' hB hB'
  refine ⟨fun Γ μ hμ h0 ⟨K, hK⟩ => ?_, fun x lam w hw s hs => ?_⟩
  · obtain ⟨d, hd, h2⟩ := gr_mulVec_le B'⁻¹
    let v : Fin r → Fin r → y.Ψ := fun j => B.mulVec fun i => ι ((Pi.single j 1 : Fin r → R) i)
    let v' : Fin r → Fin r → y'.Ψ := fun j => B'.mulVec fun i => φ ((Pi.single j 1 : Fin r → R) i)
    refine ⟨∑ j, d * c * K * ‖v j‖, fun P b w hP => ?_⟩
    have hw : w = ∑ j, (B'⁻¹.mulVec w j) • v' j := by
      have e : ∑ j, (B'⁻¹.mulVec w j) • (fun i => φ ((Pi.single j 1 : Fin r → R) i)) =
          B'⁻¹.mulVec w := by
        funext i
        simp [Finset.sum_apply, Pi.single_apply, apply_ite φ]
      simp only [v', ← Matrix.mulVec_smul]
      rw [← Matrix.mulVec_sum, e, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB'.1,
        Matrix.one_mulVec]
    conv_lhs => rw [hw]
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hj : ‖B'⁻¹.mulVec w j‖ ≤ d * ‖w‖ := (norm_le_pi_norm _ j).trans (h2 w)
    have hn : 0 ≤ K * b * ‖v j‖ := (norm_nonneg _).trans (hK P b (v j) hP)
    rw [y'.gr_aeval_smul P _ (Nat.lt_succ_self _)]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.nonempty_range_add_one
      fun k _ => ?_
    refine (norm_smul_le _ _).trans ?_
    have hk : 0 < μ ^ k := pow_pos hμ k
    have h3 : ‖(⇑y'.D)^[k] (B'⁻¹.mulVec w j)‖ ≤ μ ^ k * (d * ‖w‖) :=
      (y'.gr_D_iter_le _ k).trans (mul_le_mul (pow_le_pow_left₀ y.point_derivation_bound_nonneg h0 k) hj
        (norm_nonneg _) hk.le)
    have h4 : ‖aeval y'.na (hasseDeriv k P) (v' j)‖ ≤ c * (K * (b / μ ^ k) * ‖v j‖) :=
      (h _ _).trans (mul_le_mul_of_nonneg_left (hK _ _ (v j) (polynomialBoundedOnDiscs_hasseDeriv hμ hP k)) hc)
    refine (mul_le_mul h3 h4 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  · obtain ⟨K, hK⟩ := hw s hs
    refine ⟨c * K, fun k => ?_⟩
    have e : ∀ z : Point CC μ0 r, aeval z.na ((X - C x) ^ k) = z.sh x ^ k := by
      intro z
      simp [Point.sh, Algebra.algebraMap_eq_smul_one]
    have h1 := h ((X - C x) ^ k) w
    rw [e, e] at h1
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left (hK k) hc)

end
end AbsoluteGrothendieck.DifferentialModuleFamily
