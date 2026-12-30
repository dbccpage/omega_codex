import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.GaussNormComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.GaussNormLowerBound

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Norm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Rho AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)
  (H : Subgroup s.Γ) (bp : s.IsPlaneBase H)

theorem gaussNorm_polynomialToPlaneHom_bounds_atEveryPrime : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (hT : s.S.T ⊆ (s.S.lat n : Set (padicRationalSpace p s.S.h)))
    (P : Polynomial (s.S.A n (thetaBaseField₂AtEveryPrime s))), (s.pb H bp).A n ⊤ (polynomialToPlaneHomAtEveryPrime s n P) ∧
    P.gaussNorm (supNormAbsoluteValueAtEveryPrime s n hT) ((s.pb H bp).ρ n) ≤ (s.pb H bp).gn n (polynomialToPlaneHomAtEveryPrime s n P) ∧
    (s.pb H bp).gn n (polynomialToPlaneHomAtEveryPrime s n P) ≤ C * P.gaussNorm (supNormAbsoluteValueAtEveryPrime s n hT) ((s.pb H bp).ρ n) := by
  classical
  obtain ⟨CF, hCF⟩ := AbsoluteGrothendieck.UniformSenBounds.Core.gaussFieldComponentBound_holds s.S s.hN s.hM s.S.F' s.S.F'_closed le_rfl
    ⟨{1}, fun x hx => ⟨fun _ => x, fun _ => hx, by simp⟩⟩
  refine ⟨max CF 1, le_max_right _ _, fun n hT P => ?_⟩
  obtain ⟨Ξ, hΞ⟩ := (s.pb H bp).Xi_ex n
  obtain ⟨hsep, u, hu, hx, hR⟩ := polynomialToPlaneHom_components_representatives_atEveryPrime s n H bp hΞ P
  have hρ := (s.pb H bp).ρ_pos n
  have hut : ∀ i a, u i a ∈ s.S.PolydiscTateAlgebra ⊤ := fun i a => ⟨(hu i a).1, fun _ => Subfield.mem_top _⟩
  have hg0 := ((s.pb H bp).componentNorm_nonneg_and_spectralNorm_nonneg n (polynomialToPlaneHomAtEveryPrime s n P)).1
  have hG0 := P.gaussNorm_nonneg (supNormAbsoluteValueAtEveryPrime s n hT) hρ.le
  refine ⟨A_of_Rn_atEveryPrime _ hR, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := P.exists_eq_gaussNorm (supNormAbsoluteValueAtEveryPrime s n hT) ((s.pb H bp).ρ n)
    rw [hi]
    by_cases hiN : i < P.natDegree + 1
    · rw [← le_div_iff₀ (pow_pos hρ i)]
      show s.S.snorm (P.coeff i : s.S.Ainf) ≤ _
      rw [hx i]
      refine snorm_sum_mono_le s.S _ _ (fun a _ => hut i a) (div_nonneg hg0 (pow_pos hρ i).le)
        fun a ha => ?_
      obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.1 ha
      rw [le_div_iff₀ (pow_pos hρ i)]
      exact (le_gaussNorm_planePowerSum₂_atEveryPrime s n H bp _ (fun i => u i (scaledLatticeVector₃AtEveryPrime s n ξ)) (fun i => hu i _) hiN).trans
        (((s.pb H bp).componentNorm_isLUB_of_decomposition ((s.pb H bp).Xi_sep hΞ) hR).1 ξ hξ)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
      exact hg0
  · have hc : 0 ≤ max CF 1 * P.gaussNorm (supNormAbsoluteValueAtEveryPrime s n hT) ((s.pb H bp).ρ n) :=
      mul_nonneg (zero_le_one.trans (le_max_right _ _)) hG0
    refine (s.pb H bp).componentNorm_le_of_decomposition hR hc fun ξ hξ => gaussNorm_planePowerSum_le₂_atEveryPrime s n H bp _ _ (fun i => hut i _) hc fun i _ => ?_
    have h1 := hCF n hT (Ξ.image (scaledLatticeVector₃AtEveryPrime s n)) (u i) (fun a ha => ⟨by
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
      exact scaledLatticeVector_mem_lattice₂_atEveryPrime s n b, (hu i a).1, fun I => thetaBaseField_le_base_field_atEveryPrime s ((hu i a).2 I)⟩) hsep _ (Finset.mem_image_of_mem _ hξ)
    rw [← hx i] at h1
    have h2 : s.S.snorm (P.coeff i : s.S.Ainf) * (s.pb H bp).ρ n ^ i ≤ _ :=
      P.le_gaussNorm (supNormAbsoluteValueAtEveryPrime s n hT) hρ.le i
    have h3 : 0 ≤ s.S.snorm (P.coeff i : s.S.Ainf) := (supNormAbsoluteValueAtEveryPrime s n hT).nonneg _
    calc _ ≤ max CF 1 * s.S.snorm (P.coeff i : s.S.Ainf) * (s.pb H bp).ρ n ^ i :=
          mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h3))
            (pow_pos hρ i).le
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h2 (zero_le_one.trans (le_max_right _ _))

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Norm

end
