import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.RightBox
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGaloisProofs.EmptyConfigurationTerm ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {m : ℕ}

theorem line_eq_verticalLine_const (σ : ℝ) (t : Fin m → ℝ) : line σ t = ln (fun _ => σ) t := rfl

theorem g0_x (x u : Fin m → ℂ) : g0 x u = exp (∑ a, x a * u a) * g0 0 u := by
  rw [g0_split x u, g0_split 0 u]
  simp

set_option maxHeartbeats 800000 in
theorem configuration_measure_density {B : Base} (W : TowerWithFamilies B) (hB : B.toPlaces.HasBoundedNormMultiplicity) (π : Fin m → B.Form)
    {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hd : ∀ a p, ‖W.dat (π a) p‖ ≤ K * (nm p : ℝ) ^ (-θ))
    (hd' : ∀ a p, ‖W.dat (B.star (π a)) p‖ ≤ K * (nm p : ℝ) ^ (-θ))
    (hstar : ∀ a, W.dat (B.star (π a)) = st (W.dat (π a)))
    (hDE1 : ∀ a b, IsEntireRankinSelbergExtension W (B.star (π a)) (π b) (DEz W (B.star (π a)) (π b)))
    (hDE2 : ∀ a b, IsEntireRankinSelbergExtension W (π a) (B.star (π b)) (DEz W (π a) (B.star (π b))))
    (hDE3 : ∀ a b, IsEntireRankinSelbergExtension W (π a) (π b) (DEz W (π a) (π b)))
    (hRes : ∀ a, (W.Res (π a) : ℂ) ≠ 0)
    (hnz : ∀ a b, a ≠ b → ∀ s : ℝ, DEz W (π a) (π b) (s * I) ≠ 0)
    (C3 N3 : ℝ) (hN3 : 0 ≤ N3) (hDb3 : ∀ a b (s : ℝ), ‖DEz W (π a) (π b) (s * I)‖ ≤ C3 * (1 + |s|) ^ N3)
    (M M' : ℝ) (hM : 1 ≤ M) (hMM' : M < M')
    (CD ND : ℝ) (hND : 0 ≤ ND)
    (hDb : ∀ a b z, -2 * M ≤ z.re → z.re ≤ 2 → ‖DEz W (B.star (π a)) (π b) z‖ ≤ CD * (1 + ‖z‖) ^ ND)
    (γ : Fin m → ℂ → ℂ) (hγd : ∀ a z, -3 < z.re → z.re < -1 + θ / 2 → DifferentiableAt ℂ (γ a) z)
    (Cγ Nγ : ℝ) (hNγ : 0 ≤ Nγ) (hγb : ∀ a z, -2 ≤ z.re → z.re ≤ -1 → ‖γ a z‖ ≤ Cγ * (1 + ‖z‖) ^ Nγ)
    (g : Fin m → ℂ → ℂ) (hgd : ∀ a, DifferentiableOn ℂ (g a) {u | -2 < u.re ∧ u.re < M'})
    (hg : ∀ a u, -2 < u.re → u.re < -1 / 2 → g a u = u * γ a u * DualAsaiPlusFactor W π a u)
    (Cg Ng : ℝ) (hNg : 0 ≤ Ng) (hgb : ∀ a u, -1 ≤ u.re → u.re ≤ M → ‖g a u‖ ≤ Cg * (1 + ‖u‖) ^ Ng)
    (ν : Measure (Fin m → ℝ)) [IsFiniteMeasure ν] (d : (Fin m → ℝ) → ℂ) (hdm : Measurable d)
    (hd1 : ∀ t, ‖d t‖ ≤ 1)
    (heq3 : ∀ x : Fin m → ℂ, ∫ t, g0 x (line M t) * (∏ a, (W.Res (π a) : ℂ)) *
        (∏ a, ∏ b, if a ≠ b then DEz W (π a) (π b) (line M t a - line M t b) else 1) /
        Apm (-1) (∑ a, sh (W.dat (π a)) (line M t a)) * d t ∂ν =
      ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, g0 x (line (-2) t) *
        (∏ a, ∏ b, if a ≠ b ∧ π a = π b then line (-2) t a - line (-2) t b else 1) * (∏ a, γ a (line (-2) t a)) *
        Apm 1 (∑ a, sh (W.dat (B.star (π a))) (-line (-2) t a)))
    (F : (Fin m → ℝ) → ℂ) (hFc : Continuous F) (hFs : HasCompactSupport F) :
    ∫ t, F t * d t ∂ν = ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, F t * (∏ a, g a (line M t a) / line M t a *
      Apm (-1) (sh (W.dat (π a)) (line M t a)) / (W.Res (π a) : ℂ)) *
      ∏ a, ∏ b, if a < b then pfE W (π a, line M t a) (π b, line M t b) else 1 := by
  obtain ⟨hHc, hH0, CH, hHb⟩ := H0_props W π hB hK hθ hd hDE3 M hM hRes hnz C3 N3 hN3 hDb3
  have hP := box_P0 W π hB hK hθ hθ1 hd' hstar hDE1 γ hγd Cγ Nγ hNγ hγb
  have hF := box_F0 W π hDE1 g M M' (by linarith) hMM' hgd Cg Ng hNg hgb CD ND hND hDb
  have hPF : ∀ t, P0 W π γ (ln (fun _ => -1) t) = exp (∑ a, ln (fun _ => -1) t a ^ 2) * F1 W π g (ln (fun _ => -1) t) := by
    intro t
    rw [P0_eq hB hK hθ hθ1 hd' hstar hDE1 γ _ (fun a => by rw [re_verticalLine]; linarith),
      P1_eq_F1 γ g _ (fun a => by rw [re_verticalLine]; norm_num) (fun a => hg a _ (by rw [re_verticalLine]; norm_num) (by rw [re_verticalLine]; norm_num))]
  have hHρ : ∀ᵐ t, H0 W π (ln (fun _ => M) t) * rho W π g (ln (fun _ => M) t) =
      exp (∑ a, ln (fun _ => M) t a ^ 2) * F1 W π g (ln (fun _ => M) t) := by
    filter_upwards [ae_offdiag (m := m) (fun a b => π a = π b)] with t ht
    refine H0_rho hB hK hθ hd hstar hDE2 g _ M hM (fun a => re_verticalLine _ t a) hRes (fun a b hab => ?_) (fun a b hab he => ?_)
    · rw [ln_const_sub_ln_const]; exact hnz a b hab _
    · intro h0
      have := congrArg Complex.im (sub_eq_zero.2 h0)
      rw [ln_const_sub_ln_const] at this
      simp at this
      exact ht a b hab he (by linarith)
  have heq : ∀ x : Fin m → ℝ, ∫ t, exp (∑ a, (x a : ℂ) * ln (fun _ => M) t a) * H0 W π (ln (fun _ => M) t) * d t ∂ν =
      ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, exp (∑ a, (x a : ℂ) * ln (fun _ => -2) t a) * P0 W π γ (ln (fun _ => -2) t) := by
    intro x
    have h := heq3 fun a => (x a : ℂ)
    simp only [line_eq_verticalLine_const] at h
    have l1 : ∫ t, exp (∑ a, (x a : ℂ) * ln (fun _ => M) t a) * H0 W π (ln (fun _ => M) t) * d t ∂ν =
        ∫ t, g0 (fun a => (x a : ℂ)) (ln (fun _ => M) t) * (∏ a, (W.Res (π a) : ℂ)) *
          (∏ a, ∏ b, if a ≠ b then DEz W (π a) (π b) (ln (fun _ => M) t a - ln (fun _ => M) t b) else 1) /
          Apm (-1) (∑ a, sh (W.dat (π a)) (ln (fun _ => M) t a)) * d t ∂ν := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [H0]; rw [g0_x (fun a => (x a : ℂ))]; ring
    have l2 : ∫ t, exp (∑ a, (x a : ℂ) * ln (fun _ => -2) t a) * P0 W π γ (ln (fun _ => -2) t) =
        ∫ t, g0 (fun a => (x a : ℂ)) (ln (fun _ => -2) t) *
          (∏ a, ∏ b, if a ≠ b ∧ π a = π b then ln (fun _ => -2) t a - ln (fun _ => -2) t b else 1) *
          (∏ a, γ a (ln (fun _ => -2) t a)) * Apm 1 (∑ a, sh (W.dat (B.star (π a))) (-ln (fun _ => -2) t a)) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [P0, Dif]; rw [g0_x (fun a => (x a : ℂ))]; ring
    rw [l1, l2]
    exact h
  have key := integral_mul_density_eq_of_fourier ν d hdm hd1 M (by linarith) (P0 W π γ) (fun v => exp (∑ a, v a ^ 2) * F1 W π g v) hP hF hPF
    (fun t => H0 W π (ln (fun _ => M) t)) (fun t => rho W π g (ln (fun _ => M) t)) hHc hH0 CH hHb hHρ heq F hFc hFs
  rw [key]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [rho, line_eq_verticalLine_const]
  ring

end ArtinGaloisProofs.a12_s4
