import Gln.ArtinConjecture.GaloisFields.LFunctions.ShellIntegrals.IntegrandBound
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShellIntegralContinuity
variable {x : LF}

variable {k : ℕ}

theorem ae_ne_zero (D : Ms x) : ∀ᵐ t ∂D.dx, t ≠ (0 : x.K) := by
  have := D.haar
  have h : D.dx {(0 : x.K)} = 0 := measure_singleton 0
  exact ae_iff.2 (by simpa using h)

theorem exists_finT_le_indicator_closedBall {D : Ms x} {W : x.G (k + 2) → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x (k + 2)} (s : ℂ)
    (a : Fin (k + 2) → ℤ) (hE : IsElementaryFunction D f m Φ) (hW : ∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g)
    (hK : ∀ g j : x.G (k + 2), InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) :
    ∃ (Kt : ℝ≥0∞) (R : ℝ), Kt ≠ ∞ ∧ ∀ t : x.K, t ≠ 0 →
      ArtinGalois.ShellFunctionIntegrals.shellAbsoluteLintegral D W Φ s a t ≤ (Metric.closedBall (0 : x.K) R).indicator (fun _ => Kt) t := by
  have := D.haar
  have := D.haarK (k + 2)
  obtain ⟨K₀, R, hK₀, hb⟩ := exists_integrand_bound_and_support s a hE hK
  set box : Set (Fin (k + 1) → x.K) := Set.univ.pi fun _ => Metric.closedBall (0 : x.K) R with hbox
  have hboxm : MeasurableSet box := MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hboxf : (Measure.pi fun _ : Fin (k + 1) => D.dx) box ≠ ∞ := by
    rw [hbox, Measure.pi_pi]
    exact (ENNReal.prod_lt_top fun i _ => (isCompact_closedBall (0 : x.K) R).measure_lt_top).ne
  have hkf : D.dk (k + 2) Set.univ ≠ ∞ := isCompact_univ.measure_lt_top.ne
  refine ⟨D.dk (k + 2) Set.univ * (ENNReal.ofReal K₀ * (Measure.pi fun _ : Fin (k + 1) => D.dx) box), R,
    ENNReal.mul_ne_top hkf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hboxf), fun t ht => ?_⟩
  unfold ArtinGalois.ShellFunctionIntegrals.shellAbsoluteLintegral
  by_cases htR : t ∈ Metric.closedBall (0 : x.K) R
  · rw [Set.indicator_of_mem htR]
    have hpt : ∀ (kk : RamanujanSelberg.KO x.v (k + 2)) (v : Fin (k + 1) → x.K),
        ‖ArtinGalois.ShellFunctionIntegrals.ShellFunction D W Φ s a t (uL (n := k + 2) v * (ArtinGalois.ShellFunctionIntegrals.pw D a * kk.1.val))‖ₑ ≤
          box.indicator (fun _ => ENNReal.ofReal K₀) v := by
      intro kk v
      rw [Ft_uL_eq_of_left_equivariant s a hW kk t v]
      by_cases h0 : ShellIntegrandInCoordinates₂ D W Φ s a kk t v = 0
      · rw [h0, enorm_zero]; exact bot_le
      · have hv : v ∈ box := fun i _ => by
          rw [Metric.mem_closedBall, dist_zero_right]; exact ((hb kk t v ht).2 h0).2 i
        rw [Set.indicator_of_mem hv, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hb kk t v ht).1
    calc _ ≤ ∫⁻ (kk : RamanujanSelberg.KO x.v (k + 2)), ∫⁻ (v : Fin (k + 1) → x.K), box.indicator (fun _ => ENNReal.ofReal K₀) v
            ∂Measure.pi (fun _ => D.dx) ∂D.dk (k + 2) :=
          lintegral_mono fun kk => lintegral_mono fun v => hpt kk v
      _ = _ := by
          rw [lintegral_indicator_const hboxm, lintegral_const, mul_comm]
  · rw [Set.indicator_of_notMem htR]
    have hpt : ∀ (kk : RamanujanSelberg.KO x.v (k + 2)) (v : Fin (k + 1) → x.K),
        ‖ArtinGalois.ShellFunctionIntegrals.ShellFunction D W Φ s a t (uL (n := k + 2) v * (ArtinGalois.ShellFunctionIntegrals.pw D a * kk.1.val))‖ₑ ≤ 0 := by
      intro kk v
      rw [Ft_uL_eq_of_left_equivariant s a hW kk t v]
      by_cases h0 : ShellIntegrandInCoordinates₂ D W Φ s a kk t v = 0
      · rw [h0, enorm_zero]
      · exact absurd (by rw [Metric.mem_closedBall, dist_zero_right]; exact ((hb kk t v ht).2 h0).1) htR
    calc _ ≤ ∫⁻ (kk : RamanujanSelberg.KO x.v (k + 2)), ∫⁻ (v : Fin (k + 1) → x.K), (0 : ℝ≥0∞)
            ∂Measure.pi (fun _ => D.dx) ∂D.dk (k + 2) :=
          lintegral_mono fun kk => lintegral_mono fun v => hpt kk v
      _ = 0 := by simp

theorem finT_ne_top_and_lintegral_ne_top {D : Ms x} {W : x.G (k + 2) → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x (k + 2)} (s : ℂ)
    (a : Fin (k + 2) → ℤ) (hE : IsElementaryFunction D f m Φ) (hW : ∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g)
    (hK : ∀ g j : x.G (k + 2), InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) :
    (∀ t : x.K, t ≠ 0 → ArtinGalois.ShellFunctionIntegrals.shellAbsoluteLintegral D W Φ s a t ≠ ∞) ∧ ∫⁻ t, ArtinGalois.ShellFunctionIntegrals.shellAbsoluteLintegral D W Φ s a t ∂D.dx ≠ ∞ := by
  have := D.haar
  obtain ⟨Kt, R, hKt, hle⟩ := exists_finT_le_indicator_closedBall s a hE hW hK
  refine ⟨fun t ht => ne_top_of_le_ne_top hKt ((hle t ht).trans ?_), ?_⟩
  · by_cases h : t ∈ Metric.closedBall (0 : x.K) R
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]; exact bot_le
  · refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae ((ae_ne_zero D).mono fun t ht => hle t ht))
    rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
    exact ENNReal.mul_ne_top hKt (isCompact_closedBall (0 : x.K) R).measure_lt_top.ne

end ArtinGaloisProofs.ShellIntegralContinuity
