import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Derivation.TateExtension

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter Topology

noncomputable section

def tateGaussNormComplete : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] (m : ℕ)
    (f : ℕ → MvPowerSeries (Fin m) F), (∀ n, IsRestricted (fun _ => (1 : ℝ)) (f n)) →
    (∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ q ≥ N, polyradiusGaussNorm (fun _ => (1 : ℝ)) (f p - f q) ≤ ε) →
    ∃ h : MvPowerSeries (Fin m) F, IsRestricted (fun _ => (1 : ℝ)) h ∧
      ∀ ε > 0, ∃ N, ∀ p ≥ N, polyradiusGaussNorm (fun _ => (1 : ℝ)) (f p - h) ≤ ε

theorem tateGaussNormComplete_thm : tateGaussNormComplete := by
  intro F _ _ _ m f hfR hC
  have hsub : ∀ p q, IsRestricted (fun _ => (1 : ℝ)) (f p - f q) := fun p q =>
    (MvPowerSeries.IsRestricted.subring (R := F) (fun _ : Fin m => (1 : ℝ))).sub_mem (hfR p) (hfR q)
  have hcau : ∀ t, CauchySeq (fun n => coeff t (f n)) := fun t => by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := hC (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact ((norm_coeff_le_unitRadius_gaussNorm (hsub n N) t).trans (hN n hn N le_rfl)).trans_lt (half_lt_self hε)
  choose c hc using fun t => cauchySeq_tendsto_of_complete (hcau t)
  let h : MvPowerSeries (Fin m) F := fun t => c t
  have hcoeff : ∀ t, coeff t h = c t := fun t => rfl
  have hunif : ∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ t, ‖coeff t (f p) - c t‖ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, fun p hp t => ?_⟩
    have ht : Tendsto (fun q => ‖coeff t (f p) - coeff t (f q)‖) atTop (𝓝 ‖coeff t (f p) - c t‖) :=
      ((hc t).const_sub _).norm
    refine le_of_tendsto ht (eventually_atTop.mpr ⟨N, fun q hq => ?_⟩)
    rw [← map_sub]
    exact (norm_coeff_le_unitRadius_gaussNorm (hsub p q) t).trans (hN p hp q hq)
  refine ⟨h, ?_, fun ε hε => ?_⟩
  · show Tendsto (fun t => ‖coeff t h‖ * t.prod ((fun _ : Fin m => (1 : ℝ)) · ^ ·)) cofinite (𝓝 0)
    simp only [finsupp_prod_unitRadius_pow, mul_one]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
    have hev := (tendsto_norm_coeff_of_isRestricted_unitRadius (hfR N)).eventually (Iic_mem_nhds (half_pos hε))
    filter_upwards [hev] with t ht
    have ht' : ‖coeff t (f N)‖ ≤ ε / 2 := ht
    have h1 : ‖c t‖ ≤ ε / 2 := by
      have : c t = coeff t (f N) - (coeff t (f N) - c t) := by ring
      rw [this, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht' ?_)
      rw [norm_neg]
      exact hN N le_rfl t
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hcoeff]
    linarith [half_lt_self hε]
  · obtain ⟨N, hN⟩ := hunif ε hε
    refine ⟨N, fun p hp => polyradiusGaussNorm_le_of_forall_le hε.le fun t => ?_⟩
    rw [finsupp_prod_unitRadius_pow, mul_one, map_sub, hcoeff]
    exact hN p hp t

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
