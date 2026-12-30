import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.CosetCardinalityBound
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem index_condition_top {k : Type} [Field k] {m : ℕ} (γ : GL (Fin m) k) : IsUnipotentFromRow m γ := fun a _ ha _ => absurd a.2 (not_lt.2 ha)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem count_le (K : Set (G k m)) (t g : G k m) (s : Finset (GL (Fin m) k))
    (hs : ∀ γ, t⁻¹ * rat γ * t ∈ K * K⁻¹ → γ ∈ s) :
    ∑' γ : {γ : GL (Fin m) k // IsUnipotentFromRow m γ}, K.indicator (fun _ => (1 : ℝ≥0∞)) (t⁻¹ * (rat γ.1 * g)) ≤ s.card := by
  by_cases hne : ∃ γ0 : GL (Fin m) k, t⁻¹ * (rat γ0 * g) ∈ K
  · obtain ⟨γ0, h0⟩ := hne
    calc _ ≤ ∑' γ : {γ : GL (Fin m) k // IsUnipotentFromRow m γ}, ∑ δ ∈ s,
          (if γ = ⟨δ * γ0, index_condition_top _⟩ then (1 : ℝ≥0∞) else 0) := by
          refine ENNReal.tsum_le_tsum fun γ => ?_
          by_cases hγ : t⁻¹ * (rat γ.1 * g) ∈ K
          · rw [Set.indicator_of_mem hγ]
            have hd : γ.1 * γ0⁻¹ ∈ s := hs _ (by
              have e : t⁻¹ * rat (γ.1 * γ0⁻¹) * t = (t⁻¹ * (rat γ.1 * g)) * (t⁻¹ * (rat γ0 * g))⁻¹ := by
                rw [map_mul, map_inv]; group
              rw [e]; exact Set.mul_mem_mul hγ (Set.inv_mem_inv.2 h0))
            refine le_trans ?_ (Finset.single_le_sum
              (f := fun δ => if γ = ⟨δ * γ0, index_condition_top _⟩ then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) hd)
            rw [if_pos (Subtype.ext (by simp))]
          · rw [Set.indicator_of_notMem hγ]; exact zero_le
      _ = ∑ δ ∈ s, ∑' γ : {γ : GL (Fin m) k // IsUnipotentFromRow m γ}, (if γ = ⟨δ * γ0, index_condition_top _⟩ then (1 : ℝ≥0∞) else 0) :=
          Summable.tsum_finsetSum fun _ _ => ENNReal.summable
      _ = ∑ δ ∈ s, (1 : ℝ≥0∞) := by simp only [tsum_ite_eq]
      _ = s.card := by simp
  · simp only [not_exists] at hne
    have : ∑' γ : {γ : GL (Fin m) k // IsUnipotentFromRow m γ}, K.indicator (fun _ => (1 : ℝ≥0∞)) (t⁻¹ * (rat γ.1 * g)) = 0 :=
      ENNReal.tsum_eq_zero.2 fun γ => Set.indicator_of_notMem (hne γ.1) _
    rw [this]; exact zero_le

theorem main : St_base → SliceMeasureIntegration → St_cnt → IntegralOverTranslatedCompactBound := by
  intro hb hslz hcnt k _ _ _ m K h0 hK
  have hom := (hb.om k m).lnd
  obtain ⟨C0, r, hC⟩ := hcnt k m (K * K⁻¹) (hK.mul hK.inv)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hom.1.continuousOn
  obtain ⟨R', hR'⟩ : ∃ R', R' = max R 0 := ⟨_, rfl⟩
  have RR : R ≤ R' := hR' ▸ le_max_left _ _
  have R0 : 0 ≤ R' := hR' ▸ le_max_right _ _
  refine ⟨2 * R' * C0, r, fun x B hB hx f hf hinv hZ => ?_⟩
  obtain ⟨s, hcard, hs⟩ := hC x B hB hx
  obtain ⟨t, ht⟩ : ∃ t : G k m, t = dg fun i => zr k (x i) := ⟨_, rfl⟩
  rw [← ht] at hs ⊢
  have l1 : lnd (1 : G k m) = 0 := by have := hom.2.1 1 1; rw [mul_one] at this; linarith
  have linv : ∀ g : G k m, lnd g⁻¹ = - lnd g := fun g => by
    have := hom.2.1 g⁻¹ g; rw [inv_mul_cancel, l1] at this; linarith
  have hKm : MeasurableSet K := hK.measurableSet
  have C00 : 0 ≤ C0 * Real.exp (r * B) := (Nat.cast_nonneg _).trans hcard
  obtain ⟨F, hFd⟩ : ∃ F : G k m → ℝ≥0∞, F = fun g => K.indicator (fun _ => 1) (t⁻¹ * g) * f g := ⟨_, rfl⟩
  have hF : Measurable F := hFd ▸ ((measurable_const.indicator hKm).comp (measurable_const_mul t⁻¹)).mul hf
  have e1 : ∫⁻ y in K, f (t * y) ∂Measure.haar = ∫⁻ g, F g ∂Measure.haar := by
    rw [← lintegral_mul_left_eq_self F t, ← lintegral_indicator hKm]
    congr 1; funext y
    rw [hFd]
    simp only [inv_mul_cancel_left]
    by_cases hy : y ∈ K <;> simp [hy]
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ → ℝ≥0∞, ρ = (Set.Icc (lnd t - R') (lnd t + R')).indicator 1 := ⟨_, rfl⟩
  have hρ : Measurable ρ := hρd ▸ measurable_one.indicator measurableSet_Icc
  have hpt : ∀ g, ∑' γ : {γ // IsUnipotentFromRow m γ}, F (rat γ.1 * g) ≤ ENNReal.ofReal (C0 * Real.exp (r * B)) * (f g * ρ (lnd g)) := by
    intro g
    have e : ∀ γ : {γ // IsUnipotentFromRow m γ}, F (rat γ.1 * g) = K.indicator (fun _ => 1) (t⁻¹ * (rat γ.1 * g)) * f g :=
      fun γ => by rw [hFd]; beta_reduce; rw [hinv γ.1 g γ.2]
    simp_rw [e]
    rw [ENNReal.tsum_mul_right]
    by_cases hg : lnd g ∈ Set.Icc (lnd t - R') (lnd t + R')
    · rw [hρd, Set.indicator_of_mem hg, Pi.one_apply, mul_one]
      gcongr
      refine (count_le K t g s hs).trans ?_
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcard
    · have : ∑' γ : {γ // IsUnipotentFromRow m γ}, K.indicator (fun _ => (1 : ℝ≥0∞)) (t⁻¹ * (rat γ.1 * g)) = 0 := by
        refine ENNReal.tsum_eq_zero.2 fun γ => Set.indicator_of_notMem (fun hm => hg ?_) _
        have hh := hR _ hm
        rw [hom.2.1, hom.2.1, hom.2.2, linv, Real.norm_eq_abs] at hh
        obtain ⟨h1, h2⟩ := abs_le.1 hh
        exact ⟨by linarith, by linarith⟩
      rw [this, zero_mul]; exact zero_le
  have hlm : Measurable (lnd : G k m → ℝ) := hom.1.measurable
  rw [e1, (hb.qm k m m).2.2.1 F hF]
  calc ∫⁻ g, ∑' γ : {γ // IsUnipotentFromRow m γ}, F (rat γ.1 * g) ∂qm k m m
      ≤ ∫⁻ g, ENNReal.ofReal (C0 * Real.exp (r * B)) * (f g * ρ (lnd g)) ∂qm k m m := lintegral_mono hpt
    _ = ENNReal.ofReal (C0 * Real.exp (r * B)) * ∫⁻ g, f g * ρ (lnd g) ∂qm k m m :=
        lintegral_const_mul _ (hf.mul (hρ.comp hlm))
    _ = ENNReal.ofReal (C0 * Real.exp (r * B)) * ((∫⁻ u, ρ u) * ∫⁻ g, f g ∂mu0 k m) := by
        rw [(((hslz k m h0).2 f hf hinv).1 hZ).1 ρ hρ]
    _ = ENNReal.ofReal (C0 * Real.exp (r * B)) * (ENNReal.ofReal (2 * R') * ∫⁻ g, f g ∂mu0 k m) := by
        rw [hρd, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
        congr 3; ring
    _ = ENNReal.ofReal (2 * R' * C0 * Real.exp (r * B)) * ∫⁻ g, f g ∂mu0 k m := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul C00]
        congr 2; ring

end GeneralLinearForms.Proofs₂.CosetCardinalityBound
