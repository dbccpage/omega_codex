import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Unfolding.MajorantMeasurable

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldedMajorantBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem tsum_mul_haar_le_lintegral_translateSupMajorant (A : G k (m + 1) → G k m → ℂ) (C' : ℝ) (hFm : Measurable (TranslateSupMajorant A C')) (ho : OmApi k m) [Countable (RationalUnipotentCosets k m)]
    (x : G k m) (U : Set (G k m)) (hUO : U ⊆ (BoundedEntriesSet₂ 2 : Set (G k m))) :
    (∑' γ : RationalUnipotentCosets k m, ⨆ o' ∈ (BoundedEntriesSet₂ C' : Set (G k (m + 1))), ‖A o' (rat γ.out * x)‖ₑ) * Measure.haar U ≤
      ∫⁻ o in U, ∑' γ : RationalUnipotentCosets k m, TranslateSupMajorant A C' (rat γ.out * (x * o)) ∂Measure.haar := by
  have hm : ∀ γ : RationalUnipotentCosets k m, Measurable fun o => TranslateSupMajorant A C' (rat γ.out * (x * o)) :=
    fun γ => hFm.comp ((measurable_const_mul (rat γ.out)).comp (measurable_const_mul x))
  rw [← ENNReal.tsum_mul_right, lintegral_tsum fun γ => (hm γ).aemeasurable]
  refine ENNReal.tsum_le_tsum fun γ => ?_
  rw [← setLIntegral_const]
  refine setLIntegral_mono (hm γ) fun o hoU => ?_
  have hoO := hUO hoU
  show _ ≤ TranslateSupMajorant A C' (rat γ.out * (x * o))
  unfold TranslateSupMajorant
  refine iSup₂_mono fun o' _ => ?_
  refine le_iSup₂_of_le (f := fun o2 (_ : o2 ∈ (BoundedEntriesSet₂ 2 : Set (G k m))) => ‖A o' (rat γ.out * (x * o) * o2)‖ₑ)
    o⁻¹ ((ho.mul 2 2 o hoO).1) ?_
  rw [← mul_assoc (rat γ.out) x o, mul_inv_cancel_right]

theorem lintegral_translate_le_lintegral_indicator (S : G k m → ℝ≥0∞) (x : G k m) (U : Set (G k m)) (hUm : MeasurableSet U) (hUO : U ⊆ (BoundedEntriesSet₂ 2 : Set (G k m))) :
    ∫⁻ o in U, S (x * o) ∂Measure.haar ≤
      ∫⁻ y, (BoundedEntriesSet₂ 2 : Set (G k m)).indicator (fun _ => 1) (x⁻¹ * y) * S y ∂Measure.haar := by
  rw [← lintegral_mul_left_eq_self (fun y => (BoundedEntriesSet₂ 2 : Set (G k m)).indicator (fun _ => 1) (x⁻¹ * y) * S y) x,
    ← lintegral_indicator hUm]
  refine lintegral_mono fun o => ?_
  by_cases hoU : o ∈ U
  · rw [Set.indicator_of_mem hoU]
    simp only [inv_mul_cancel_left, Set.indicator_of_mem (hUO hoU), one_mul]
    exact le_rfl
  · rw [Set.indicator_of_notMem hoU]; exact zero_le

theorem lintegral_indicator_le_lintegral_slab (hB : St_base) (S : G k m → ℝ≥0∞) (hSm : Measurable S) (hSinv : ∀ δ : GL (Fin m) k, ∀ g, S (rat δ * g) = S g)
    (x : G k m) (s : Finset (GL (Fin m) k))
    (hs : ∀ γ, x⁻¹ * rat γ * x ∈ (BoundedEntriesSet₂ 2 : Set (G k m)) * (BoundedEntriesSet₂ 2 : Set (G k m))⁻¹ → γ ∈ s) (c : ℝ) (hc : (s.card : ℝ) ≤ c)
    (R' : ℝ) (hR' : ∀ o ∈ (BoundedEntriesSet₂ 2 : Set (G k m)), |lnd o| ≤ R') :
    ∫⁻ y, (BoundedEntriesSet₂ 2 : Set (G k m)).indicator (fun _ => 1) (x⁻¹ * y) * S y ∂Measure.haar ≤
      ENNReal.ofReal c * ∫⁻ g, S g * (Set.Icc (lnd x - R') (lnd x + R')).indicator 1 (lnd g) ∂qm k m m := by
  have ho := hB.om k m
  have hom := ho.lnd
  have l1' : lnd (1 : G k m) = 0 := by have := hom.2.1 1 1; rw [mul_one] at this; linarith
  have linv : ∀ g : G k m, lnd g⁻¹ = - lnd g := fun g => by
    have := hom.2.1 g⁻¹ g; rw [inv_mul_cancel, l1'] at this; linarith
  have hlm : Measurable (lnd : G k m → ℝ) := hom.1.measurable
  have hρ : Measurable ((Set.Icc (lnd x - R') (lnd x + R')).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Icc
  have hΨm : Measurable fun y => (BoundedEntriesSet₂ 2 : Set (G k m)).indicator (fun _ => (1 : ℝ≥0∞)) (x⁻¹ * y) * S y :=
    ((measurable_const.indicator (ho.cpt 2).measurableSet).comp (measurable_const_mul x⁻¹)).mul hSm
  have hpt : ∀ g, ∑' δ : {γ // IsUnipotentFromRow m γ}, (BoundedEntriesSet₂ 2 : Set (G k m)).indicator (fun _ => (1 : ℝ≥0∞)) (x⁻¹ * (rat δ.1 * g)) *
      S (rat δ.1 * g) ≤ ENNReal.ofReal c * (S g * (Set.Icc (lnd x - R') (lnd x + R')).indicator 1 (lnd g)) := by
    intro g
    simp_rw [hSinv]
    rw [ENNReal.tsum_mul_right]
    by_cases hg : lnd g ∈ Set.Icc (lnd x - R') (lnd x + R')
    · rw [Set.indicator_of_mem hg, Pi.one_apply, mul_one]
      gcongr
      refine (GeneralLinearForms.Proofs₂.CosetCardinalityBound.count_le _ x g s hs).trans ?_
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hc
    · have : ∑' δ : {γ // IsUnipotentFromRow m γ}, (BoundedEntriesSet₂ 2 : Set (G k m)).indicator (fun _ => (1 : ℝ≥0∞)) (x⁻¹ * (rat δ.1 * g)) = 0 := by
        refine ENNReal.tsum_eq_zero.2 fun δ => Set.indicator_of_notMem (fun hm => hg ?_) _
        have hh := hR' _ hm
        rw [hom.2.1, hom.2.1, hom.2.2, linv] at hh
        obtain ⟨h1, h2⟩ := abs_le.1 hh
        exact ⟨by linarith, by linarith⟩
      rw [this, zero_mul]; exact zero_le
  rw [(hB.qm k m m).2.2.1 _ hΨm]
  exact (lintegral_mono hpt).trans_eq (lintegral_const_mul _ (hSm.mul (hρ.comp hlm)))

theorem lintegral_tsum_translateSupMajorant_unfold (hB : St_base) (hU : UnfoldingNonnegative) (A : G k (m + 1) → G k m → ℂ) (C' : ℝ)
    (hAc : ∀ o', Continuous (A o') ∧ IsUnipotentEquivariant₃ 1 (A o')) (ρ : ℝ → ℝ≥0∞) (hρ : Measurable ρ) :
    ∫⁻ g, (∑' γ : RationalUnipotentCosets k m, TranslateSupMajorant A C' (rat γ.out * g)) * ρ (lnd g) ∂qm k m m = ∫⁻ g, TranslateSupMajorant A C' g * ρ (lnd g) ∂qm k m 0 := by
  have hom := (hB.om k m).lnd
  have hFm : Measurable (TranslateSupMajorant A C') := measurable_translateSupMajorant A C' fun o' => (hAc o').1
  have hinv0 : IsInvariantRationalUnipotentFromRow 0 (fun g => TranslateSupMajorant A C' g * ρ (lnd g)) := by
    intro γ g hγ
    simp only
    rw [translateSupMajorant_rat_unipotent_mul hB A C' (fun o' => (hAc o').2) γ (((hB.mat k m).z0 γ).1.2 hγ), hom.2.1, hom.2.2, zero_add]
  rw [(hU k m).2 (fun g => TranslateSupMajorant A C' g * ρ (lnd g)) (hFm.mul (hρ.comp hom.1.measurable)) hinv0]
  refine lintegral_congr fun g => ?_
  simp only [hom.2.1, hom.2.2, zero_add, ENNReal.tsum_mul_right]

theorem lintegral_slab_le_exp_mul_lintegral (A : G k (m + 1) → G k m → ℂ) (C' σ R' a : ℝ) (hσ0 : 0 ≤ σ) :
    ∫⁻ g, TranslateSupMajorant A C' g * (Set.Icc (a - R') (a + R')).indicator 1 (lnd g) ∂qm k m 0 ≤
      ENNReal.ofReal (Real.exp (σ * (R' - a))) * ∫⁻ h, TranslateSupMajorant A C' h * ENNReal.ofReal (Real.exp (σ * lnd h)) ∂qm k m 0 := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun g => ?_
  by_cases hg : lnd g ∈ Set.Icc (a - R') (a + R')
  · rw [Set.indicator_of_mem hg, Pi.one_apply, mul_one]
    rw [mul_comm (ENNReal.ofReal _), mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have h0 : 0 ≤ σ * lnd g + σ * (R' - a) := by
      have : 0 ≤ lnd g - (a - R') := by linarith [hg.1]
      nlinarith
    calc TranslateSupMajorant A C' g = TranslateSupMajorant A C' g * 1 := (mul_one _).symm
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp h0)
  · rw [Set.indicator_of_notMem hg, mul_zero]; exact zero_le
end

end GeneralLinearForms.Proofs₂.UnfoldedMajorantBound
