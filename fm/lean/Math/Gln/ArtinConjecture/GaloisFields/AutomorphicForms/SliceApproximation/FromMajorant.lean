import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceApproximation.DominatedConvergence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceApproximation.CutoffFunctions
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardSystems
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.SlicePoincareMembership
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Sv

theorem mnorm_nonneg' {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ ArtinGalois.KA.entrywiseNorm A := by
  unfold ArtinGalois.KA.entrywiseNorm; positivity

theorem sliceArchWeight_nonneg₂ {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (K : ℝ) (a : RamanujanSelberg.G k r) : 0 ≤ SliceArchWeight K a := by
  unfold SliceArchWeight
  exact Finset.prod_nonneg fun w _ => Real.rpow_nonneg (add_nonneg (mnorm_nonneg' _) (mnorm_nonneg' _)) _

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem main : ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceInClosureOfContinuity := by
  intro hTh hCont hSup hDec hU hCj hDer hL2 hLvl k _ _ g n hk
  have hTh1 : ∀ r, 1 ≤ r → ∃ K₀ O : ℝ, ∀ K ≥ K₀, ∃ C : ℝ, ∀ R : ℕ, 0 < R →
      eLpNorm (SliceThetaMajorant (g.Z r) K R) 2 ((g.Z r).μ.restrict (g.Z r).D) ≤ ENNReal.ofReal (C * (R : ℝ) ^ O) :=
    fun r hr => hTh hU k r (g.Z r) hr
  choose! K0 O0 hK0 using hTh1
  set K : ℝ := ∑ r ∈ Finset.Icc 1 n, |K0 r| with hKdef
  have hKge : ∀ r ∈ Finset.Icc 1 n, K0 r ≤ K := fun r hr =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun r => |K0 r|) (fun _ _ => abs_nonneg _) hr)
  obtain ⟨O1, M1, hD⟩ := hDec k g n hk K
  obtain ⟨O2, M2, hS⟩ := hSup k g n hk
  obtain ⟨O3, M3, hC⟩ := hCont k g n hk
  obtain ⟨M4, hDr⟩ := hDer k g n hk
  obtain ⟨O5, M5, hL⟩ := hL2 k g n hk
  obtain ⟨O6, M6, hV⟩ := hLvl k g n hk
  refine ⟨max (max M1 M2) (max (max M3 M4) (max M5 M6)), fun M₀ hM₀ => ?_⟩
  obtain ⟨κ1, hD1⟩ := hD M₀ (le_trans (by simp) hM₀)
  obtain ⟨κ2, hS1⟩ := hS M₀ (le_trans (by simp) hM₀)
  obtain ⟨κ3, hC1⟩ := hC M₀ (le_trans (by simp) hM₀)
  obtain ⟨κ4, hDr1⟩ := hDr M₀ (le_trans (by simp) hM₀)
  obtain ⟨κ5, hL1⟩ := hL M₀ (le_trans (by simp) hM₀)
  obtain ⟨κ6, hV1⟩ := hV M₀ (le_trans (by simp) hM₀)
  refine ⟨max (max κ1 κ2) (max (max κ3 κ4) (max κ5 κ6)), fun κ hκ l Φa hA M hMa hMb j hj => ?_⟩
  obtain ⟨CD, hD2⟩ := hD1 κ (le_trans (by simp) hκ) l Φa hA M hMa hMb j hj
  obtain ⟨CS, hS2⟩ := hS1 κ (le_trans (by simp) hκ) l Φa hA M hMa hMb
  obtain ⟨CC, hC2⟩ := hC1 κ (le_trans (by simp) hκ) l Φa hA M hMa hMb
  obtain ⟨CDr, hDr2⟩ := hDr1 κ (le_trans (by simp) hκ) l Φa hA M hMa hMb j hj
  obtain ⟨CL, hL3⟩ := hL1 κ (le_trans (by simp) hκ) l Φa hA M hMa hMb j hj
  obtain ⟨CV, hV2⟩ := hV1 κ (le_trans (by simp) hκ) l Φa hA M hMa hMb j hj
  refine ⟨0, fun Φf B Lv y hB hinv hSz r hr t ht => ?_⟩
  have hcont : Continuous (slice g _ r (Φa * Φf) M t) := hC2 Φf B Lv y hB hinv hSz r hr t
  obtain ⟨R, hR0, -, hsupp⟩ := hS2 Φf B Lv y hB hinv hSz r hr t ht
  have hbd : ∀ a, ‖slice g _ r (Φa * Φf) M t a‖ ≤ CD * B * (Lv * max 1 t.Q) ^ O1 * t.Q ^ (-M) * SliceArchWeight K a :=
    fun a => hD2 Φf B Lv y hB hinv hSz r hr t ht [] (Nat.zero_le _) a
  obtain ⟨L', Sg', -, -, -, hright⟩ := hV2 Φf B Lv y hB hinv hSz r hr t ht
  obtain ⟨SE, hSE⟩ := exists_finset_boundedDenominator (k := k) r R hR0
  have hPc : Continuous ((g.Z r).P (slice g _ r (Φa * Φf) M t)) :=
    (hDr2 Φf B Lv y hB hinv hSz r hr t ht [] (Nat.zero_le _)).2.1
  have hPl := hL3 Φf B Lv y hB hinv hSz r hr t ht [] (Nat.zero_le _)
  refine ⟨Sg' ∪ SE, hPc, MeasureTheory.memLp_iff.2 (lt_of_le_of_lt hPl ENNReal.ofReal_lt_top), fun e he => ?_⟩
  have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
  obtain ⟨CT, hCT⟩ := hK0 r hr1 K (hKge r hr)
  have hTfin := hCT R hR0
  set C₂ : ℝ := max (CD * B * (Lv * max 1 t.Q) ^ O1 * t.Q ^ (-M)) 0 with hC₂
  set maj : RamanujanSelberg.G k r → ℝ≥0∞ := fun a =>
    ENNReal.ofReal C₂ * ENNReal.ofReal (SliceArchWeight K a * (if a ∈ SliceBoundedDenominatorSet (k := k) (r := r) R then 1 else 0)) with hmaj
  have hmajm : Measurable maj := by
    have h1 := (sliceBoundedDenominatorSet_closed (k := k) (r := r) R).measurableSet
    have h2 := sliceArchWeight_meas (k := k) (r := r) K
    exact measurable_const.mul (ENNReal.measurable_ofReal.comp (h2.mul (Measurable.ite h1 measurable_const measurable_const)))
  have hle : ∀ a, ‖slice g _ r (Φa * Φf) M t a‖ₑ ≤ maj a := by
    intro a
    by_cases ha : a ∈ SliceBoundedDenominatorSet (k := k) (r := r) R
    · simp only [hmaj, ha, if_true, mul_one]
      rw [← ENNReal.ofReal_mul (le_max_right _ _), ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hbd a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sliceArchWeight_nonneg₂ K a)))
    · have h0 : slice g _ r (Φa * Φf) M t a = 0 := by
        by_contra hne; exact ha (hsupp a hne)
      simp [h0]
  have hTm : ∀ x, Tm (g.Z r) maj x = ENNReal.ofReal C₂ * SliceThetaMajorant (g.Z r) K R x := by
    intro x
    simp only [Tm, hmaj, ENNReal.tsum_mul_left]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  have hTh2 : ∫⁻ x in (g.Z r).D, SliceThetaMajorant (g.Z r) K R x ^ 2 ∂(g.Z r).μ ≠ ⊤ := by
    have h1 := lt_of_le_of_lt hTfin ENNReal.ofReal_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (MeasureTheory.aestronglyMeasurable_of_eLpNorm_ne_top h1.ne)] at h1
    simp only [ENNReal.toReal_ofNat, enorm_eq_self, ENNReal.rpow_two] at h1
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h1 |>.ne
  have hL : ∫⁻ x in (g.Z r).D, Tm (g.Z r) maj x ^ 2 ∂(g.Z r).μ ≠ ⊤ := by
    simp_rw [hTm, mul_pow]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hTh2
  obtain ⟨ψ, hψc, hψ01, hψlim, hψinv, hψK⟩ := cut (k := k) r
  set hn : ℕ → RamanujanSelberg.G k r → ℂ := fun m x => slice g _ r (Φa * Φf) M t x * (ψ m x : ℂ) with hhn
  have hnc : ∀ m, Continuous (hn m) := fun m => hcont.mul (Complex.continuous_ofReal.comp (hψc m))
  have hnle : ∀ m x, ‖hn m x‖ₑ ≤ ‖slice g _ r (Φa * Φf) M t x‖ₑ := by
    intro m x
    simp only [hhn, enorm_mul]
    refine le_trans (mul_le_mul_right ?_ _) (le_of_eq (mul_one _))
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ01 m x).1]
    exact ENNReal.ofReal_le_one.2 (hψ01 m x).2
  have hlim : ∀ x, Tendsto (fun m => hn m x) atTop (𝓝 (slice g _ r (Φa * Φf) M t x)) := by
    intro x
    have := (tendsto_const_nhds (x := slice g _ r (Φa * Φf) M t x)).mul
      ((Complex.continuous_ofReal.tendsto 1).comp (hψlim x))
    simpa [Function.comp_def] using this
  obtain ⟨m, hm⟩ := dct (g.Z r) _ hcont maj hmajm hle hL hn hnc hnle hlim e he
  refine ⟨hn m, hnc m, ?_, ?_, hm⟩
  · obtain ⟨Kc, hKc, hKcm⟩ := hψK m R hR0
    refine HasCompactSupport.intro hKc fun x hx => ?_
    by_contra hne
    rcases mul_ne_zero_iff.1 hne with ⟨h1, h2⟩
    exact hx (hKcm x (hsupp x h1) (Complex.ofReal_ne_zero.1 h2))
  · intro v hv x hx a
    have hv' : v ∉ Sg' := fun h => hv (Finset.mem_union_left _ h)
    have hvE : v ∉ SE := fun h => hv (Finset.mem_union_right _ h)
    have hL' := left_inv r (slice g _ r (Φa * Φf) M t) v (fun x hx a => hright v hv' x hx a)
      (fun a ha => by by_contra hne; exact ha (hSE v hvE a (hsupp a hne))) x hx
    constructor
    · simp only [hhn]; rw [hright v hv' x hx a, (hψinv m v x hx a).1]
    · simp only [hhn]; rw [hL' a, (hψinv m v x hx a).2]


end ArtinGaloisProofs.SlicePoincareMembership
