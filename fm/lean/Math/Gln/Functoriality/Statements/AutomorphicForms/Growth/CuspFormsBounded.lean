import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.LatticeCuspMeans
open NumberField MeasureTheory Set Filter Topology Matrix
open scoped Pointwise Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RankinSelbergTheory.A2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG aT pF)
open LocalHarmonicAnalysis.CuspFormDecay (uX continuous_unipotentOfMatrix)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem CuspFormBoundedness.cusp {φ : Fa K m} (h : IsModerateCuspFunction φ) : RankinSelbergTheory.Cu φ where
  cont := h.cont
  inv := h.inv
  cuspidalTranslate g := GT.ArchimedeanLatticeCuspMeans.csp_of_cuspidal (h.cusp g)

theorem CuspFormBoundedness.ht_nn (x : RankinSelbergTheory.ArchimedeanGL₃ K m) : 0 ≤ ArchimedeanWhittakerTheory.ht x := by
  have : ArchimedeanWhittakerTheory.ht x = 1 + ‖RankinSelbergTheory.rI x‖ + ‖RankinSelbergTheory.rI x⁻¹‖ := rfl
  rw [this]; positivity

theorem CuspFormBoundedness.expo (Ch Cb T0 c S : ℝ) (p N : ℕ) :
    (Ch * Real.exp (T0 + p * S)) ^ N * (Cb * Real.exp (-(S - c))) ^ (p * N) =
      (Ch * Real.exp T0) ^ N * (Cb * Real.exp c) ^ (p * N) := by
  have e : Real.exp (T0 + p * S) ^ N * Real.exp (-(S - c)) ^ (p * N) = Real.exp T0 ^ N * Real.exp c ^ (p * N) := by
    simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  simp only [mul_pow]
  calc _ = Ch ^ N * Cb ^ (p * N) * (Real.exp (T0 + p * S) ^ N * Real.exp (-(S - c)) ^ (p * N)) := by ring
    _ = _ := by rw [e]; ring

theorem CuspFormBoundedness.bounded_of_cusp_of_uniformModerateGrowth {φ : Fa K m} (h : IsModerateCuspFunction φ) (hs : RankinSelbergTheory.Sm φ) (hu : HasUniformModerateGrowth φ) :
    ∃ C, ∀ g : RamanujanSelberg.GK K m, RankinSelbergTheory.ad g = 1 → ‖φ g‖ ≤ C := by
  have hφ := CuspFormBoundedness.cusp h
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin m)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin m) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  obtain ⟨Om, E, c, r, hOm, hE, hUT, hsg⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel1 P
  set S := (LocalHarmonicAnalysis.Red.dU '' E) * (P.K : Set (GL (Fin m) (AdeleRingProduct K)))
  have hS : IsCompact S := (hE.image LocalHarmonicAnalysis.Red.continuous_dU).mul P.cpt
  have hCf : IsCompact ((pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' Om) * (pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' S) : Set (RankinSelbergTheory.GF K m)) :=
    (hOm.image (SymplecticTransfer.glMap_cont continuous_snd)).mul (hS.image (SymplecticTransfer.glMap_cont continuous_snd))
  obtain ⟨U, hUo, hUf⟩ := h.lev
  choose Nb hNb0 hNb using fun b : Fin m => lev b U hUo hCf
  choose Cb hCb0 hCb using fun b : Fin m => Aop_bd (K := K) b (Nb b) hOm hUT hS
  obtain ⟨N0, hN0⟩ := hu
  set j := (m - 1) * N0 with hj
  obtain ⟨C0, hC0⟩ := hN0 j _ hCf
  obtain ⟨C1, hC1⟩ := hN0 0 _ hCf
  have hOm' : ∀ b : Fin m, IsCompact ((fun p : (Fin (rk K m) → ℝ) × GL (Fin m) (AdeleRingProduct K) =>
      uX b (inc (RankinSelbergTheory.A2.LL K m (Nb b) p.1)) * p.2) '' (Icc 0 1 ×ˢ Om)) := fun b => (isCompact_Icc.prod hOm).image
    ((continuous_unipotentOfMatrix.comp (inc_cont.comp ((RankinSelbergTheory.A2.LL K m (Nb b)).continuous.comp continuous_fst))).mul continuous_snd)
  choose Ch hCh0 hCh using fun b : Fin m => GT.ArchimedeanLatticeCuspMeans.ht_bd (hOm' b) hS
  obtain ⟨Cz, hCz0, hCz⟩ := GT.ArchimedeanLatticeCuspMeans.ht_bd hOm hS
  set T0 := r / m + |c| with hT0d
  set Kb : Fin m → ℝ := fun b =>
    (2 * rk K m) ^ j * (|C0| * ((Ch b * Real.exp T0) ^ N0 * (Cb b * Real.exp (2 * |c|)) ^ j)) with hKb
  have Kb0 : ∀ b, 0 ≤ Kb b := fun b => by
    have := hCh0 b; have := hCb0 b; simp only [hKb]; positivity
  have Kz0 : 0 ≤ |C1| * (Cz * Real.exp T0) ^ N0 := by positivity
  refine ⟨|C1| * (Cz * Real.exp T0) ^ N0 + ∑ b, Kb b, fun g hg => ?_⟩
  have hLd : (LocalHarmonicAnalysis.FlathNumberField.adK χ).LogDet₂ (jG g) = 0 := by
    rw [LocalHarmonicAnalysis.FlathNumberField.AD.LogDet₂, LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]; show LocalHarmonicAnalysis.FlathNumberField.LogIdeleNorm _ = 0
    rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI]; exact (congrArg Real.log hg).trans Real.log_one
  obtain ⟨γ, u, hu, t, d, hd, k, hk, ht, hr, e⟩ := hsg (jG g) hLd
  set g0 := rationalToAdelicGL₄ K _ γ * g
  have eg0 : jG g0 = u * aT t * (LocalHarmonicAnalysis.Red.dU d * k) := by rw [map_mul, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]; exact e
  have hy : LocalHarmonicAnalysis.Red.dU d * k ∈ S := ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
  rw [show φ g = φ g0 from (h.inv γ g).symm]
  have hf : g0.2 ∈ (pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' Om) * (pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' S) := by
    have : g0.2 = pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jG g0) := rfl
    rw [this, eg0, map_mul, map_mul, LocalHarmonicAnalysis.FlathNumberField.aT_F, mul_one]
    exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨_, hy, rfl⟩, rfl⟩
  obtain ⟨Sg, hS0, hSle, hSeq⟩ := gap t
  have tb := t_bounds t ht hr hS0 hSle
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hr
  set T := T0 + ((m - 1 : ℕ) : ℝ) * Sg with hTd
  have hT0 : 0 ≤ T := by simp only [hTd, hT0d]; positivity
  have hT : ∀ i, |t i| ≤ T := fun i => by
    have := tb i
    rw [← add_assoc] at this
    exact abs_le.2 this
  rcases hSeq with h0 | ⟨b, hb, hbS⟩
  · have h1 := hC1 g0.1 g0.2 hf
    have h2 := hCz u hu _ hy t T hT0 hT
    rw [← eg0, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self, hTd, h0, mul_zero, add_zero] at h2
    have h3 := CuspFormBoundedness.ht_nn g0.1
    rw [norm_iteratedFDeriv_zero, RankinSelbergTheory.A1.lc_one] at h1
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => Kb0 b))
    calc _ ≤ C1 * ArchimedeanWhittakerTheory.ht g0.1 ^ N0 := h1
      _ ≤ |C1| * ArchimedeanWhittakerTheory.ht g0.1 ^ N0 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ _ := by gcongr
  · set b' : Fin m := ⟨b.val + 1, hb⟩
    have hA := hCb b g0 u hu t _ hy (Sg - 2 * |c|) eg0 fun x z hx hz => by
      have a1 := ht x b hx
      have a2 := ht b' z (Fin.lt_def.1 hz)
      have := le_abs_self c
      linarith
    have hCb' := hCb0 b
    have hCh' := hCh0 b
    have hder : ∀ s0 ∈ Icc (0 : Fin (rk K m) → ℝ) 1,
        ‖iteratedFDeriv ℝ j (RankinSelbergTheory.lc φ (uB b (inc (RankinSelbergTheory.A2.LL K m (Nb b) s0)) * g0)) 1‖ ≤
          |C0| * (Ch b * Real.exp T) ^ N0 := fun s0 h0 => by
      set x := uB b (inc (RankinSelbergTheory.A2.LL K m (Nb b) s0)) * g0 with hx
      have x2 : x.2 = g0.2 := by
        show (uB b (inc (RankinSelbergTheory.A2.LL K m (Nb b) s0))).2 * g0.2 = _
        rw [uB_inc_snd_eq_one, one_mul]
      have ex : x = LocalHarmonicAnalysis.FlathNumberField.tG (uX b (inc (RankinSelbergTheory.A2.LL K m (Nb b) s0)) * u * aT t * (LocalHarmonicAnalysis.Red.dU d * k)) := by
        have e3 : uX b (inc (RankinSelbergTheory.A2.LL K m (Nb b) s0)) * u * aT t * (LocalHarmonicAnalysis.Red.dU d * k) =
            uX b (inc (RankinSelbergTheory.A2.LL K m (Nb b) s0)) * jG g0 := by rw [eg0]; simp only [mul_assoc]
        rw [e3, RankinSelbergTheory.A2.ofAdelicGL_mul, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self]; rfl
      have h1 := hC0 x.1 x.2 (x2 ▸ hf)
      have h2 := hCh b _ ⟨(s0, u), ⟨h0, hu⟩, rfl⟩ _ hy t T hT0 hT
      rw [← ex] at h2
      have h3 := CuspFormBoundedness.ht_nn x.1
      calc _ ≤ C0 * ArchimedeanWhittakerTheory.ht x.1 ^ N0 := h1
        _ ≤ |C0| * ArchimedeanWhittakerTheory.ht x.1 ^ N0 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ _ := by gcongr
    have h1 := GT.ArchimedeanLatticeCuspMeans.bd_g0' hφ hs hUf j b ⟨b', Fin.lt_def.2 (Nat.lt_succ_self _)⟩ (hNb0 b) g0
      (fun y hy' => hNb b g0.2 hf y hy') hder
    have h4 : ‖φ g0‖ ≤ Kb b := by
      refine h1.trans ?_
      simp only [hKb]
      gcongr ?_ * ?_
      calc |C0| * (Ch b * Real.exp T) ^ N0 * ‖Aop b (Nb b) g0‖ ^ j
          ≤ |C0| * (Ch b * Real.exp T) ^ N0 * (Cb b * Real.exp (-(Sg - 2 * |c|))) ^ j := by gcongr
        _ = _ := by rw [mul_assoc, hTd, hj, CuspFormBoundedness.expo]
    exact h4.trans ((Finset.single_le_sum (fun b _ => Kb0 b) (Finset.mem_univ b)).trans (le_add_of_nonneg_left Kz0))

theorem decM_holds : ModerateCuspFunctionBounded := fun K _ _ n _ φ h hs hu => by
  obtain ⟨C, hC⟩ := CuspFormBoundedness.bounded_of_cusp_of_uniformModerateGrowth h hs hu
  refine ⟨C, fun g => ?_⟩
  obtain ⟨c, hc1, hc⟩ := h.cen (aI (AutomorphicRepresentationsGL.tG g))
  have := hc (pj g).1
  rw [adelicScalar_mul_normOneProj] at this
  rw [this, norm_mul, hc1, one_mul]
  exact hC _ (RankinSelbergTheory.absDet_normOneProjection g)

end AutomorphicRepComparison
end
