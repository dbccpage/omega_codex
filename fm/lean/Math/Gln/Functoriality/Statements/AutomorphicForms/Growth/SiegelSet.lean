import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.LatticeCuspMeans
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.WeightedSeminorms
open NumberField MeasureTheory Set Filter Topology Matrix
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.SiegelSetGrowth
open AutomorphicRepresentationsGL RankinSelbergTheory RankinSelbergTheory.A2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG aT pF)
open ArchimedeanWhittakerTheory.Ker (ht_one ht_pos)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem fin_mem {Om S : Set (GL (Fin m) (AdeleRingProduct K))} {g0 : G K m} {u y : GL (Fin m) (AdeleRingProduct K)} {t : Fin m → ℝ}
    (hu : u ∈ Om) (hy : y ∈ S) (eg0 : jG g0 = u * aT t * y) :
    g0.2 ∈ (pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' Om) * (pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' S) := by
  have : g0.2 = pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) (jG g0) := rfl
  rw [this, eg0, map_mul, map_mul, LocalHarmonicAnalysis.FlathNumberField.aT_F, mul_one]
  exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨_, hy, rfl⟩, rfl⟩

theorem fin_cpt {Om S : Set (GL (Fin m) (AdeleRingProduct K))} (hOm : IsCompact Om) (hS : IsCompact S) :
    IsCompact ((pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' Om) * (pF (R := ArchimedeanCompletionProduct K) (B := FiniteAdeles₄ K) '' S) : Set (GF K m)) :=
  (hOm.image (SymplecticTransfer.glMap_cont continuous_snd)).mul (hS.image (SymplecticTransfer.glMap_cont continuous_snd))

theorem cuspForm_decay_on_siegelSet {Om S : Set (GL (Fin m) (AdeleRingProduct K))} (hOm : IsCompact Om) (hUT : ∀ u ∈ Om, LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) (hS : IsCompact S)
    (c : ℝ) (U : Subgroup (GF K m)) (hU : IsOpen (U : Set (GF K m))) (j : ℕ) :
    ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ (φ : G K m → ℂ) (B : ℝ), Cu φ → Sm φ → Fix U φ → RightDerivativesBounded₂ j B φ → ∀ g0 : G K m, ∀ u ∈ Om,
      ∀ t : Fin m → ℝ, ∀ y ∈ S, jG g0 = u * aT t * y → (∀ i j, i ≤ j → -c ≤ t i - t j) → ∀ Sg : ℝ,
      (Sg = 0 ∨ ∃ (b : Fin m) (h : b.val + 1 < m), t b - t ⟨b.val + 1, h⟩ = Sg) →
      ‖φ g0‖ ≤ K0 * B * Real.exp (-Sg) ^ j := by
  have hCf := fin_cpt hOm hS
  choose Nb hNb0 hNb using fun b : Fin m => lev b U hU hCf
  choose Cb hCb0 hCb using fun b : Fin m => Aop_bd (K := K) b (Nb b) hOm hUT hS
  set K0 := 1 + ∑ b : Fin m, (2 * rk K m * Cb b * Real.exp (2 * |c|)) ^ j
  have K01 : 1 ≤ K0 := le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => by
    have := hCb0 b; positivity)
  refine ⟨K0, by linarith, fun φ B hφ hs hU' hB g0 u hu t y hy eg0 ht Sg hSeq => ?_⟩
  have hf := fin_mem hu hy eg0
  have hB0 : 0 ≤ B := RankinSelbergTheory.A1.RightDerivativesBounded.nn hB
  rcases hSeq with h0 | ⟨b, hb, hbS⟩
  · rw [h0, neg_zero, Real.exp_zero, one_pow, mul_one]
    exact (RankinSelbergTheory.A1.RightDerivativesBounded.norm hB g0).trans (le_mul_of_one_le_left hB0 K01)
  · set b' : Fin m := ⟨b.val + 1, hb⟩
    set X := Real.exp (-Sg)
    have X0 : 0 ≤ X := (Real.exp_pos _).le
    have h1 := bd_g0 hφ hs hU' le_rfl hB b ⟨b', Fin.lt_def.2 (Nat.lt_succ_self _)⟩ (hNb0 b) g0
      (fun y hy' => hNb b g0.2 hf y hy')
    have h2 := hCb b g0 u hu t _ hy (Sg - 2 * |c|) eg0 fun x z hx hz => by
      have a1 := ht x b hx
      have a2 := ht b' z (Fin.lt_def.1 hz)
      have := le_abs_self c
      linarith
    have hC := hCb0 b
    have h3 : ‖Aop b (Nb b) g0‖ ^ j ≤ (Cb b * Real.exp (2 * |c|)) ^ j * X ^ j := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) (h2.trans (le_of_eq ?_)) j
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h4 : (2 * rk K m * Cb b * Real.exp (2 * |c|)) ^ j ≤ K0 :=
      (Finset.single_le_sum (f := fun b : Fin m => (2 * rk K m * Cb b * Real.exp (2 * |c|)) ^ j)
        (fun b _ => by have := hCb0 b; positivity) (Finset.mem_univ b)).trans (le_add_of_nonneg_left zero_le_one)
    calc ‖φ g0‖ ≤ (2 * rk K m) ^ j * (B * ‖Aop b (Nb b) g0‖ ^ j) := h1
      _ ≤ (2 * rk K m) ^ j * (B * ((Cb b * Real.exp (2 * |c|)) ^ j * X ^ j)) := by gcongr
      _ = (2 * rk K m * Cb b * Real.exp (2 * |c|)) ^ j * B * X ^ j := by rw [mul_pow, mul_pow, mul_pow]; ring
      _ ≤ K0 * B * X ^ j := by gcongr

theorem cover {U : Subgroup (GF K m)} (hU : IsOpen (U : Set (GF K m))) {Ω : Set (GF K m)} (hΩ : IsCompact Ω) :
    ∃ t : Finset (GF K m), ∀ k ∈ Ω, ∃ c ∈ t, ∃ u ∈ U, k = c * u := by
  obtain ⟨t, -, ht⟩ := hΩ.elim_nhds_subcover (fun c => (fun u => c * u) '' (U : Set (GF K m))) fun c _ =>
    ((isOpenMap_mul_left c) _ hU).mem_nhds ⟨1, U.one_mem, mul_one c⟩
  refine ⟨t, fun k hk => ?_⟩
  obtain ⟨c, hc, u, hu, e⟩ := mem_iUnion₂.1 (ht hk)
  exact ⟨c, hc, u, hu, e.symm⟩

theorem moderateCusp_growth_on_compact {φ : Fa K m} (hφ : IsModerateCuspFunction φ) {Ω : Set (GF K m)} (hΩ : IsCompact Ω) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g : G K m, g.2 ∈ Ω → ‖φ g‖ ≤ C * ArchimedeanWhittakerTheory.ht g.1 ^ N := by
  obtain ⟨U, hU, hF⟩ := hφ.lev
  obtain ⟨t, ht⟩ := cover hU hΩ
  choose Cc Nc hc using fun c : GF K m => hφ.mod ((1, c) : G K m)
  refine ⟨t.sup Nc, ∑ c ∈ t, |Cc c|, Finset.sum_nonneg fun c _ => abs_nonneg _, fun g hg => ?_⟩
  obtain ⟨h, k⟩ := g
  obtain ⟨c, ct, u, hu, e⟩ := ht k hg
  have e1 : φ (h, k) = φ (((1, c) : G K m) * (h, 1)) := by
    rw [← hF u hu (((1, c) : G K m) * (h, 1)), e]; congr 1; ext <;> simp
  rw [e1]
  refine (hc c h).trans (mul_le_mul ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun c => |Cc c|) (fun c _ => abs_nonneg _) ct))
    (pow_le_pow_right₀ (ht_one _) (Finset.le_sup ct)) (pow_nonneg (ht_pos _).le _)
    (Finset.sum_nonneg fun c _ => abs_nonneg _))

theorem growth_on_siegelSet {φ : Fa K m} (hφ : IsModerateCuspFunction φ) {Om S : Set (GL (Fin m) (AdeleRingProduct K))} (hOm : IsCompact Om) (hS : IsCompact S) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g0 : G K m, ∀ u ∈ Om, ∀ t : Fin m → ℝ, ∀ y ∈ S, jG g0 = u * aT t * y →
      ∀ T : ℝ, 0 ≤ T → (∀ i, |t i| ≤ T) → ‖φ g0‖ ≤ C * Real.exp T ^ N := by
  obtain ⟨N, C, C0, hC⟩ := moderateCusp_growth_on_compact hφ (fin_cpt hOm hS)
  obtain ⟨D, D0, hD⟩ := GT.ArchimedeanLatticeCuspMeans.ht_bd hOm hS
  refine ⟨N, C * D ^ N, by positivity, fun g0 u hu t y hy e T T0 hT => ?_⟩
  have h := hD u hu y hy t T T0 hT
  rw [← e, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self] at h
  refine (hC g0 (fin_mem hu hy e)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht_pos _).le h _) C0

theorem exists_bound_moderate_mul_smoothCusp (hm : 0 < m) {φ ψ : Fa K m} (hφ : IsModerateCuspFunction φ) (hψ : IsSmoothBoundedCuspidal ψ) {Ω : Set (G K m)} (hΩ : IsCompact Ω) :
    ∃ C : ℝ, ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ g, ‖φ (g * x) * ψ (g * y)‖ ≤ C := by
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin m)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin m) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  obtain ⟨Om, E, c, r, hOm, hE, hUT, hsg⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel1 P
  set S := (LocalHarmonicAnalysis.Red.dU '' E) * (P.K : Set (GL (Fin m) (AdeleRingProduct K))) * (jG '' Ω)
  have hS : IsCompact S := ((hE.image LocalHarmonicAnalysis.Red.continuous_dU).mul P.cpt).mul (hΩ.image LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous)
  obtain ⟨N, C, C0, hC⟩ := growth_on_siegelSet hφ hOm hS
  obtain ⟨U, hU, hF⟩ := hψ.lev
  obtain ⟨K0, K00, hK⟩ := cuspForm_decay_on_siegelSet hOm hUT hS c U hU ((m - 1) * N)
  obtain ⟨B, hB⟩ := hψ.bd ((m - 1) * N)
  have hB0 : 0 ≤ B := RankinSelbergTheory.A1.RightDerivativesBounded.nn hB
  refine ⟨C * Real.exp (r / m + |c|) ^ N * (K0 * B), fun x hx y hy g => ?_⟩
  set a : G K m := scA (aI (tG g))
  have ha : ∀ x, a * x = x * a := fun x => adelicScalar_comm _ x
  set g1 : G K m := (pj g).1
  have eg : a * g1 = g := adelicScalar_mul_normOneProj g
  have hg : ad g1 = 1 := absDet_normOneProjection g
  have hLd : (LocalHarmonicAnalysis.FlathNumberField.adK χ).LogDet₂ (jG g1) = 0 := by
    rw [LocalHarmonicAnalysis.FlathNumberField.AD.LogDet₂, LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]; show LocalHarmonicAnalysis.FlathNumberField.LogIdeleNorm _ = 0
    rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI]; exact (congrArg Real.log hg).trans Real.log_one
  obtain ⟨γ, u, hu, t, d, hd, k, hk, ht, hr, e⟩ := hsg (jG g1) hLd
  set g0 := rationalToAdelicGL₄ K _ γ * g1
  have eg0 : jG g0 = u * aT t * (LocalHarmonicAnalysis.Red.dU d * k) := by rw [map_mul, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]; exact e
  have ez : ∀ z, jG (g0 * z) = u * aT t * (LocalHarmonicAnalysis.Red.dU d * k * jG z) := fun z => by
    rw [map_mul, eg0, mul_assoc]
  have hz : ∀ z ∈ Ω, LocalHarmonicAnalysis.Red.dU d * k * jG z ∈ S := fun z hz =>
    ⟨_, ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨Sg, hS0, hSle, hSeq⟩ := gap t
  have tb := t_bounds t ht hr hS0 hSle
  have r0 : 0 ≤ r := (abs_nonneg _).trans hr
  have b1 := hC (g0 * x) u hu t _ (hz x hx) (ez x) (r / m + (|c| + ((m - 1 : ℕ) : ℝ) * Sg)) (by positivity)
    fun i => abs_le.2 (tb i)
  have b2 := hK (SymplecticTransfer.rt a ψ) B (cu_rt_of_central hψ.toCu ha) (RankinSelbergTheory.A1.smoothFunction_rightTranslate hψ.sm a) (fix_rightTranslate_of_central hF ha) (sem_rt_of_central hB ha) (g0 * y) u hu t _
    (hz y hy) (ez y) ht Sg hSeq
  have e1 : ‖φ (g * x)‖ = ‖φ (g0 * x)‖ := by
    obtain ⟨w, w1, hw⟩ := hφ.cen (aI (tG g))
    rw [mul_assoc, hφ.inv, ← eg, mul_assoc, hw, norm_mul, w1, one_mul]
  have e2 : ψ (g * y) = SymplecticTransfer.rt a ψ (g0 * y) := by
    show _ = ψ (g0 * y * a)
    rw [mul_assoc, mul_assoc, hψ.inv, ← mul_assoc, ← ha, ← mul_assoc, eg]
  rw [norm_mul, e1, e2]
  refine (mul_le_mul b1 b2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have : Real.exp (r / m + (|c| + ((m - 1 : ℕ) : ℝ) * Sg)) ^ N * Real.exp (-Sg) ^ ((m - 1) * N) =
      Real.exp (r / m + |c|) ^ N := by
    simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [← this]; ring

end AutomorphicRepComparison.SiegelSetGrowth
namespace AutomorphicRepComparison
theorem mgB : MgB := fun K _ _ n hn φ ψ hφ hψ Ω hΩ => SiegelSetGrowth.exists_bound_moderate_mul_smoothCusp hn hφ hψ hΩ
end AutomorphicRepComparison
