import Gln.Functoriality.SmallRank.HarmonicAnalysis.FiniteOrderFactorisation.KernelDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.TestFunctions
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.CuspidalDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
import Gln.Functoriality.SmallRank.HarmonicAnalysis.FiniteOrderFactorisation.Smoothing
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.NormalisedPolygon
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.DegreeFunction
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.HilbertSpace
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.CuspFormRapidDecay
open SimpleTraceFormula.CuspFormSmoothing LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField SymplecticTransfer WhittakerFunctionals EisensteinContinuation.K UnitaryWhittaker.R.FiniteOrderFactorisation
open LocalHarmonicAnalysis.Red hiding aT
open LocalHarmonicAnalysis.CuspFormDecay hiding pI continuous_archimedeanEntries matL dL
section l2
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [μ.IsHaarMeasure]
theorem l2q {Γ : Subgroup H} [Countable Γ] {D : Set H} (hD : IsFundamentalDomain Γ D μ) {φ : H → ℂ}
    (hc : Continuous φ) (hf : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) (h2 : MemLp φ 2 (μ.restrict D)) {Ω : Set H}
    (hΩ : IsCompact Ω) {Ng : ℝ} (h0 : 0 ≤ Ng) {g : H}
    (h : ∀ x, {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.Finite ∧ ({γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.ncard : ℝ) ≤ Ng) :
    ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ∂μ ≤
      ENNReal.ofReal (Real.sqrt (μ Ω).toReal * Real.sqrt Ng * (eLpNorm φ 2 (μ.restrict D)).toReal) := by
  have hm : Measurable fun x => ‖φ x‖ₑ ^ 2 := hc.measurable.enorm.pow_const 2
  have fin : ∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ ≠ ⊤ := by
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by simp) (by simp) h2.eLpNorm_lt_top
    simpa using this.ne
  have hS : MeasurableSet ((g⁻¹ * ·) ⁻¹' Ω) := hΩ.measurableSet.preimage (measurable_const_mul _)
  have k : ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal Ng * ∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ := by
    have e0 : ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ^ 2 ∂μ = ∫⁻ x, ((g⁻¹ * ·) ⁻¹' Ω).indicator (fun x => ‖φ x‖ₑ ^ 2) x ∂μ := by
      rw [← lintegral_indicator hΩ.measurableSet, ← lintegral_mul_left_eq_self (((g⁻¹ * ·) ⁻¹' Ω).indicator _) g]
      exact lintegral_congr fun x => by by_cases hx : x ∈ Ω <;> simp [hx]
    rw [e0, hD.lintegral_eq_tsum'', ← lintegral_tsum, ← lintegral_const_mul' _ _ (by simp)]
    · refine lintegral_mono fun x => ?_
      have e : ∀ γ : Γ, ((g⁻¹ * ·) ⁻¹' Ω).indicator (fun x => ‖φ x‖ₑ ^ 2) (γ • x) =
          {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.indicator (fun _ => ‖φ x‖ₑ ^ 2) γ := fun γ => by
        show ((g⁻¹ * ·) ⁻¹' Ω).indicator (fun x => ‖φ x‖ₑ ^ 2) (γ.1 * x) = _
        by_cases hx : g⁻¹ * (γ.1 * x) ∈ Ω <;> simp [hx, mul_assoc, hf _ γ.2]
      simp only [e]
      rw [← tsum_subtype, ENNReal.tsum_set_const]
      refine mul_le_mul_left ?_ _
      rw [← (h x).1.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (h x).2
    · exact fun γ => ((hm.indicator hS).comp (measurable_const_mul γ.1)).aemeasurable
  have hΩf : μ Ω ≠ ⊤ := hΩ.measure_lt_top.ne
  have c1 : eLpNorm (fun x => φ (g * x)) 1 (μ.restrict Ω) ≤ eLpNorm (fun x => φ (g * x)) 2 (μ.restrict Ω) *
      (μ.restrict Ω) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
      (hc.comp (continuous_const_mul g)).aestronglyMeasurable
  have e1 : eLpNorm (fun x => φ (g * x)) 1 (μ.restrict Ω) = ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ∂μ :=
    eLpNorm_one_eq_lintegral_enorm (hc.comp (continuous_const_mul g)).aestronglyMeasurable
  have e2 : ∀ (ν : Measure H) (f : H → ℂ), AEStronglyMeasurable f ν →
      eLpNorm f 2 ν = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) := fun ν f hfm => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hfm]
    simp
  rw [e1, e2 _ (fun x => φ (g * x)) (hc.comp (continuous_const_mul g)).aestronglyMeasurable,
    Measure.restrict_apply_univ] at c1
  have e3 : eLpNorm φ 2 (μ.restrict D) = (∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := e2 _ _ hc.aestronglyMeasurable
  have e4 : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [e4] at c1
  refine c1.trans ?_
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.sqrt (μ Ω).toReal * Real.sqrt Ng), ENNReal.ofReal_mul (Real.sqrt_nonneg _), e3,
    ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) fin),
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.ofReal_toReal hΩf]
  calc _ ≤ (ENNReal.ofReal Ng * ∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * μ Ω ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
end l2
section gen
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL ι (R × B)} {Γ : Subgroup H}
theorem tail {b cq B1 Ng c3 Cm s t D' nr : ℝ} {J p M n : ℕ} (b0 : 0 ≤ b) (cq0 : 0 ≤ cq) (nr0 : 0 ≤ nr)
    (hN : Ng ≤ B1 * Real.exp t ^ p) (N1 : 1 ≤ Ng) (c30 : 0 ≤ c3) (hc : c3 ^ (J + 1) ≤ Cm) (s0 : 0 ≤ s)
    (ht : t = D' + n * s) (D0 : 0 ≤ D') (hJ : J = n * (M + p)) :
    b * (c3 / Real.exp s) ^ (J + 1) * (cq * Real.sqrt Ng * nr) ≤
      b * cq * Real.sqrt B1 * Real.exp ((p + M) * D') * (1 + Cm) * nr * Real.exp (-(M * t)) := by
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have Cm0 : 0 ≤ Cm := (pow_nonneg c30 _).trans hc
  have e0 : 1 ≤ Real.exp t ^ p := one_le_pow₀ (Real.one_le_exp t0)
  have s1 : Real.sqrt Ng ≤ Real.sqrt B1 * Real.exp t ^ p := by
    refine (Real.sqrt_le_sqrt hN).trans ?_
    rw [Real.sqrt_mul' _ (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith [e0])
  have s2 : (c3 / Real.exp s) ^ (J + 1) ≤ (1 + Cm) * Real.exp (-(((J : ℝ) + 1) * s)) := by
    rw [div_pow, div_eq_mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg]
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have s3 : Real.exp (-(((J : ℝ) + 1) * s)) * Real.exp t ^ p ≤ Real.exp ((p + M) * D') * Real.exp (-(M * t)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (J : ℝ) = n * (M + p) := by rw [hJ]; push_cast; ring
    rw [this, ht]
    nlinarith [s0]
  have B0 : 0 ≤ Real.sqrt B1 := Real.sqrt_nonneg _
  calc _ ≤ b * ((1 + Cm) * Real.exp (-(((J : ℝ) + 1) * s))) * (cq * (Real.sqrt B1 * Real.exp t ^ p) * nr) := by gcongr
    _ = b * cq * Real.sqrt B1 * (1 + Cm) * nr * (Real.exp (-(((J : ℝ) + 1) * s)) * Real.exp t ^ p) := by ring
    _ ≤ b * cq * Real.sqrt B1 * (1 + Cm) * nr * (Real.exp ((p + M) * D') * Real.exp (-(M * t))) := by gcongr
    _ = _ := by ring
theorem rapid_decay_siegel_linear_L2 [Nonempty ι] (P : KD D ι) [Countable Γ] (μ : Measure H) [μ.IsHaarMeasure] {S : Set H}
    (hS : IsFundamentalDomain Γ S μ) {𝒩 : Set (Subgroup H)} (h𝒩 : ∀ c, (∃ b, c < b) → ComapUnipotentRadical j c ∈ 𝒩)
    (emb : IsClosedEmbedding j)
    (sieg : ∃ (ω : Set (GL ι (R × B))) (E : Set (ι → (R × B)ˣ)) (c r : ℝ),
      IsCompact ω ∧ IsCompact E ∧ (∀ u ∈ ω, IsUpperUnitriangularGL u) ∧ ∀ g : H, ∃ γ ∈ Γ, ∃ u ∈ ω, ∃ t, ∃ d ∈ E,
      ∃ k ∈ P.K, (∀ i j, i ≤ j → -c ≤ t i - t j) ∧ |∑ i, t i| ≤ r ∧ j (γ * g) = u * aT t * (dU d * k))
    (count : ∀ {Ω : Set H}, IsCompact Ω → ∀ {ω Y : Set (GL ι (R × B))}, IsCompact ω → IsCompact Y →
      ∃ (N : H → ℝ) (b : ℝ) (p : ℕ), 0 ≤ b ∧ (∀ g, 1 ≤ N g) ∧
      (∀ g x, {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.Finite ∧ ({γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.ncard : ℝ) ≤ 1 * N g ^ (1 : ℝ)) ∧
      ∀ g, ∀ υ ∈ ω, ∀ k ∈ Y, ∀ τ h, 0 ≤ h → (∀ i, |τ i| ≤ h) → j g = υ * aT τ * k → N g ≤ b * Real.exp h ^ p)
    (isQ : ∀ (c : ι) [LocallyCompactSpace (ComapUnipotentRadical j c)], ∃ ν E, IsQ Γ (ComapUnipotentRadical j c) ν E)
    (mk : ∀ (c : ι) (u : GL ι (R × B)), Rad (wc c) u.val → ∃ h, j h = u)
    (rat : ∀ η, ∃ h ∈ Γ, j h = D.rat η)
    {Ω₀ : Set H} (hΩ₀ : IsCompact Ω₀) : ∃ ω Ω₁ : Set (GL ι (R × B)), IsCompact ω ∧ IsCompact Ω₁ ∧ ∀ M : ℕ, ∃ k : ℕ,
      ∀ a : H → ℂ, IsContDiffKernel k (ι → ι → R) (pF.comp j).ker (fun g => dL (j g)) a →
      tsupport a ⊆ Ω₀ → (∀ᶠ w in 𝓝 (1 : GL ι (R × B)), pI w = 1 → ∀ y z, j y = w → a (y⁻¹ * z) = a z) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ φ ∈ C2 Γ 𝒩 μ S, ∀ g, ∃ γ ∈ Γ, ∃ υ ∈ ω, ∃ κ ∈ Ω₁, ∃ (τ : ι → ℝ) (t : ℝ), 0 ≤ t ∧
        j (γ * g) = υ * aT τ * κ ∧ (∀ i, |τ i| ≤ t) ∧
        ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g‖ ≤ C * (eLpNorm φ 2 (μ.restrict S)).toReal * Real.exp (-(M * t)) := by
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨ω, E, c, r, hω, hE, hU, h4⟩ := sieg
  have hΩ := (hE.image continuous_dU).mul P.cpt
  set Ω := dU '' E * (P.K : Set (GL ι (R × B)))
  obtain ⟨K2, hK2, Hc⟩ := norm_conv_le_of_contDiffKernel (μ := μ) (M := ι → ι → R) (R := (pF.comp j).ker) (d := fun g => dL (j g)) hΩ₀ (MonoidHom.id H) continuous_id
  obtain ⟨N, B1, p, B10, N1, Nc, hB1⟩ := count hK2 hω hΩ
  set n := Fintype.card ι
  set D' := |r| + n * (2 * n * |c|)
  have D0 : 0 ≤ D' := by positivity
  refine ⟨ω, Ω, hω, hΩ, fun M => ⟨n * (M + p) + 1, fun a ka ts aw => ?_⟩⟩
  set J := n * (M + p)
  obtain ⟨b, b0, Hc⟩ := Hc J (J + 1) a le_rfl ka ts
  set cq := Real.sqrt (μ K2).toReal
  set nr : (H → ℂ) → ℝ := fun φ => (eLpNorm φ 2 (μ.restrict S)).toReal
  have lq : ∀ φ ∈ C2 Γ 𝒩 μ S, ∀ g, ∫⁻ x in K2, ‖φ (g * x)‖ₑ ∂μ ≤ ENNReal.ofReal (cq * Real.sqrt (N g) * nr φ) := fun φ hφ g =>
    l2q hS hφ.1 hφ.2.1 hφ.2.2.1 hK2 (zero_le_one.trans (N1 g)) fun x =>
      ⟨(Nc g x).1, by simpa using (Nc g x).2⟩
  have Hg := fun φ (hφ : φ ∈ C2 Γ 𝒩 μ S) g => Hc φ hφ.1 g _ (by positivity) (lq φ hφ g)
  have key : ∀ c0 : ι, (∃ b, c0 < b) → ∃ c3 : ℝ, 0 ≤ c3 ∧ ∀ φ ∈ C2 Γ 𝒩 μ S, ∀ g : H, ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ τ s, j g = υ * aT τ * k →
      0 ≤ s → (∀ a b, a ≤ c0 → c0 < b → s ≤ τ a - τ b) →
      ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g‖ ≤ b * (c3 / Real.exp s) ^ (J + 1) * (cq * Real.sqrt (N g) * nr φ) := fun c0 hc0 => by
    have : LocallyCompactSpace (ComapUnipotentRadical j c0) := locallyCompactSpace_closed_subgroup ((isClosed_unipotentRadicalGL _).preimage emb.continuous)
    obtain ⟨ν, E', q⟩ := isQ c0
    obtain ⟨K, hK, hEK⟩ := q.2.2.2
    obtain ⟨T, hT, hTN, hred⟩ := reduce D c0 (hK.image (emb.continuous.comp continuous_subtype_val))
      (by rintro _ ⟨u, -, rfl⟩; exact mem_unipotentRadicalGL.1 u.2) (conj_unif' hω (conj_unif' hΩ aw))
    obtain ⟨R0, hR0⟩ := (hω.prod (hT.union hT.inv)).exists_bound_of_continuousOn
      (f := fun p => matL (p.1⁻¹ * p.2 * p.1)) (continuous_archimedeanMatrix₂.comp (by fun_prop)).continuousOn
    obtain ⟨R1, hR1⟩ := (hΩ.union hΩ.inv).exists_bound_of_continuousOn continuous_archimedeanMatrix₂.continuousOn
    set c3 : ℝ := n * (n * (|R1| * |R0|) * |R1|) with hc3
    refine ⟨c3, by positivity, fun φ hφ g υ hυ k hk τ s eg s0 hs => ((Hg φ hφ g).2 Γ (ComapUnipotentRadical j c0) ν E' {Y | j Y.1 ∈ T} (c3 / Real.exp s) q
        (by positivity) hφ.2.1 (hφ.2.2.2 _ (h𝒩 c0 hc0) ν E' q) (fun Y hY => ⟨?_, ?_⟩) fun u hu => ?_)⟩
    · show pF (j (g⁻¹ * Y.1 * g)) = 1
      simp [(hTN _ hY).2]
    · have k1 : ∀ Z ∈ T ∪ T⁻¹, Rad (wc c0) Z.val → d1 ((j g)⁻¹ * Z * j g) ≤ c3 / Real.exp s := fun Z h1 h2 => by
        have b0 := (contract (conj_U (hU υ hυ) h2) fun x y h => hs x y (wc_lt_wc_iff.1 h).1 (wc_lt_wc_iff.1 h).2).trans
          (mul_le_mul_of_nonneg_left ((hR0 (υ, Z) ⟨hυ, h1⟩).trans (le_abs_self _)) (Real.exp_pos _).le)
        have b1 := (hR1 k (.inl hk)).trans (le_abs_self _)
        have b2 := (hR1 k⁻¹ (.inr (by simpa using hk))).trans (le_abs_self _)
        have : 0 ≤ d1 ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) := norm_nonneg _
        rw [show (j g)⁻¹ * Z * j g = k⁻¹ * ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) * k by rw [eg]; group]
        calc _ ≤ _ := d1_conj k _
          _ ≤ n * (n * (|R1| * (Real.exp (-s) * |R0|)) * |R1|) := by gcongr
          _ = _ := by rw [hc3, Real.exp_neg]; ring
      simp only [MonoidHom.id_apply, map_inv, map_mul, dL, inv_inv]
      refine max_le ?_ (k1 _ (.inl hY) (mem_unipotentRadicalGL.1 Y.2))
      simpa [mul_assoc] using k1 (j Y.1)⁻¹ (.inr (by simpa using hY)) (mem_unipotentRadicalGL.1 (inv_mem Y.2))
    · obtain ⟨η, h1, Y, h2, w, h3, h4, h5, h6⟩ := hred _ ⟨u, hEK hu, rfl⟩
      have mkN : ∀ u, Rad (wc c0) u.val → ∃ y : ComapUnipotentRadical j c0, j y.1 = u := fun u hu =>
        let ⟨h, e⟩ := mk c0 u hu; ⟨⟨h, by rw [Subgroup.mem_comap, e]; exact mem_unipotentRadicalGL.2 hu⟩, e⟩
      obtain ⟨y1, y1Γ, e1⟩ := rat η
      obtain ⟨yY, eY⟩ := mkN Y (hTN Y h2).1
      obtain ⟨yw, ew⟩ := mkN w h4
      refine ⟨⟨y1, by rw [Subgroup.mem_comap, e1]; exact mem_unipotentRadicalGL.2 h1⟩, y1Γ, yY, by rwa [Set.mem_ofPred_eq, eY], yw,
        fun Y' hY' => Subtype.ext (emb.injective ?_), fun z => ?_, Subtype.ext (emb.injective ?_)⟩
      · simp only [Subgroup.coe_mul, map_mul, ew]; exact fin_comm (hTN _ hY').2 h5
      · have h7 : pI (υ⁻¹ * w * υ) = 1 := by simp [h5]
        refine h3 υ hυ k hk (by simp [h5]) _ z ?_
        simp only [MonoidHom.id_apply, map_inv, map_mul, ew]
        rw [show (j g)⁻¹ * w * j g = k⁻¹ * ((aT τ)⁻¹ * ((υ⁻¹ * w * υ) * aT τ)) * k by rw [eg]; group,
          fin_comm (aT_F τ) h7, inv_mul_cancel_left]
      · simp only [Subgroup.coe_mul, map_mul, e1, eY, ew]; exact h6
  choose! c3 c30 hk3 using key
  set Cm : ℝ := 1 + ∑ c0, |c3 c0| ^ (J + 1) with hCm
  have Cs : 0 ≤ ∑ c0, |c3 c0| ^ (J + 1) := Finset.sum_nonneg fun _ _ => by positivity
  have hC : ∀ c0, c3 c0 ^ (J + 1) ≤ Cm := fun c0 => by
    have : |c3 c0| ^ (J + 1) ≤ ∑ c0, |c3 c0| ^ (J + 1) :=
      Finset.single_le_sum (f := fun c0 => |c3 c0| ^ (J + 1)) (fun _ _ => by positivity) (Finset.mem_univ c0)
    have h2 : c3 c0 ^ (J + 1) ≤ |c3 c0| ^ (J + 1) := by rw [← abs_pow]; exact le_abs_self _
    linarith
  refine ⟨b * cq * Real.sqrt B1 * Real.exp ((p + M) * D') * (1 + Cm), by positivity, fun φ hφ g => ?_⟩
  obtain ⟨γ, hγ, υ, hυ, τ, d, hd, k, hk, ht, hr, e1⟩ := h4 g
  have eφ : LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g = LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ (γ * g) := by
    simp only [LocalHarmonicAnalysis.CuspFormDecay.cv, mul_assoc, hφ.2.1 γ hγ]
  have kΩ : dU d * k ∈ Ω := ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
  have nr0 : 0 ≤ nr φ := ENNReal.toReal_nonneg
  rcases comb (monoEquivOfFin ι rfl) (abs_nonneg c) (abs_nonneg r)
    (fun a b h => (neg_le_neg (le_abs_self c)).trans (ht a b h.le)) (hr.trans (le_abs_self r))
    with h | ⟨c0, hc0, s, s0, h3, h4⟩
  · refine ⟨γ, hγ, υ, hυ, _, kΩ, τ, D', D0, e1, h, ?_⟩
    rw [eφ]
    have z := (Hg φ hφ (γ * g)).1
    have y := tail (b := b) (cq := cq) (c3 := 1) (s := 0) (t := D') (J := J) (p := p) (M := M) (n := n) (D' := D') (Cm := Cm) (nr := nr φ)
      b0 (by positivity) nr0 (hB1 _ υ hυ _ kΩ τ _ D0 h e1) (N1 _) zero_le_one
      (by rw [one_pow, hCm]; linarith) le_rfl (by simp) D0 rfl
    simp only [Real.exp_zero, div_one, one_pow, mul_one] at y
    simpa using z.trans y
  · refine ⟨γ, hγ, υ, hυ, _, kΩ, τ, D' + n * s, by positivity, e1, h3, ?_⟩
    rw [eφ]
    exact (hk3 c0 hc0 φ hφ _ υ hυ _ kΩ τ s e1 s0 h4).trans
      (tail b0 (by positivity) nr0 (hB1 _ υ hυ _ kΩ τ _ (by positivity) h3 e1) (N1 _) (c30 c0 hc0) (hC c0) s0 rfl D0 rfl)
end gen
end TwistedTraceFormula.S.CuspFormRapidDecay
end
end
section
open Matrix Set Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.PolynomialHeightBounds₂
open LocalHarmonicAnalysis.FlathNumberField SymplecticTransfer
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
theorem finite_and_card_rational_points_le_mul_pow (D : AD F R B) {O : Set (GL ι (R × B))} (hO : IsCompact O) {Cf : Set (GL ι B)} (hC : IsCompact Cf) (E : ℝ) :
    ∃ (c : ℝ) (r : ℕ), 0 ≤ c ∧ ∀ (g : GL ι (R × B)) (T : ℝ), 1 ≤ T → ‖matL g‖ ≤ T → ‖matL g⁻¹‖ ≤ T → pF g ∈ Cf →
      ∀ S : Set (GL ι F), (∀ η ∈ S, ∃ t : ι → ℝ, (∀ i, |t i| ≤ E) ∧ ∃ x ∈ O, D.rat η = aT t * (g * x * g⁻¹)) →
      S.Finite ∧ (S.ncard : ℝ) ≤ c * T ^ r := by
  have pc : Continuous (pF : GL ι (R × B) → _) := glMap_cont continuous_snd
  have hK := (hC.mul (hO.image pc)).mul hC.inv
  obtain ⟨c, r, c0, hc⟩ := card_rational_points_le_pow D hK
  obtain ⟨m, hm⟩ := hO.exists_bound_of_continuousOn continuous_archimedeanMatrix₂.continuousOn
  set n : ℝ := (Fintype.card ι : ℝ)
  set A : ℝ := 1 + n * (Real.exp |E| * (n * (n * |m|)))
  have A0 : 0 ≤ n * (Real.exp |E| * (n * (n * |m|))) := by positivity
  have A1 : 1 ≤ A := by linarith
  refine ⟨c * A ^ r, 2 * r, by positivity, fun g T hT b1 b2 hg S hS => ?_⟩
  have T2 : 1 ≤ A * T ^ 2 := one_le_mul_of_one_le_of_one_le A1 (one_le_pow₀ hT)
  obtain ⟨f1, f2⟩ := hc (A * T ^ 2) T2 S fun η hη => by
    obtain ⟨t, ht, x, hx, e⟩ := hS η hη
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [archimedeanMatrix_mul₂]
      have a1 := mat3 g x g⁻¹ b1 ((hm x hx).trans (le_abs_self _)) b2
      have a2 : ‖matL (aT t : GL ι (R × B))‖ ≤ Real.exp |E| := aT_norm fun i => (ht i).trans (le_abs_self _)
      refine (norm_matrixMul_le₂ _ _).trans ?_
      have a3 := mul_le_mul a2 a1 (norm_nonneg _) (Real.exp_pos _).le
      refine (mul_le_mul_of_nonneg_left a3 (by positivity : (0:ℝ) ≤ Fintype.card ι)).trans ?_
      have T0 : 0 ≤ T ^ 2 := by positivity
      have e2 : (Fintype.card ι : ℝ) * (Real.exp |E| * ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (T * |m|) * T))) = (A - 1) * T ^ 2 := by
        simp only [A, n]; ring
      rw [e2]; nlinarith
    · rw [map_mul, aT_F, one_mul, map_mul, map_mul, map_inv]
      exact ⟨_, ⟨_, hg, _, ⟨x, hx, rfl⟩, rfl⟩, _, Set.inv_mem_inv.2 hg, rfl⟩
  refine ⟨f1, f2.trans (le_of_eq ?_)⟩
  rw [mul_pow, ← pow_mul, mul_assoc]
end UnitaryTraceFormula.PolynomialHeightBounds₂
end
end
section
open Matrix Set Filter Topology MeasureTheory Module
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.PolynomialHeightBounds₂
open SimpleTraceFormula SimpleTraceFormula.CuspFormSmoothing
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI pj)
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct isClosedEmbedding_jG adK ArchimedeanCompletionProduct pF aT matL norm_matrixMul_le₂ archimedeanMatrix_mul₂ aT_norm aT_F mat3 card_rational_points_le_pow)
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
theorem hI_ge (a : GA K (Fin N)) : 1 ≤ UnitaryConverseTheorem.hI a := by
  have := norm_nonneg (fun i j : Fin N => (((jG a).val i j).1 : ArchimedeanCompletionProduct K))
  have := norm_nonneg (fun i j : Fin N => (((jG a⁻¹).val i j).1 : ArchimedeanCompletionProduct K))
  show 1 ≤ 1 + _ + _
  unfold UnitaryConverseTheorem.nI
  linarith
theorem matL_le (a : GA K (Fin N)) : ‖matL (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (jG a)‖ ≤ UnitaryConverseTheorem.hI a := by
  have h : ‖matL (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (jG a)‖ = UnitaryConverseTheorem.nI a := rfl
  have := norm_nonneg (fun i j : Fin N => (((jG a⁻¹).val i j).1 : ArchimedeanCompletionProduct K))
  rw [h]
  show _ ≤ 1 + UnitaryConverseTheorem.nI a + UnitaryConverseTheorem.nI a⁻¹
  unfold UnitaryConverseTheorem.nI
  linarith
theorem hI_inv (a : GA K (Fin N)) : UnitaryConverseTheorem.hI a⁻¹ = UnitaryConverseTheorem.hI a := by
  show 1 + UnitaryConverseTheorem.nI a⁻¹ + UnitaryConverseTheorem.nI a⁻¹⁻¹ = 1 + UnitaryConverseTheorem.nI a + UnitaryConverseTheorem.nI a⁻¹
  rw [inv_inv]; ring
theorem matL_le' (a : GA K (Fin N)) : ‖matL (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (jG a⁻¹)‖ ≤ UnitaryConverseTheorem.hI a := hI_inv a ▸ matL_le a⁻¹
set_option maxHeartbeats 1000000 in
theorem cnt (hN : 0 < N) (s : Soft K N) {c0 : ℝ} (hc : 0 < c0) {Ωc : Set (GA K (Fin N))} (hΩ : IsCompact Ωc)
    {Ωf : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))} (hf : IsCompact Ωf) :
    ∃ (c : ℝ) (r : ℕ), 0 ≤ c ∧ ∀ a : GA K (Fin N), a.2 ∈ Ωf → ∀ b : GA K (Fin N),
      {γ : Gam K N c0 | a⁻¹ * γ.1 * b ∈ Ωc}.Finite ∧
      ({γ : Gam K N c0 | a⁻¹ * γ.1 * b ∈ Ωc}.ncard : ℝ) ≤ c * UnitaryConverseTheorem.hI a ^ r := by
  have := s.lgA
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin N)
  have hO := hΩ.mul hΩ.inv
  set O := Ωc * Ωc⁻¹ with hOd
  obtain ⟨R, hR⟩ := hO.exists_bound_of_continuousOn AutomorphicRepresentationsGL.continuous_logNormDet.continuousOn
  have hOj : IsCompact ((jG : GA K (Fin N) → _) '' O) := hO.image isClosedEmbedding_jG.continuous
  obtain ⟨cc, r, cc0, hcc⟩ := finite_and_card_rational_points_le_mul_pow (adK χ) hOj hf |R|
  have tγ : ∀ p : GL (Fin N) K × ℤ, AutomorphicRepresentationsGL.tG (rationalToAdelicGL₄ K _ p.1 * scA (aI c0) ^ p.2 : GA K (Fin N)) = p.2 * c0 := fun p => by
    rw [AutomorphicRepresentationsGL.logNormDet_mul, logModulus_ratG_eq_zero, tGa_zpow, AutomorphicRepresentationsGL.tG_scA_aI]; ring
  choose f hf1 using fun γ : Gam K N c0 => ((s.mem hN c0 hc γ.1).1 γ.2).exists
  have fi : Function.Injective f := fun x y e => Subtype.ext (by rw [hf1 x, hf1 y, e])
  have tf : ∀ γ : Gam K N c0, AutomorphicRepresentationsGL.tG γ.1 = (f γ).2 * c0 := fun γ => by
    conv_lhs => rw [hf1 γ]
    exact tγ _
  have pf : ∀ γ : Gam K N c0, scA (aI (-AutomorphicRepresentationsGL.tG γ.1)) * γ.1 = rationalToAdelicGL₄ K _ (f γ).1 := fun γ => by
    have : (pj γ.1).1 = rationalToAdelicGL₄ K _ (f γ).1 := by
      conv_lhs => rw [hf1 γ]
      rw [AutomorphicRepresentationsGL.normOneProj_mul, pj_scA_zpow_eq_one hN, mul_one, AutomorphicRepresentationsGL.normOneProj_coe ⟨_, AutomorphicRepresentationsGL.rat_mem _⟩]
    exact this
  have main : ∀ a : GA K (Fin N), a.2 ∈ Ωf → {γ : Gam K N c0 | a⁻¹ * γ.1 * a ∈ O}.Finite ∧
      ({γ : Gam K N c0 | a⁻¹ * γ.1 * a ∈ O}.ncard : ℝ) ≤ (cc * UnitaryConverseTheorem.hI a ^ r) * (2 * |R| / c0 + 1) := fun a ha => by
    set Z := {γ : Gam K N c0 | a⁻¹ * γ.1 * a ∈ O}
    have h1 := hI_ge a
    have ginv : ∀ γ ∈ Z, |AutomorphicRepresentationsGL.tG γ.1| ≤ R := fun γ hγ => by
      have := hR _ hγ
      have i : AutomorphicRepresentationsGL.tG a⁻¹ = - AutomorphicRepresentationsGL.tG a := by
        have := AutomorphicRepresentationsGL.logNormDet_mul a a⁻¹; rw [mul_inv_cancel, tGa_one] at this; linarith
      rw [AutomorphicRepresentationsGL.logNormDet_mul, AutomorphicRepresentationsGL.logNormDet_mul, i, Real.norm_eq_abs] at this
      convert this using 2; ring
    have pg : pF (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (jG a) ∈ Ωf := by
      have : pF (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (jG a) = a.2 := by
        conv_rhs => rw [← LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self a]
        rfl
      rwa [this]
    obtain ⟨F1, F2⟩ := hcc (jG a) (UnitaryConverseTheorem.hI a) h1 (matL_le a) (by rw [← map_inv]; exact matL_le' a) pg
      ((fun γ => (f γ).1) '' Z) (by
      rintro _ ⟨γ, hγ, rfl⟩
      set x := a⁻¹ * γ.1 * a with hx
      have ex : γ.1 = a * x * a⁻¹ := by rw [hx]; group
      refine ⟨fun _ => -AutomorphicRepresentationsGL.tG γ.1, fun _ => by
        rw [abs_neg]; exact (ginv γ hγ).trans (le_abs_self _), jG x, ⟨x, hγ, rfl⟩, ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul, ← ex, ← UnitaryTraceComparison.ConstantTermAnalysis.C.embedding_real_scalar_fin_eq_torus_const, ← map_mul, pf γ]
      rfl)
    obtain ⟨Tf, Tc⟩ := ncard_T (lo := 0) (R := R) hc
    have mp : MapsTo f Z (((fun γ => (f γ).1) '' Z) ×ˢ {m : ℤ | |m * c0 - 0| ≤ R}) := fun γ hγ =>
      ⟨⟨γ, hγ, rfl⟩, by
        show |((f γ).2 : ℝ) * c0 - 0| ≤ R
        rw [sub_zero, ← tf]; exact ginv γ hγ⟩
    have fin := F1.prod Tf
    refine ⟨Finite.of_injOn mp fi.injOn fin, ?_⟩
    refine (Nat.cast_le.2 (ncard_le_ncard_of_injOn _ mp fi.injOn fin)).trans ?_
    rw [ncard_prod, Nat.cast_mul]
    exact mul_le_mul F2 Tc (Nat.cast_nonneg _) (by positivity)
  refine ⟨cc * (2 * |R| / c0 + 1), r, by positivity, fun a ha b => ?_⟩
  obtain ⟨m1, m2⟩ := main a ha
  have e3 : cc * UnitaryConverseTheorem.hI a ^ r * (2 * |R| / c0 + 1) = cc * (2 * |R| / c0 + 1) * UnitaryConverseTheorem.hI a ^ r := by ring
  rcases {γ : Gam K N c0 | a⁻¹ * γ.1 * b ∈ Ωc}.eq_empty_or_nonempty with z | ⟨γ0, h0⟩
  · rw [z]
    have := hI_ge a
    simp only [finite_empty, ncard_empty, Nat.cast_zero, true_and]
    positivity
  have mp : MapsTo (· * γ0⁻¹) {γ : Gam K N c0 | a⁻¹ * γ.1 * b ∈ Ωc} {γ : Gam K N c0 | a⁻¹ * γ.1 * a ∈ O} := fun γ h =>
    ⟨_, h, _, Set.inv_mem_inv.2 h0, by simp [mul_assoc]⟩
  have i := (mul_left_injective γ0⁻¹).injOn (s := {γ : Gam K N c0 | a⁻¹ * γ.1 * b ∈ Ωc})
  refine ⟨Finite.of_injOn mp i m1, ?_⟩
  exact (Nat.cast_le.2 (ncard_le_ncard_of_injOn _ mp i m1)).trans (m2.trans_eq e3)
end UnitaryTraceFormula.PolynomialHeightBounds₂
end
end
section
open Matrix Set Filter Topology MeasureTheory Module
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.CuspFormRapidDecay
open SimpleTraceFormula SimpleTraceFormula.CuspFormSmoothing UnitaryWhittaker.R.FiniteOrderFactorisation
open AutomorphicRepresentationsGL (GA)
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct isClosedEmbedding_jG adK ArchimedeanCompletionProduct pF pI dL aT)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem decA (sf : Soft K n) (hn : 0 < n) {c : ℝ} (hc : 0 < c) [LG (GA K (Fin n))] [Countable (Gam K n c)]
    (μ : Measure (GA K (Fin n))) [IsTwoSidedHaarMeasure μ] (D : Set (GA K (Fin n))) (hD : IsFundamentalDomain (Gam K n c) D μ)
    {Ω : Set (GA K (Fin n))} (hΩ : IsCompact Ω) : ∃ ω Ω₁ : Set (GL (Fin n) (AdeleRingProduct K)), IsCompact ω ∧ IsCompact Ω₁ ∧
      ∀ M : ℕ, ∀ (a : ArchimedeanGL₄ K n → ℂ) (f : GF K n → ℂ), SmI a → IsLocallyConstantCompactSupport₂ f →
      tsupport (fun x : GA K (Fin n) => a x.1 * f x.2) ⊆ Ω → ∃ C : ℝ, 0 ≤ C ∧ ∀ φ ∈ SymplecticTransfer.C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D, ∀ g,
      ∃ γ ∈ Gam K n c, ∃ υ ∈ ω, ∃ κ ∈ Ω₁, ∃ (τ : Fin n → ℝ) (t : ℝ), 0 ≤ t ∧ jG (γ * g) = υ * aT τ * κ ∧ (∀ i, |τ i| ≤ t) ∧
        ‖∫ x, a x.1 * f x.2 * φ (g * x) ∂μ‖ ≤ C * (eLpNorm φ 2 (μ.restrict D)).toReal * Real.exp (-(M * t)) := by
  have s := sf
  have := s.lgF
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin n) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  have hmem : ∀ γ ∈ Gam K n c, ∃ (η : GL (Fin n) K) (m : ℤ), γ = AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ η * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI c) ^ m :=
    fun γ h => let ⟨p, hp, _⟩ := (s.mem hn c hc γ).1 h; ⟨p.1, p.2, hp⟩
  have g1 := CuspFormSmoothing.exists_siegel_decomposition_adelic hn χ P hc
  have g3 := fun c0 (_ : LocallyCompactSpace (LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical (LocalHarmonicAnalysis.FlathNumberField.jG (K := K) (ι := Fin n)) c0)) =>
    CuspFormSmoothing.exists_quotientMeasure_unipotent (Γ := Gam K n c) LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG (s.disc hn c hc) (CuspFormSmoothing.exists_mem_lattice_eq_rational χ c) c0
  have g2 : ∀ {Ω : Set (AutomorphicRepresentationsGL.GA K (Fin n))}, IsCompact Ω → ∀ {ω Y : Set (GL (Fin n) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K))},
      IsCompact ω → IsCompact Y → _ := fun {_} hΩ {_ _} hω hY => CuspFormSmoothing.countA hn χ hc hmem hΩ hω hY
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨ω, Ω₁, hω, hΩ₁, H⟩ := rapid_decay_siegel_linear_L2 (D := LocalHarmonicAnalysis.FlathNumberField.adK χ) (j := LocalHarmonicAnalysis.FlathNumberField.jG (K := K) (ι := Fin n)) P μ hD
    (fun c0 hc0 => CuspFormSmoothing.nh_jG_of_exists_lt c0 hc0) LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG g1 g2 (fun c0 _ => g3 c0 inferInstance) CuspFormSmoothing.mkA (CuspFormSmoothing.exists_mem_lattice_eq_rational χ c) hΩ
  refine ⟨ω, Ω₁, hω, hΩ₁, fun M a f ha hf hs => ?_⟩
  obtain ⟨k, hk⟩ := H M
  have hK : IsContDiffTestFunction k a := ⟨ha.1, let ⟨Φ, hΦ, e⟩ := ha.2; ⟨Φ, hΦ.of_le (by exact_mod_cast le_top), e⟩⟩
  obtain ⟨C, C0, hC⟩ := hk _ (isContDiffKernel_tensor hK hf) hs (CuspFormSmoothing.awA (A := a) s.tdF hf)
  exact ⟨C, C0, fun φ hφ g => hC φ hφ g⟩
open C in
def IsDegreeChangeBounded {N : ℕ} (z : GA K (Fin N)) (c : ℝ) : Prop :=
  ∀ (x : GA K (Fin N)) (W : Submodule K (Fin N → K)), C.deg x W - finrank K W * c ≤ C.deg (x * z) W
theorem IsDegreeChangeBounded.mul {N : ℕ} {z z' : GA K (Fin N)} {c c' : ℝ} (h : IsDegreeChangeBounded z c) (h' : IsDegreeChangeBounded z' c') : IsDegreeChangeBounded (z * z') (c + c') := fun x W => by
  have a := h x W
  have b := h' (x * z) W
  rw [mul_assoc] at b
  linarith
theorem IsDegreeChangeBounded.pow {N : ℕ} {z : GA K (Fin N)} {c : ℝ} (h : IsDegreeChangeBounded z c) (m : ℕ) : IsDegreeChangeBounded (z ^ m) (m * c) := by
  induction m with
  | zero => intro x W; simp
  | succ m ih =>
    have := ih.mul h
    rw [pow_succ]
    intro x W
    have := this x W
    push_cast
    linarith
theorem pol_le_of_lp (h : C.DegreeSupermodularNorthcott) {N : ℕ} (hN : 1 ≤ N) {y : GA K (Fin N)} {B : ℝ} (hB0 : 0 ≤ B) (a : IsDegreeChangeBounded y B) (b : IsDegreeChangeBounded y⁻¹ B) {k : ℕ}
    (hk : k ≤ N) : C.pol h y k ≤ (∑ k ∈ Finset.range (N + 1), |C.pol h (1 : GA K (Fin N)) k|) + 2 * B * N := by
  have fr : finrank K (Fin N → K) = N := Module.finrank_fin_fun K
  have nr : C.Near (C.adelicDegreeFunction h (1 : GA K (Fin N))) (C.adelicDegreeFunction h y) B (LinearEquiv.refl K _) := by
    intro W
    have a := a 1 W
    have b := b y W
    rw [one_mul] at a
    rw [mul_inv_cancel] at b
    simp only [LinearEquiv.refl_toLinearMap, LinearEquiv.refl_symm, Submodule.map_id]
    constructor
    · show C.deg 1 W - _ ≤ C.deg y W
      linarith [mul_comm B (finrank K W : ℝ)]
    · show C.deg y W - _ ≤ C.deg 1 W
      linarith [mul_comm B (finrank K W : ℝ)]
  have p := ((C.hn3 K _ _ _).2 B _ hB0 nr).1 k (by rw [fr]; exact hk)
  have t := a 1 ⊤
  rw [one_mul, finrank_top, fr] at t
  have Np : (0 : ℝ) < N := by exact_mod_cast hN
  have kN : (k : ℝ) ≤ N := by exact_mod_cast hk
  have k0 : (0 : ℝ) ≤ k := by positivity
  have s : C.pol h (1 : GA K (Fin N)) k ≤ ∑ k ∈ Finset.range (N + 1), |C.pol h (1 : GA K (Fin N)) k| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |C.pol h (1 : GA K (Fin N)) k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  have q : (k : ℝ) / N * C.deg (1 : GA K (Fin N)) ⊤ - (k : ℝ) * B ≤ (k : ℝ) / N * C.deg y ⊤ := by
    have := mul_le_mul_of_nonneg_left t (by positivity : (0 : ℝ) ≤ (k : ℝ) / N)
    have e : (k : ℝ) / N * (C.deg (1 : GA K (Fin N)) ⊤ - N * B) = (k : ℝ) / N * C.deg (1 : GA K (Fin N)) ⊤ - k * B := by
      field_simp
    linarith
  have p2 := (abs_le.1 p).2
  have kB : (k : ℝ) * B ≤ N * B := mul_le_mul_of_nonneg_right kN hB0
  unfold C.pol at s ⊢
  linarith
theorem aT_pow {N : ℕ} (σ : Fin N → ℝ) (m : ℕ) : (aT ((m : ℝ) • σ) : GL (Fin N) (AdeleRingProduct K)) = aT σ ^ m := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_smul, pow_zero]
    refine Units.ext ?_
    have := LocalHarmonicAnalysis.FlathNumberField.aT_add (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (0 : Fin N → ℝ) 0
    rw [add_zero] at this
    exact congrArg Units.val (mul_eq_left.1 this.symm)
  | succ m ih =>
    rw [Nat.cast_succ, add_smul, one_smul, LocalHarmonicAnalysis.FlathNumberField.aT_add, ih, pow_succ]
theorem aT_eq {N : ℕ} (τ : Fin N → ℝ) {m : ℕ} (hm : (m : ℝ) ≠ 0) :
    (aT τ : GL (Fin N) (AdeleRingProduct K)) = aT ((m : ℝ)⁻¹ • τ) ^ m := by
  rw [← aT_pow, smul_smul, mul_inv_cancel₀ hm, one_smul]
theorem sec_eq {G G' : Type} [Group G] [Group G'] (f : G →* G') (hf : Function.Injective f) (s : G' → G)
    (hs : ∀ u, f (s u) = u) {y : G} {υ κ a : G'} {m : ℕ} (e : f y = υ * a ^ m * κ) :
    y = s υ * s a ^ m * s κ ∧ y⁻¹ = s κ⁻¹ * s a⁻¹ ^ m * s υ⁻¹ := by
  constructor
  · exact hf (by rw [map_mul, map_mul, map_pow, hs, hs, hs, e])
  · exact hf (by rw [map_inv, map_mul, map_mul, map_pow, hs, hs, hs, e, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_pow, mul_assoc])
set_option maxHeartbeats 1600000 in
theorem pol_le_linear_siegel (h : C.DegreeSupermodularNorthcott) {N : ℕ} (hN : 1 ≤ N) {ω Ω₁ : Set (GL (Fin N) (AdeleRingProduct K))} (hω : IsCompact ω) (hΩ : IsCompact Ω₁) :
    ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 1 ≤ c₁ ∧ ∀ (y : GA K (Fin N)) (υ κ : GL (Fin N) (AdeleRingProduct K)) (τ : Fin N → ℝ) (t : ℝ), υ ∈ ω → κ ∈ Ω₁ → 0 ≤ t →
      jG y = υ * aT τ * κ → (∀ i, |τ i| ≤ t) → ∀ k ≤ N, C.pol h y k ≤ c₀ + c₁ * t := by
  set cube : Set (Fin N → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-1) 1
  have hc : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  set Q : Set (GL (Fin N) (AdeleRingProduct K)) := (ω ∪ ω⁻¹) ∪ ((Ω₁ ∪ Ω₁⁻¹) ∪ aT '' cube)
  have hQ : IsCompact Q := (hω.union hω.inv).union ((hΩ.union hΩ.inv).union (hc.image LocalHarmonicAnalysis.FlathNumberField.aT_cont))
  obtain ⟨B, B0, hB⟩ := C.Ch.lip_cpt C.deg1 (isClosedEmbedding_jG.isCompact_preimage hQ)
  have L : ∀ u ∈ Q, IsDegreeChangeBounded (LocalHarmonicAnalysis.FlathNumberField.tG u) B := fun u hu x W => by
    refine hB _ ?_ x W
    show jG (LocalHarmonicAnalysis.FlathNumberField.tG u) ∈ Q
    rwa [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
  set S₀ := ∑ k ∈ Finset.range (N + 1), |C.pol h (1 : GA K (Fin N)) k|
  have S0 : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨S₀ + 8 * B * N, 2 * B * N + 1, by positivity, by linarith [show (0 : ℝ) ≤ B * N by positivity],
    fun y υ κ τ t hυ hκ t0 e ht k hk => ?_⟩
  set m : ℕ := ⌈t⌉₊ + 1
  have m0 : (0 : ℝ) < m := by positivity
  have mt : t ≤ m := (Nat.le_ceil t).trans (by simp [m])
  have mt2 : (m : ℝ) ≤ t + 2 := by
    have := (Nat.ceil_lt_add_one t0).le
    simp only [m]; push_cast; linarith
  set σ : Fin N → ℝ := (m : ℝ)⁻¹ • τ
  have σc : σ ∈ cube := fun i _ => by
    have : |σ i| ≤ 1 := by
      simp only [σ, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos m0]
      rw [inv_mul_le_iff₀ m0, mul_one]
      exact (ht i).trans mt
    exact abs_le.1 this
  have σc' : -σ ∈ cube := fun i _ => by
    have := σc i (Set.mem_univ _)
    exact ⟨by simp; linarith [this.2], by simp; linarith [this.1]⟩
  have eτ : (aT τ : GL (Fin N) (AdeleRingProduct K)) = aT σ ^ m := aT_eq τ m0.ne'
  obtain ⟨ey, ey'⟩ := sec_eq jG isClosedEmbedding_jG.injective LocalHarmonicAnalysis.FlathNumberField.tG LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self (e.trans (by rw [eτ]))
  rw [LocalHarmonicAnalysis.FlathNumberField.aT_inv] at ey'
  have l1 : IsDegreeChangeBounded y (B + m * B + B) := by
    rw [ey]
    exact ((L υ (.inl (.inl hυ))).mul ((L _ (.inr (.inr ⟨σ, σc, rfl⟩))).pow m)).mul (L κ (.inr (.inl (.inl hκ))))
  have l2 : IsDegreeChangeBounded y⁻¹ (B + m * B + B) := by
    rw [ey']
    exact ((L _ (.inr (.inl (.inr (by simpa using hκ))))).mul ((L _ (.inr (.inr ⟨-σ, σc', rfl⟩))).pow m)).mul
      (L _ (.inl (.inr (by simpa using hυ))))
  have := pol_le_of_lp h hN (by positivity) l1 l2 hk
  have Np : (0 : ℝ) ≤ N := by positivity
  have e3 : 2 * (B + m * B + B) * N ≤ 8 * B * N + 2 * B * N * t := by
    have a1 : (m : ℝ) * B ≤ (t + 2) * B := mul_le_mul_of_nonneg_right mt2 B0
    have a2 : (B + m * B + B) * N ≤ (4 * B + B * t) * N := mul_le_mul_of_nonneg_right (by linarith) Np
    linarith
  linarith
end TwistedTraceFormula.S.CuspFormRapidDecay
end
end
section
open Matrix Set Filter Topology Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.PolynomialHeightBounds₂
open TwistedTraceFormula TwistedTraceFormula.S.CuspFormRapidDecay
open AutomorphicRepresentationsGL (GA)
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct ArchimedeanCompletionProduct matL)
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
theorem lp_lip (z : GA K (Fin N)) : IsDegreeChangeBounded z (C.lip z) := fun x W => (C.deg1 K N x).2.2.2.1 z W
theorem lp_mono {z : GA K (Fin N)} {c c' : ℝ} (h : IsDegreeChangeBounded z c) (e : c ≤ c') : IsDegreeChangeBounded z c' := fun x W => by
  have := h x W
  have r : (0 : ℝ) ≤ finrank K W := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left e r]
theorem ent_le (a : GA K (Fin N)) (i j : Fin N) : ‖(((jG a).val i j).1 : ArchimedeanCompletionProduct K)‖ ≤ UnitaryConverseTheorem.hI a :=
  ((norm_le_pi_norm (matL (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (jG a) i) j).trans
    (norm_le_pi_norm (matL (R := ArchimedeanCompletionProduct K) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ K) (jG a)) i)).trans (matL_le a)
theorem norm_real_entry_le (a : GA K (Fin N)) (w : AutomorphicRepresentationsGL.RP K) (i j : Fin N) : ‖(a.1.1 w).val i j‖ ≤ UnitaryConverseTheorem.hI a :=
  ((norm_le_pi_norm (fun w => (a.1.1 w).val i j) w).trans (norm_fst_le (((jG a).val i j).1 : ArchimedeanCompletionProduct K))).trans (ent_le a i j)
theorem norm_complex_entry_le (a : GA K (Fin N)) (w : AutomorphicRepresentationsGL.CP K) (i j : Fin N) : ‖(a.1.2 w).val i j‖ ≤ UnitaryConverseTheorem.hI a :=
  ((norm_le_pi_norm (fun w => (a.1.2 w).val i j) w).trans (norm_snd_le (((jG a).val i j).1 : ArchimedeanCompletionProduct K))).trans (ent_le a i j)
theorem mxE_le_of_forall_norm_le {R : Type} [NormedRing R] (hN : 0 < N) {A : Matrix (Fin N) (Fin N) R} {M : ℝ} (h : ∀ i j, ‖A i j‖ ≤ M) : C.mxE A ≤ M := by
  have : Nonempty (Fin N × Fin N) := ⟨(⟨0, hN⟩, ⟨0, hN⟩)⟩
  exact ciSup_le fun p => h p.1 p.2
theorem mxE_nonneg₂ {R : Type} [NormedRing R] (A : Matrix (Fin N) (Fin N) R) : 0 ≤ C.mxE A := Real.iSup_nonneg fun _ => norm_nonneg _
theorem max_zero_log_le_self₂ {x : ℝ} (hx : 0 ≤ x) : max 0 (Real.log x) ≤ x := max_le hx (Real.log_le_self hx)
theorem lip_fin0 (hN : 0 < N) (z : GA K (Fin N)) (hz : z.2 = 1) :
    ∑ᶠ v, max 0 (Real.log (C.mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) z.2)⁻¹).val)) = 0 := by
  have : ∀ v : AdelicSymplecticBasics.Pl K, max 0 (Real.log (C.mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) z.2)⁻¹).val)) = 0 := fun v => by
    rw [hz, map_one, inv_one, Units.val_one]
    refine max_eq_left (Real.log_nonpos (mxE_nonneg₂ _) (mxE_le_of_forall_norm_le hN fun i j => ?_))
    rw [Matrix.one_apply]
    split_ifs <;> simp
  exact (finsum_congr this).trans finsum_zero
theorem lip_inf (hN : 0 < N) (a : GA K (Fin N)) :
    C.lip ((a.1, 1) : GA K (Fin N)) ≤ ((Fintype.card (AutomorphicRepresentationsGL.RP K) + 2 * Fintype.card (AutomorphicRepresentationsGL.CP K)) * N : ℝ) * UnitaryConverseTheorem.hI a := by
  have h1 := hI_ge a
  have Np : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have bR : ∀ w : AutomorphicRepresentationsGL.RP K, max 0 (Real.log (N * C.mxE ((a.1.1 w)⁻¹).val)) ≤ N * UnitaryConverseTheorem.hI a := fun w => by
    have m : C.mxE ((a.1.1 w)⁻¹).val ≤ UnitaryConverseTheorem.hI a := mxE_le_of_forall_norm_le hN fun i j => hI_inv a ▸ norm_real_entry_le a⁻¹ w i j
    exact (max_zero_log_le_self₂ (mul_nonneg Np (mxE_nonneg₂ _))).trans (mul_le_mul_of_nonneg_left m Np)
  have bC : ∀ w : AutomorphicRepresentationsGL.CP K, max 0 (Real.log (N * C.mxE ((a.1.2 w)⁻¹).val)) ≤ N * UnitaryConverseTheorem.hI a := fun w => by
    have m : C.mxE ((a.1.2 w)⁻¹).val ≤ UnitaryConverseTheorem.hI a := mxE_le_of_forall_norm_le hN fun i j => hI_inv a ▸ norm_complex_entry_le a⁻¹ w i j
    exact (max_zero_log_le_self₂ (mul_nonneg Np (mxE_nonneg₂ _))).trans (mul_le_mul_of_nonneg_left m Np)
  have sR := Finset.sum_le_card_nsmul (Finset.univ : Finset (AutomorphicRepresentationsGL.RP K)) _ _ fun w _ => bR w
  have sC := Finset.sum_le_card_nsmul (Finset.univ : Finset (AutomorphicRepresentationsGL.CP K)) (fun w => 2 * max 0 (Real.log (N * C.mxE ((a.1.2 w)⁻¹).val)))
    (2 * (N * UnitaryConverseTheorem.hI a)) fun w _ => by have := bC w; linarith
  have f0 := lip_fin0 hN ((a.1, 1) : GA K (Fin N)) rfl
  unfold C.lip
  rw [f0]
  simp only [nsmul_eq_mul, Finset.card_univ] at sR sC
  refine (add_le_add (add_le_add sR sC) le_rfl).trans_eq ?_
  ring
theorem pol_bd (hN : 1 ≤ N) {Ωc : Set (GA K (Fin N))} (hc : IsCompact Ωc) {Ωf : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))} (hf : IsCompact Ωf) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a : GA K (Fin N), a.2 ∈ Ωf → ∀ z ∈ Ωc, ∀ k ≤ N, C.pol C.deg2 (a * z) k ≤ c * UnitaryConverseTheorem.hI a := by
  have cont : Continuous (fun f : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) => ((1, f) : GA K (Fin N))) := continuous_const.prodMk continuous_id
  have hS := hf.image cont
  set S := (fun f : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) => ((1, f) : GA K (Fin N))) '' Ωf
  set Q := (S ∪ S⁻¹) ∪ (Ωc ∪ Ωc⁻¹)
  have hQ : IsCompact Q := (hS.union hS.inv).union (hc.union hc.inv)
  obtain ⟨B, B0, hB⟩ := C.Ch.lip_cpt C.deg1 hQ
  have L : ∀ u ∈ Q, IsDegreeChangeBounded u B := fun u hu x W => hB u hu x W
  set c1 : ℝ := (Fintype.card (AutomorphicRepresentationsGL.RP K) + 2 * Fintype.card (AutomorphicRepresentationsGL.CP K)) * N
  have c10 : 0 ≤ c1 := by positivity
  set S0 := ∑ k ∈ Finset.range (N + 1), |C.pol C.deg2 (1 : GA K (Fin N)) k|
  have S00 : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have Np : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  refine ⟨S0 + 2 * (c1 + 2 * B) * N, by positivity, fun a ha z hz k hk => ?_⟩
  have h1 := hI_ge a
  set ai : GA K (Fin N) := (a.1, 1)
  set af : GA K (Fin N) := (1, a.2)
  have ea : a * z = ai * af * z := congrArg (· * z) (Prod.ext (mul_one _).symm (one_mul _).symm : a = ai * af)
  have eai : ai⁻¹ = (((a⁻¹).1, 1) : GA K (Fin N)) := Prod.ext rfl inv_one
  have mf : af ∈ S := ⟨_, ha, rfl⟩
  have l0 : IsDegreeChangeBounded ai (c1 * UnitaryConverseTheorem.hI a) := lp_mono (lp_lip ai) (lip_inf hN a)
  have l0' : IsDegreeChangeBounded ai⁻¹ (c1 * UnitaryConverseTheorem.hI a) := lp_mono (lp_lip _) (by rw [eai]; exact (hI_inv a) ▸ lip_inf hN a⁻¹)
  have l1 : IsDegreeChangeBounded (a * z) (c1 * UnitaryConverseTheorem.hI a + B + B) := by
    rw [ea]
    exact (l0.mul (L af (.inl (.inl mf)))).mul (L z (.inr (.inl hz)))
  have l2 : IsDegreeChangeBounded (a * z)⁻¹ (c1 * UnitaryConverseTheorem.hI a + B + B) := by
    have e : (a * z)⁻¹ = z⁻¹ * af⁻¹ * ai⁻¹ := by rw [ea]; simp only [_root_.mul_inv_rev, mul_assoc]
    rw [e]
    exact lp_mono (((L _ (.inr (.inr (Set.inv_mem_inv.2 hz)))).mul (L _ (.inl (.inr (Set.inv_mem_inv.2 mf))))).mul l0') (by linarith)
  have := pol_le_of_lp C.deg2 hN (by positivity) l1 l2 hk
  refine this.trans ?_
  have : B ≤ B * UnitaryConverseTheorem.hI a := le_mul_of_one_le_right B0 h1
  have : S0 ≤ S0 * UnitaryConverseTheorem.hI a := le_mul_of_one_le_right S00 h1
  have e5 : 2 * (c1 * UnitaryConverseTheorem.hI a + B + B) * N ≤ 2 * (c1 * UnitaryConverseTheorem.hI a + B * UnitaryConverseTheorem.hI a + B * UnitaryConverseTheorem.hI a) * N := by gcongr
  nlinarith
theorem ht_bd (hN : 1 ≤ N) {Ωc : Set (GA K (Fin N))} (hc : IsCompact Ωc) {Ωf : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))} (hf : IsCompact Ωf) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a : GA K (Fin N), a.2 ∈ Ωf → ∀ z ∈ Ωc, 1 + ∑ i, C.halfPolygonVector C.deg2 (N := N) (a * z) i ≤ c * UnitaryConverseTheorem.hI a := by
  obtain ⟨c, c0, hc'⟩ := pol_bd hN hc hf
  refine ⟨1 + (N / 2 : ℕ) * (2 * c), by positivity, fun a ha z hz => ?_⟩
  have h1 := hI_ge a
  have s := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (N / 2))) (fun i => C.halfPolygonVector C.deg2 (N := N) (a * z) i)
    (2 * (c * UnitaryConverseTheorem.hI a)) fun i _ => by
      have := hc' a ha z hz (i + 1) (by have := i.2; omega)
      have := hc' a ha z hz (N - (i + 1)) (by omega)
      show C.pol C.deg2 (a * z) (i + 1) + C.pol C.deg2 (a * z) (N - (i + 1)) ≤ _
      linarith
  simp only [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at s
  nlinarith
end UnitaryTraceFormula.PolynomialHeightBounds₂
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Pointwise
open MeasureTheory Filter NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula.S.CuspFormRapidDecay
section gen
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N UnitaryTraceComparison.Tr SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} (hD : IsFundamentalDomain Γ D μ) {φ : H → ℂ}
include hD in
theorem op_ae_eq_convolution (hf : μ D < ⊤) (m : Measurable φ) (hφ : Integrable φ μ) (f : C2S Γ μ D 𝒩) :
    ((Op (LC 𝒩 hD) μ φ (jH _ f)).1 : H → ℂ) =ᵐ[μ.restrict D] fun y => ∫ g, φ g * f.1 (y * g) ∂μ := by
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  have mr := WhittakerL2Bounds.measurable_uncurry_mul_right (j := id) measurable_id f.2.1
  have hB := fun x (_ : φ x ≠ 0) => (WhittakerL2Bounds.eLpNorm_mul_right_restrict hD f.2.2.1 x).le
  have p := WhittakerL2Bounds.pair_int hφ mr f.2.2.2.1.eLpNorm_ne_top hB (memLp_const (1 : ℂ))
  simp only [mul_one] at p
  have mG : MemLp (fun y => ∫ g, φ g * f.1 (y * g) ∂μ) 2 (μ.restrict D) :=
    (WhittakerL2Bounds.cs hφ.1 mr hB).trans_lt (ENNReal.mul_lt_top hφ.2 f.2.2.2.1.eLpNorm_lt_top)
  have e : (Op (LC 𝒩 hD) μ φ (jH _ f)).1 = mG.toLp _ := ext_inner_left ℂ fun e => by
    let l : (LC 𝒩 hD).E →L[ℂ] ℂ := innerSL ℂ e ∘L (LinearMap.range (closedInvariantToLp (cuspidalL2Space_closed_invariant hD))).topologicalClosure.subtypeL
    have hl : ∀ f, l (jH _ f) = ∫ y in D, f.1 y * conj (e y) ∂μ := fun f =>
      (L2.inner_def e (jH (cuspidalL2Space_closed_invariant hD) f).1).trans (integral_congr_ae ((jH_ae_eq_restrict (cuspidalL2Space_closed_invariant hD) f).mono fun y hy => by
        show inner ℂ (e y) _ = _
        rw [hy]; simp))
    refine (congrArg l (Op_eq _ hφ _)).trans ((l.integral_comp_comm ((LC 𝒩 hD).op_int hφ _)).symm.trans ?_)
    rw [L2.inner_def, integral_congr_ae (g := fun y => (∫ g, φ g * f.1 (y * g) ∂μ) * conj (e y))
      (mG.coeFn_toLp.mono fun y hy => by simp [hy])]
    refine Eq.trans ?_ (WhittakerL2Bounds.pair hφ mr f.2.2.2.1.eLpNorm_ne_top hB (Lp.memLp e).star).symm
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [map_smul, smul_eq_mul]
    exact congrArg _ ((congrArg l (π0_j _ hD g f)).trans (hl _))
  rw [e]
  exact mG.coeFn_toLp
end gen
theorem ae_lim {X : Type} [MeasurableSpace X] {ν : Measure X} {A : Set X} {u : ℕ → MeasureTheory.Lp ℂ 2 ν} {f : MeasureTheory.Lp ℂ 2 ν}
    {b : ℕ → ℝ} {c : ℝ} (hu : Tendsto u atTop (𝓝 f)) (hb : Tendsto b atTop (𝓝 c))
    (h : ∀ k, ∀ᵐ x ∂ν, x ∈ A → ‖(u k : X → ℂ) x‖ ≤ b k) : ∀ᵐ x ∂ν, x ∈ A → ‖(f : X → ℂ) x‖ ≤ c := by
  have t : TendstoInMeasure ν (fun k => (u k : X → ℂ)) atTop (f : X → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp hu
  obtain ⟨ns, hm, hns⟩ := t.exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 h] with x h1 h2 hx
  exact le_of_tendsto_of_tendsto (h1.norm) (hb.comp hm.tendsto_atTop) (.of_forall fun k => h2 _ hx)
section glob
open UnitaryTraceFormula UnitaryBaseChange LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N TwistedTraceFormula.S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem le_two_mul_of_FT_ne_one (h2 : C.DegreeSupermodularNorthcott) {χ : ℝ → ℝ} (hχ : C.IsCutoffProfile χ) {T P : ℝ} (hT : 0 < T) {y : AutomorphicRepresentationsGL.GA E (Fin (n + 1))}
    (hP : ∀ k ≤ n + 1, C.pol h2 y k ≤ P) (hF : C.FT h2 χ T y ≠ 1) : T ≤ 2 * P := by
  by_contra hc
  refine hF ?_
  unfold C.FT
  refine Finset.prod_eq_one fun i _ => hχ.one _ ?_
  have hi := i.2
  have a := hP ((i : ℕ) + 1) (by omega)
  have b := hP (n + 1 - ((i : ℕ) + 1)) (by omega)
  have q : C.halfPolygonVector h2 y i / T ≤ 1 := by
    rw [div_le_one hT]
    unfold C.halfPolygonVector
    linarith
  have i1 : (1 : ℝ) ≤ ((i : ℕ) : ℝ) + 1 := by
    have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := by positivity
    linarith
  have i2 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - (((i : ℕ) : ℝ) + 1) := by
    have : (i : ℕ) + 1 + 1 ≤ n + 1 := by omega
    have : (((i : ℕ) + 1 + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢
    linarith
  have c : (1 : ℝ) ≤ (((i : ℕ) : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) - (((i : ℕ) : ℝ) + 1)) := by nlinarith
  linarith
theorem exp_arith {M c₀ c₁ t T A : ℝ} (M0 : 0 ≤ M) (c1 : 1 ≤ c₁) (hM : 2 * c₁ * |A| ≤ M) (T1 : 1 ≤ T)
    (h : T ≤ 2 * (c₀ + c₁ * t)) : -(M * t) ≤ M * c₀ / c₁ + -(A * T) := by
  have cp : 0 < c₁ := by linarith
  set r := M / c₁
  have r0 : 0 ≤ r := by positivity
  have e1 : M = r * c₁ := by simp only [r]; field_simp
  have e2 : M * c₀ / c₁ = r * c₀ := by simp only [r]; ring
  have a1 : 2 * |A| ≤ r := by
    simp only [r]
    rw [le_div_iff₀ cp]
    linarith
  have a2 : r * (T - 2 * c₀) ≤ r * (2 * (c₁ * t)) := mul_le_mul_of_nonneg_left (by linarith) r0
  have a3 : 2 * |A| * T ≤ r * T := mul_le_mul_of_nonneg_right a1 (by linarith)
  have a4 : A * T ≤ |A| * T := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  rw [e2, e1]
  nlinarith
theorem norm_integral_cusp_form_le_exp_neg (d : LatticeDatumChoices E n) (h2 : C.DegreeSupermodularNorthcott) {χ : ℝ → ℝ} (hχ : C.IsCutoffProfile χ) {a : SimpleTraceFormula.ArchimedeanGL₄ E (n + 1) → ℂ} {f : SimpleTraceFormula.GF E (n + 1) → ℂ}
    (ha : SimpleTraceFormula.SmI a) (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (A : ℝ) : ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ φ ∈ SymplecticTransfer.C2 (SimpleTraceFormula.Gam E (n + 1) (Real.log 2)) (SimpleTraceFormula.AdelicUnipotentRadicals E (n + 1)) d.μ d.D,
      ∀ g : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), ‖∫ x, a x.1 * f x.2 * φ (g * x) ∂d.μ‖ ≤ Cc * (eLpNorm φ 2 (d.μ.restrict d.D)).toReal ∧
      ∀ T, 1 ≤ T → C.FT h2 χ T g ≠ 1 →
        ‖∫ x, a x.1 * f x.2 * φ (g * x) ∂d.μ‖ ≤ Cc * (eLpNorm φ 2 (d.μ.restrict d.D)).toReal * Real.exp (-(A * T)) := by
  have lg : SimpleTraceFormula.LG (AutomorphicRepresentationsGL.GA E (Fin (n + 1))) := d.hS.lgA
  have cn : Countable (SimpleTraceFormula.Gam E (n + 1) (Real.log 2)) := d.hS.cnt _
  have hK : UnitaryWhittaker.R.FiniteOrderFactorisation.IsContDiffTestFunction 0 a := ⟨ha.1, let ⟨Φ, hΦ, e⟩ := ha.2; ⟨Φ, hΦ.of_le (by exact_mod_cast le_top), e⟩⟩
  have hcs := (UnitaryWhittaker.R.FiniteOrderFactorisation.isContDiffKernel_tensor hK hf).2.1
  obtain ⟨ω, Ω₁, hω, hΩ₁, H⟩ := decA d.hS (Nat.succ_pos n) (Real.log_pos one_lt_two) d.μ d.D (d.hD d.μ) hcs.isCompact
  obtain ⟨c₀, c₁, c00, c11, P⟩ := pol_le_linear_siegel h2 (N := n + 1) (by omega) hω hΩ₁
  set M : ℕ := ⌈2 * c₁ * |A|⌉₊
  obtain ⟨Cc, C0, hC⟩ := H M a f ha hf subset_rfl
  have c1p : 0 < c₁ := by linarith
  refine ⟨Cc * Real.exp (M * c₀ / c₁), by positivity, fun φ hφ g => ?_⟩
  obtain ⟨γ, hγ, υ, hυ, κ, hκ, τ, t, t0, e, ht, hb⟩ := hC φ hφ g
  set nr := (eLpNorm φ 2 (d.μ.restrict d.D)).toReal
  have nr0 : 0 ≤ nr := ENNReal.toReal_nonneg
  have e1 : 1 ≤ Real.exp (M * c₀ / c₁) := Real.one_le_exp (by positivity)
  have tm : 0 ≤ (M : ℝ) * t := by positivity
  have e2 : Real.exp (-(M * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  constructor
  · calc _ ≤ Cc * nr * Real.exp (-(M * t)) := hb
      _ ≤ Cc * nr * 1 := by gcongr
      _ ≤ Cc * nr * Real.exp (M * c₀ / c₁) := by gcongr
      _ = _ := by ring
  · intro T T1 hF
    have hF' : C.FT h2 χ T (γ * g) ≠ 1 := by rwa [C.FiniteTestFunction₂.truncation_lattice_mul h2 (by omega) χ T hγ]
    have := le_two_mul_of_FT_ne_one h2 hχ (by linarith) (P _ υ κ τ t hυ hκ t0 e ht) hF'
    have e3 := exp_arith (M := M) (c₀ := c₀) (c₁ := c₁) (t := t) (T := T) (A := A) (by positivity) c11 (Nat.le_ceil _) T1 this
    calc _ ≤ Cc * nr * Real.exp (-(M * t)) := hb
      _ ≤ Cc * nr * Real.exp (M * c₀ / c₁ + -(A * T)) := by gcongr
      _ = _ := by rw [Real.exp_add]; ring
end glob
end TwistedTraceFormula.S.CuspFormRapidDecay
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Pointwise
open MeasureTheory Filter NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula.S.CuspFormRapidDecay
open UnitaryTraceFormula UnitaryBaseChange LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N TwistedTraceFormula.S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
section abs
open SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel UnitaryTraceComparison.Tr
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} (hD : IsFundamentalDomain Γ D μ)
include hD in
theorem span_rep {v : (LC (∅ : Set (Subgroup H)) hD).E} (hv : v ∈ Submodule.span ℂ {v | ∃ (φ : H → ℂ)
    (h : φ ∈ C2S Γ μ D ∅), Cuspidal Γ 𝒩 φ ∧ v = jH (cuspidalL2Space_closed_invariant (𝒩 := (∅ : Set (Subgroup H))) hD) ⟨φ, h⟩}) :
    ∃ (φ : H → ℂ) (h : φ ∈ C2S Γ μ D ∅), φ ∈ SymplecticTransfer.C2 Γ 𝒩 μ D ∧
      v = jH (cuspidalL2Space_closed_invariant (𝒩 := (∅ : Set (Subgroup H))) hD) ⟨φ, h⟩ := by
  induction hv using Submodule.span_induction with
  | mem x h =>
    obtain ⟨φ, h1, h2, e⟩ := h
    exact ⟨φ, h1, ⟨h1.1, h1.2.1, h1.2.2.1, h2⟩, e⟩
  | zero => exact ⟨0, (C2S Γ μ D ∅).zero_mem, (C2S Γ μ D 𝒩).zero_mem, (map_zero (jH (cuspidalL2Space_closed_invariant (𝒩 := (∅ : Set (Subgroup H))) hD))).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨φ, h1, h2, e⟩ := hx
    obtain ⟨ψ, k1, k2, f⟩ := hy
    exact ⟨φ + ψ, (C2S Γ μ D ∅).add_mem h1 k1, (C2S Γ μ D 𝒩).add_mem h2 k2, by
      rw [e, f, ← map_add]; rfl⟩
  | smul a x _ hx =>
    obtain ⟨φ, h1, h2, e⟩ := hx
    exact ⟨a • φ, (C2S Γ μ D ∅).smul_mem a h1, (C2S Γ μ D 𝒩).smul_mem a h2, by
      rw [e, ← map_smul]; rfl⟩
theorem bd_cuspA (hf : μ D < ⊤) {h : H → ℂ} (hc : Continuous h) (hs : HasCompactSupport h) {A : Set H} {β : ℝ}
    (Hb : ∀ φ ∈ SymplecticTransfer.C2 Γ 𝒩 μ D, ∀ g ∈ A, ‖∫ x, h x * φ (g * x) ∂μ‖ ≤ β * (eLpNorm φ 2 (μ.restrict D)).toReal)
    {v : (LC (∅ : Set (Subgroup H)) hD).E} (hv : v ∈ (Submodule.span ℂ {v | ∃ (φ : H → ℂ)
    (h : φ ∈ C2S Γ μ D ∅), Cuspidal Γ 𝒩 φ ∧ v = jH (cuspidalL2Space_closed_invariant (𝒩 := (∅ : Set (Subgroup H))) hD) ⟨φ, h⟩}).topologicalClosure) :
    ∀ᵐ x ∂μ.restrict D, x ∈ A → ‖((Op (LC (∅ : Set (Subgroup H)) hD) μ h v).1 : H → ℂ) x‖ ≤ β * ‖v‖ := by
  obtain ⟨u, hu, lim⟩ := mem_closure_iff_seq_limit.1 hv
  refine ae_lim (u := fun k => (Op (LC (∅ : Set (Subgroup H)) hD) μ h (u k)).1) (b := fun k => β * ‖u k‖)
    (((continuous_subtype_val.comp (Op (LC (∅ : Set (Subgroup H)) hD) μ h).continuous).tendsto v).comp lim)
    (tendsto_const_nhds.mul lim.norm) fun k => ?_
  obtain ⟨φ, h1, h2, e⟩ := span_rep hD (hu k)
  have := TwistedTraceFormula.S.CuspFormRapidDecay.op_ae_eq_convolution (𝒩 := (∅ : Set (Subgroup H))) hD hf hc.measurable (hc.integrable_of_hasCompactSupport hs) ⟨φ, h1⟩
  rw [e]
  filter_upwards [this] with x hx hA
  rw [hx, norm_hilbertEmbedding]
  exact Hb φ h2 x hA
end abs
theorem bd_cusp (d : LatticeDatumChoices E n) {h : d.g.H → ℂ} (hc : Continuous h) (hs : HasCompactSupport h) {A : Set d.g.H} {β : ℝ}
    (H : ∀ φ ∈ SymplecticTransfer.C2 d.g.Γ d.g.𝒩 d.g.μ d.g.D, ∀ g ∈ A, ‖∫ x, h x * φ (g * x) ∂d.g.μ‖ ≤
      β * (eLpNorm φ 2 (d.g.μ.restrict d.g.D)).toReal) {v : (L2A d).E} (hv : v ∈ cuspidalL2Submodule d) :
    ∀ᵐ x ∂d.g.μ.restrict d.g.D, x ∈ A → ‖((SimpleTraceFormula.Op (L2A d) d.g.μ h v).1 : d.g.H → ℂ) x‖ ≤ β * ‖v‖ :=
  bd_cuspA d.g.hD d.g.vol hc hs H hv
theorem opBd (d : LatticeDatumChoices E n) (h2 : C.DegreeSupermodularNorthcott) {χ : ℝ → ℝ} (hχ : C.IsCutoffProfile χ) {a : SimpleTraceFormula.ArchimedeanGL₄ E (n + 1) → ℂ} {f : SimpleTraceFormula.GF E (n + 1) → ℂ}
    (ha : SimpleTraceFormula.SmI a) (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (A : ℝ) : ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ v ∈ cuspidalL2Submodule d,
      (∀ᵐ x ∂d.g.μ.restrict d.g.D, ‖((SimpleTraceFormula.Op (L2A d) d.g.μ (fun x : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) => a x.1 * f x.2) v).1 : d.g.H → ℂ) x‖ ≤ Cc * ‖v‖) ∧
      ∀ T, 1 ≤ T → ∀ᵐ x ∂d.g.μ.restrict d.g.D, C.FT h2 χ T (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) ≠ 1 →
        ‖((SimpleTraceFormula.Op (L2A d) d.g.μ (fun x : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) => a x.1 * f x.2) v).1 : d.g.H → ℂ) x‖ ≤ Cc * Real.exp (-(A * T)) * ‖v‖ := by
  have X := norm_integral_cusp_form_le_exp_neg d h2 hχ ha hf A
  obtain ⟨Cc, X⟩ := X
  obtain ⟨C0, H⟩ := X
  have hK : UnitaryWhittaker.R.FiniteOrderFactorisation.IsContDiffTestFunction 0 a := ⟨ha.1, let ⟨Φ, hΦ, e⟩ := ha.2; ⟨Φ, hΦ.of_le (by exact_mod_cast le_top), e⟩⟩
  have hk := UnitaryWhittaker.R.FiniteOrderFactorisation.isContDiffKernel_tensor hK hf
  refine ⟨Cc, C0, fun v hv => ⟨?_, fun T T1 => ?_⟩⟩
  · have := bd_cusp d hk.1 hk.2.1 (A := Set.univ) (β := Cc) (fun φ hφ g _ => (H φ hφ g).1) hv
    filter_upwards [this] with x hx using hx (Set.mem_univ _)
  · exact bd_cusp d hk.1 hk.2.1 (A := {x | C.FT h2 χ T (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) ≠ 1}) (β := Cc * Real.exp (-(A * T)))
      (fun φ hφ g hg => by
        have := (H φ hφ g).2 T T1 hg
        refine this.trans_eq ?_
        ring) hv
end TwistedTraceFormula.S.CuspFormRapidDecay
end
end
