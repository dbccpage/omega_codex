import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.TestFunctions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RadialAverage
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.QuotientComparison
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.SmoothedCuspFormUniformBound
open LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField SymplecticTransfer WhittakerFunctionals EisensteinContinuation.K
open LocalHarmonicAnalysis.Red hiding aT
open LocalHarmonicAnalysis.CuspFormDecay hiding pI continuous_archimedeanEntries matL dL
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL ι (R × B)} {Γ : Subgroup H}
theorem l2locU {μ : Measure H} [μ.IsHaarMeasure] {Γ : Subgroup H} [Countable Γ] {D : Set H} (hD : IsFundamentalDomain Γ D μ) {ht : H → ℝ}
    (h1 : ∀ g, 1 ≤ ht g) {Ω : Set H} (hΩ : IsCompact Ω) {C r : ℝ}
    (h : ∀ g x, {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.Finite ∧ ({γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.ncard : ℝ) ≤ C * ht g ^ r) :
    ∃ C r : ℝ, ∀ φ : H → ℂ, Continuous φ → (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) → ∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ ≤ 1 →
      ∀ g, ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ∂μ ≤ ENNReal.ofReal (C * ht g ^ r) := by
  refine ⟨(μ Ω).toReal + |C|, |r|, fun φ hc hf hI g => ?_⟩
  have hm : Measurable fun x => ‖φ x‖ₑ ^ 2 := hc.measurable.enorm.pow_const 2
  have fin : ∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hI
  have hS : MeasurableSet ((g⁻¹ * ·) ⁻¹' Ω) := hΩ.measurableSet.preimage (measurable_const_mul _)
  have k : ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (C * ht g ^ r) * ∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ := by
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
      rw [← (h g x).1.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (h g x).2
    · exact fun γ => ((hm.indicator hS).comp (measurable_const_mul γ.1)).aemeasurable
  have p1 : 1 ≤ ht g ^ |r| := Real.one_le_rpow (h1 g) (abs_nonneg _)
  calc _ ≤ ∫⁻ x in Ω, 1 + ‖φ (g * x)‖ₑ ^ 2 ∂μ := lintegral_mono fun x => by
        rcases le_total ‖φ (g * x)‖ₑ 1 with a | a
        exacts [a.trans le_self_add, (le_self_pow₀ a two_ne_zero).trans le_add_self]
    _ = μ Ω + ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ^ 2 ∂μ := by rw [lintegral_add_left measurable_const]; simp
    _ ≤ ENNReal.ofReal ((μ Ω).toReal * ht g ^ |r|) + ENNReal.ofReal (|C| * ht g ^ |r|) * 1 := by
      refine add_le_add ?_ (k.trans (mul_le_mul' (ofReal_mono (h1 g)) hI))
      exact (ENNReal.ofReal_toReal hΩ.measure_lt_top.ne).symm.le.trans
        (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right ENNReal.toReal_nonneg p1))
    _ = _ := by
      rw [mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
theorem uniform_bound_of_kernel_test_function (P : KD D ι) [Countable Γ] (μ : Measure H) [μ.IsHaarMeasure] {S : Set H}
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
    {a : H → ℂ} (ka : Ker (ι → ι → R) (pF.comp j).ker (fun g => dL (j g)) a)
    (aw : ∀ᶠ w in 𝓝 (1 : GL ι (R × B)), pI w = 1 → ∀ y z, j y = w → a (y⁻¹ * z) = a z) [hι : Nonempty ι] :
    ∃ C, ∀ φ ∈ C2 Γ 𝒩 μ S, ∫⁻ x in S, ‖φ x‖ₑ ^ 2 ∂μ ≤ 1 → ∀ g, ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g‖ ≤ C := by
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨ω, E, c, r, hω, hE, hU, h4⟩ := sieg
  have hΩ := (hE.image continuous_dU).mul P.cpt
  set Ω := dU '' E * (P.K : Set (GL ι (R × B)))
  obtain ⟨K2, hK2, Hc⟩ := core (μ := μ) ka (MonoidHom.id H) continuous_id
  obtain ⟨N, B1, p, B10, N1, Nc, hB1⟩ := count hK2 hω hΩ
  obtain ⟨C, ρ, hC⟩ := l2locU hS N1 hK2 Nc
  set n := Fintype.card ι
  set D' := |r| + n * (2 * n * |c|)
  obtain ⟨J, hJ⟩ := exists_nat_ge (((n * p : ℕ) : ℝ) * (|ρ| + (0 : ℕ)))
  obtain ⟨b, b0, Hc⟩ := Hc J
  have Hg := fun φ (hφ : φ ∈ C2 Γ 𝒩 μ S) (h1 : ∫⁻ x in S, ‖φ x‖ₑ ^ 2 ∂μ ≤ 1) g => Hc φ hφ.1 g _
    (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg (zero_le_one.trans (N1 g)) _))
    ((hC φ hφ.1 hφ.2.1 h1 g).trans (ofReal_mono (N1 _)))
  have key : ∀ c0 : ι, (∃ b, c0 < b) → ∃ B', ∀ φ ∈ C2 Γ 𝒩 μ S, ∫⁻ x in S, ‖φ x‖ₑ ^ 2 ∂μ ≤ 1 → ∀ g : H, ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ τ s, j g = υ * aT τ * k →
      0 ≤ s → (∀ i, |τ i| ≤ D' + n * s) → (∀ a b, a ≤ c0 → c0 < b → s ≤ τ a - τ b) →
      ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g‖ * N g ^ 0 ≤ B' := fun c0 hc0 => by
    have : LocallyCompactSpace (ComapUnipotentRadical j c0) := locallyCompactSpace_closed_subgroup ((isClosed_unipotentRadicalGL _).preimage emb.continuous)
    obtain ⟨ν, E', q⟩ := isQ c0
    obtain ⟨K, hK, hEK⟩ := q.2.2.2
    obtain ⟨T, hT, hTN, hred⟩ := reduce D c0 (hK.image (emb.continuous.comp continuous_subtype_val))
      (by rintro _ ⟨u, -, rfl⟩; exact mem_unipotentRadicalGL.1 u.2) (conj_unif' hω (conj_unif' hΩ aw))
    obtain ⟨R0, hR0⟩ := (hω.prod (hT.union hT.inv)).exists_bound_of_continuousOn
      (f := fun p => matL (p.1⁻¹ * p.2 * p.1)) (continuous_archimedeanMatrix₂.comp (by fun_prop)).continuousOn
    obtain ⟨R1, hR1⟩ := (hΩ.union hΩ.inv).exists_bound_of_continuousOn continuous_archimedeanMatrix₂.continuousOn
    set c3 : ℝ := n * (n * (|R1| * |R0|) * |R1|) with hc3
    refine ⟨_, fun φ hφ h1 g υ hυ k hk τ s eg s0 hH hs => arith (t := 1) (a := Real.exp s) (r := |ρ|) (C := |C|) (c3 := c3) (c := n * p)
      (J := J + 1) (B1 := B1 * Real.exp D' ^ p) one_pos (Real.one_le_exp s0) (N1 _) ?_ b0 (by positivity)
      (abs_nonneg _) (abs_nonneg _) (by push_cast at hJ ⊢; linarith) ((Hg φ hφ h1 g).2 Γ (ComapUnipotentRadical j c0) ν E' {Y | j Y.1 ∈ T} (c3 / Real.exp s) q
        (by positivity) hφ.2.1 (hφ.2.2.2 _ (h𝒩 c0 hc0) ν E' q) (fun Y hY => ⟨?_, ?_⟩) fun u hu => ?_)⟩
    · refine (hB1 g υ hυ k hk τ _ (by positivity) hH eg).trans_eq ?_
      rw [Real.exp_add, Real.exp_nat_mul, mul_pow, ← pow_mul, mul_assoc]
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
      refine ⟨⟨y1, by rw [Subgroup.mem_comap, e1]; exact mem_unipotentRadicalGL.2 h1⟩, y1Γ, yY, by rwa [mem_setOf_eq, eY], yw,
        fun Y' hY' => Subtype.ext (emb.injective ?_), fun z => ?_, Subtype.ext (emb.injective ?_)⟩
      · simp only [Subgroup.coe_mul, map_mul, eY, ew]; exact fin_comm (hTN _ hY').2 h5
      · have h7 : pI (υ⁻¹ * w * υ) = 1 := by simp [h5]
        refine h3 υ hυ k hk (by simp [h5]) _ z ?_
        simp only [MonoidHom.id_apply, map_inv, map_mul, ew]
        rw [show (j g)⁻¹ * w * j g = k⁻¹ * ((aT τ)⁻¹ * ((υ⁻¹ * w * υ) * aT τ)) * k by rw [eg]; group,
          fin_comm (aT_F τ) h7, inv_mul_cancel_left]
      · simp only [Subgroup.coe_mul, map_mul, e1, eY, ew]; exact h6
  choose! B' hB' using key
  obtain ⟨B2, h2⟩ := (Set.finite_range B').bddAbove
  refine ⟨max B2 (b * 1 ^ 0 * |C| * (B1 * Real.exp D' ^ p) ^ (|ρ| + (0 : ℕ)) *
    (1 : ℝ) ^ (((0 : ℕ) : ℝ) * (|ρ| + (0 : ℕ)) - (0 : ℕ))), fun φ hφ h1 g => ?_⟩
  obtain ⟨γ, hγ, υ, hυ, τ, d, hd, k, hk, ht, hr, e1⟩ := h4 g
  have eφ : LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g = LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ (γ * g) := by
    simp only [LocalHarmonicAnalysis.CuspFormDecay.cv, mul_assoc, hφ.2.1 γ hγ]
  have kΩ : dU d * k ∈ Ω := ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
  rw [eφ, ← mul_one ‖_‖, ← pow_zero (N (γ * g))]
  rcases comb (monoEquivOfFin ι rfl) (abs_nonneg c) (abs_nonneg r)
    (fun a b h => (neg_le_neg (le_abs_self c)).trans (ht a b h.le)) (hr.trans (le_abs_self r))
    with h | ⟨c0, hc0, s, s0, h3, h4⟩
  · exact le_max_of_le_right (arith (t := 1) (a := 1) (c3 := 1) (c := 0) (J := 0) (B1 := B1 * Real.exp D' ^ p)
      one_pos le_rfl (N1 _) (by rw [pow_zero, mul_one]; exact hB1 _ υ hυ _ kΩ τ _ (by positivity) h e1) b0 zero_le_one
      (abs_nonneg C) (abs_nonneg ρ) (by simp) (by simpa using (Hg φ hφ h1 (γ * g)).1))
  · exact le_max_of_le_left ((hB' c0 hc0 φ hφ h1 _ υ hυ _ kΩ τ s e1 s0 h3 h4).trans (h2 ⟨c0, rfl⟩))
end DedekindConjecture.SmoothedCuspFormUniformBound
end
end
section
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.SmoothedCuspFormUniformBound
open SimpleTraceFormula (SmI IsLocallyConstantCompactSupport₂ Gam AdelicUnipotentRadicals)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem smoothed_cusp_form_uniform_bound {c : ℝ} {μ : Measure (G K n)} {D} (s : IsHaarFundamentalDomainSetting c μ D) {a : ArchimedeanGL₃ K n → ℂ} {f : GF K n → ℂ} (ha : SmI a)
    (hf : IsLocallyConstantCompactSupport₂ f) : ∃ C, ∀ φ ∈ SymplecticTransfer.C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D, ∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ ≤ 1 →
      ∀ g, ‖∫ x, a x.1 * f x.2 * φ (g * x) ∂μ‖ ≤ C := by
  obtain ⟨hn, hc, hμ, hD⟩ := s
  have s := SimpleTraceFormula.soft K n
  haveI := s.lgF
  haveI := s.lgA
  haveI := s.cnt c
  haveI := s.uhA μ hμ
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin n) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  have hmem : ∀ γ ∈ Gam K n c, ∃ (η : GL (Fin n) K) (m : ℤ), γ = AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ η * AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI c) ^ m :=
    fun γ h => let ⟨p, hp, _⟩ := (s.mem hn c hc γ).1 h; ⟨p.1, p.2, hp⟩
  have g1 := SimpleTraceFormula.CuspFormSmoothing.exists_siegel_decomposition_adelic hn χ P hc
  have g3 := fun c0 (_ : LocallyCompactSpace (LocalHarmonicAnalysis.FlathNumberField.ComapUnipotentRadical (LocalHarmonicAnalysis.FlathNumberField.jG (K := K) (ι := Fin n)) c0)) =>
    SimpleTraceFormula.CuspFormSmoothing.exists_quotientMeasure_unipotent (Γ := Gam K n c) LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG (s.disc hn c hc) (SimpleTraceFormula.CuspFormSmoothing.exists_mem_lattice_eq_rational χ c) c0
  have g4 := SimpleTraceFormula.CuspFormSmoothing.kernel_smooth_testFunction_adelic (s.smoothInverse a ha).1 ha hf
  have g5 := SimpleTraceFormula.CuspFormSmoothing.awA (A := a) s.tdF hf
  have g2 : ∀ {Ω : Set (AutomorphicRepresentationsGL.GA K (Fin n))}, IsCompact Ω → ∀ {ω Y : Set (GL (Fin n) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K))},
      IsCompact ω → IsCompact Y → _ := fun {_} hΩ {_ _} hω hY => SimpleTraceFormula.CuspFormSmoothing.countA hn χ hc hmem hΩ hω hY
  obtain ⟨C, hC⟩ := uniform_bound_of_kernel_test_function (D := LocalHarmonicAnalysis.FlathNumberField.adK χ) (j := LocalHarmonicAnalysis.FlathNumberField.jG (K := K) (ι := Fin n)) P μ hD
    (fun c0 hc0 => SimpleTraceFormula.CuspFormSmoothing.nh_jG_of_exists_lt c0 hc0) LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG g1 g2 (fun c0 _ => g3 c0 inferInstance) SimpleTraceFormula.CuspFormSmoothing.mkA
    (SimpleTraceFormula.CuspFormSmoothing.exists_mem_lattice_eq_rational χ c) g4 g5
  exact ⟨C, fun φ hφ h1 g => hC φ hφ h1 g⟩
set_option synthInstance.maxHeartbeats 400000 in
theorem smoothed_cusp_form_bound_linear_L2 {c : ℝ} {μ : Measure (G K n)} {D} (s : IsHaarFundamentalDomainSetting c μ D) {a : ArchimedeanGL₃ K n → ℂ} {f : GF K n → ℂ} (ha : SmI a)
    (hf : IsLocallyConstantCompactSupport₂ f) : ∃ C, 0 ≤ C ∧ ∀ φ ∈ SymplecticTransfer.C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D,
      ∀ g, ‖∫ x, a x.1 * f x.2 * φ (g * x) ∂μ‖ ≤ C * n2 μ D φ := by
  obtain ⟨C, hC⟩ := smoothed_cusp_form_uniform_bound s ha hf
  obtain ⟨hn, hc, hμ, hD⟩ := s
  have S := SimpleTraceFormula.soft K n
  haveI := S.lgA
  haveI := S.cnt c
  haveI := S.uhA μ hμ
  refine ⟨max C 0, le_max_right _ _, fun φ hφ g => ?_⟩
  have fin : eLpNorm φ 2 (μ.restrict D) ≠ ⊤ := MemLp.eLpNorm_ne_top hφ.2.2.1
  by_cases t0 : n2 μ D φ = 0
  · have e0 : eLpNorm φ 2 (μ.restrict D) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 t0 with h | h
      exacts [h, absurd h fin]
    have ae : φ =ᵐ[μ.restrict D] (0 : G K n → ℂ) :=
      (eLpNorm_eq_zero_iff (by norm_num)).1 e0
    have z : φ = 0 := SimpleTraceFormula.SimpleTraceFormulaKernel.eq_of_ae hD hφ.1 continuous_const hφ.2.1 (fun _ _ _ => rfl) ae
    subst z
    simp only [Pi.zero_apply, mul_zero, integral_zero, norm_zero]
    exact mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg
  · have tp : 0 < n2 μ D φ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm t0)
    set t := n2 μ D φ with ht
    have mem : ((t⁻¹ : ℝ) : ℂ) • φ ∈ SymplecticTransfer.C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D :=
      (LocalHarmonicAnalysis.C2S (Gam K n c) μ D (AdelicUnipotentRadicals K n)).smul_mem _ hφ
    have n1 : ∫⁻ x in D, ‖(((t⁻¹ : ℝ) : ℂ) • φ) x‖ₑ ^ 2 ∂μ ≤ 1 := by
      rw [← SymplecticTransfer.WhittakerL2Bounds.eLpNorm_two_sq₂ _ (MemLp.aestronglyMeasurable mem.2.2.1), eLpNorm_const_smul]
      have : eLpNorm φ 2 (μ.restrict D) = ENNReal.ofReal t := by rw [ht, n2, ENNReal.ofReal_toReal fin]
      rw [this, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos tp,
        ← ENNReal.ofReal_mul (inv_nonneg.2 tp.le), inv_mul_cancel₀ tp.ne', ENNReal.ofReal_one, one_pow]
    have := hC _ mem n1 g
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have e : ∫ x, a x.1 * f x.2 * (((t⁻¹ : ℝ) : ℂ) * φ (g * x)) ∂μ =
        ((t⁻¹ : ℝ) : ℂ) * ∫ x, a x.1 * f x.2 * φ (g * x) ∂μ := by
      rw [← integral_const_mul]; congr 1; funext x; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos tp] at this
    rw [mul_comm]
    calc _ = t * (t⁻¹ * ‖∫ x, a x.1 * f x.2 * φ (g * x) ∂μ‖) := by field_simp
      _ ≤ t * max C 0 := mul_le_mul_of_nonneg_left (this.trans (le_max_left _ _)) tp.le
end DedekindConjecture.SmoothedCuspFormUniformBound
end
end
section
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.SmoothedCuspFormUniformBound
open AutomorphicRepresentationsGL RankinSelbergTheory RankinSelbergTheory.A1 RankinSelbergTheory.S1
open SimpleTraceFormula (SmI IsLocallyConstantCompactSupport₂ Gam AdelicUnipotentRadicals)
section abs
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
  {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
theorem iteratedFDeriv_convolution_of_compact_support [T2Space Y] {a : A → ℂ} (ha : ContDiff ℝ ∞ a) {r : Y → A} (hr : Continuous r) {f : Y → ℂ}
    (hf : Continuous f) {s0 S : Set A} (so : IsOpen s0) (s1 : (1 : A) ∈ s0) (hS : IsCompact S) (s0S : s0 ⊆ S)
    (Su : ∀ M ∈ S, IsUnit M) {Kc : Set Y} (hK : IsCompact Kc)
    (hz : ∀ y ∉ Kc, ∀ M ∈ s0, a (Ring.inverse M * r y) * f y = 0) :
    ContDiffAt ℝ ∞ (fun M => ∫ y, a (Ring.inverse M * r y) * f y ∂ν) 1 ∧ ∀ i,
      Integrable (fun y => f y • iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * r y)) 1) ν ∧
      iteratedFDeriv ℝ i (fun M => ∫ y, a (Ring.inverse M * r y) * f y ∂ν) 1 =
        ∫ y, f y • iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * r y)) 1 ∂ν := by
  let F : Y → A → ℂ := fun y M => a (Ring.inverse M * r y) * f y
  have eqF : ∀ y, F y = f y • fun M => a (Ring.inverse M * r y) := fun y => funext fun M => by
    simp [F, smul_eq_mul, mul_comm]
  have dF : ∀ y, ContDiffOn ℝ ∞ (F y) s0 := fun y M hM =>
    ((contDiffAt_comp_inverse_mul ha (r y) (Su M (s0S hM))).mul contDiffAt_const).contDiffWithinAt
  have m : ∀ M ∈ s0, AEStronglyMeasurable (F · M) ν := fun M _ =>
    ((ha.continuous.comp (continuous_const.mul hr)).mul hf).aestronglyMeasurable
  have b : ∀ i, ∃ b, Integrable b ν ∧ ∀ y, ∀ M ∈ s0, ‖iteratedFDeriv ℝ i (F y) M‖ ≤ b y := fun i => by
    have co : ContinuousOn (iteratedFDeriv ℝ i (ψa a)) ({M : A | IsUnit M} ×ˢ univ) := fun p hp =>
      (RankinSelbergTheory.A1.contDiffAt_iteratedFDeriv_smooth (RankinSelbergTheory.A1.at_of (Units.isOpen.prod isOpen_univ) (contDiffOn_units_prod_univ ha) hp) i).continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := (hS.prod (hK.image hr)).exists_bound_of_continuousOn
      (co.mono fun p hp => ⟨Su _ hp.1, trivial⟩)
    refine ⟨Kc.indicator fun y => ‖f y‖ * C, ((hf.norm.mul continuous_const).continuousOn.integrableOn_compact hK).integrable_indicator
      hK.measurableSet, fun y M hM => ?_⟩
    by_cases hy : y ∈ Kc
    · rw [eqF, iteratedFDeriv_const_smul_apply ((contDiffAt_comp_inverse_mul ha (r y) (Su M (s0S hM))).of_le (RankinSelbergTheory.A1.le_inf i)), norm_smul,
        indicator_of_mem hy]
      exact mul_le_mul_of_nonneg_left ((norm_part ha (Su M (s0S hM)) i).trans (hC _ ⟨s0S hM, mem_image_of_mem r hy⟩))
        (norm_nonneg _)
    · have e : F y =ᶠ[𝓝 M] fun _ => 0 := mem_of_superset (so.mem_nhds hM) fun M' hM' => hz y hy M' hM'
      rw [(e.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero, indicator_of_notMem hy]; simp
  have H := RankinSelbergTheory.A1.smooth_int so dF m b
  have e3 : ∀ i y, iteratedFDeriv ℝ i (F y) 1 = f y • iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * r y)) 1 :=
    fun i y => by rw [eqF, iteratedFDeriv_const_smul_apply ((contDiffAt_comp_inverse_mul ha (r y) isUnit_one).of_le (RankinSelbergTheory.A1.le_inf i))]
  refine ⟨RankinSelbergTheory.A1.at_of so H.1 s1, fun i => ⟨(H.2 i 1 s1).1.congr (.of_forall fun y => e3 i y), ?_⟩⟩
  rw [(H.2 i 1 s1).2]
  exact integral_congr_ae (.of_forall fun y => e3 i y)
end abs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def toE : ArchimedeanMatrixAlgebra₂ K n →ₗ[ℝ] (RP K → Fin n → Fin n → ℝ) × (CP K → Fin n → Fin n → ℂ) where
  toFun M := (fun w i j => M.1 w i j, fun w i j => M.2 w i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def ofE : ((RP K → Fin n → Fin n → ℝ) × (CP K → Fin n → Fin n → ℂ)) →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K n where
  toFun p := (fun w => Matrix.of (p.1 w), fun w => Matrix.of (p.2 w))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem test_of {υ : ArchimedeanGL₃ K n → ℂ} (h : SmI υ) : ∃ a : ArchimedeanMatrixAlgebra₂ K n → ℂ, (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a ∧ ∀ x, υ x = a (rI x) := by
  obtain ⟨hc, Φ, hΦ, e⟩ := h
  refine ⟨fun M => Φ (toE M), ⟨hΦ.comp (LinearMap.toContinuousLinearMap (toE (K := K) (n := n))).contDiff, ?_⟩, e⟩
  have : (fun x : ArchimedeanGL₃ K n => Φ (toE (rI x))) = υ := funext fun x => (e x).symm
  show HasCompactSupport fun x : ArchimedeanGL₃ K n => Φ (toE (rI x))
  rw [this]; exact hc
theorem smI_comp_rI_of_contDiff {b : ArchimedeanMatrixAlgebra₂ K n → ℂ} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport fun x : ArchimedeanGL₃ K n => b (rI x)) :
    SmI fun x : ArchimedeanGL₃ K n => b (rI x) :=
  ⟨hc, fun p => b (ofE p), hb.comp (LinearMap.toContinuousLinearMap (ofE (K := K) (n := n))).contDiff, fun g => rfl⟩
variable {μ : Measure (G K n)} [μ.IsMulLeftInvariant] {υ : ArchimedeanGL₃ K n → ℂ} {u : GF K n → ℂ} {a : ArchimedeanMatrixAlgebra₂ K n → ℂ}
theorem rightConvolution_eventuallyEq_integral (e : ∀ x, υ x = a (rI x)) (φ : G K n → ℂ) (g : G K n) : lc (RightConvolution₄ μ (tf υ u) φ) g =ᶠ[𝓝 1]
    fun M => ∫ y : G K n, a (Ring.inverse M * rI y.1) * (u y.2 * φ (g * y)) ∂μ := by
  refine mem_of_superset (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation) fun M hM => ?_
  obtain ⟨h, rfl⟩ := hM
  show lc _ g (rI h) = _
  rw [localChart_matrixRealisation]
  show ∫ x, tf υ u x * φ (g * (h, 1) * x) ∂μ = ∫ y : G K n, a (Ring.inverse (rI h) * rI y.1) * (u y.2 * φ (g * y)) ∂μ
  rw [inverse_matrixRealisation]
  rw [← integral_mul_left_eq_self (fun x => tf υ u x * φ (g * (h, 1) * x)) (((h, 1) : G K n)⁻¹)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e1 : (((h, 1) : G K n)⁻¹ * x).1 = h⁻¹ * x.1 := rfl
  have e2 : (((h, 1) : G K n)⁻¹ * x).2 = x.2 := by
    show (1 : GF K n)⁻¹ * x.2 = _
    simp
  have e3 : g * (h, 1) * (((h, 1) : G K n)⁻¹ * x) = g * x := by
    rw [mul_assoc, mul_inv_cancel_left]
  simp only [tf]
  rw [e1, e2, e3, e, map_mul]; ring
end DedekindConjecture.SmoothedCuspFormUniformBound
end
end
section
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.SmoothedCuspFormUniformBound
open AutomorphicRepresentationsGL RankinSelbergTheory RankinSelbergTheory.A1 RankinSelbergTheory.S1
open SimpleTraceFormula (SmI IsLocallyConstantCompactSupport₂ Gam AdelicUnipotentRadicals)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ} {μ : Measure (G K n)} {D : Set (G K n)}
  {υ : ArchimedeanGL₃ K n → ℂ} {u : GF K n → ℂ} {a : ArchimedeanMatrixAlgebra₂ K n → ℂ}
theorem iteratedFDeriv_rightConvolution_integral (s : IsHaarFundamentalDomainSetting c μ D) (ta : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) (hu : IsLocallyConstantCompactSupport₂ u) {φ : G K n → ℂ}
    (hφ : Continuous φ) (g : G K n) :
    ContDiffAt ℝ ∞ (fun M => ∫ y : G K n, a (Ring.inverse M * rI y.1) * (u y.2 * φ (g * y)) ∂μ) 1 ∧ ∀ i,
      Integrable (fun y : G K n => (u y.2 * φ (g * y)) • iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * rI y.1)) 1) μ ∧
      iteratedFDeriv ℝ i (fun M => ∫ y : G K n, a (Ring.inverse M * rI y.1) * (u y.2 * φ (g * y)) ∂μ) 1 =
        ∫ y : G K n, (u y.2 * φ (g * y)) • iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * rI y.1)) 1 ∂μ := by
  obtain ⟨s0, S, Kc, so, s1, hS, s0S, Su, hK, hz⟩ := exists_smoothing_neighbourhood ta
  have S' := SimpleTraceFormula.soft K n
  haveI := S'.lgA
  haveI := s.2.2.1
  have : T2Space (G K n) := inferInstance
  refine iteratedFDeriv_convolution_of_compact_support (ν := μ) (Kc := Kc ×ˢ tsupport u) ta.1 (isEmbedding_rI.continuous.comp continuous_fst)
    ((hu.1.continuous.comp continuous_snd).mul (hφ.comp (continuous_const.mul continuous_id))) so s1 hS s0S Su
    (hK.prod hu.2.isCompact) fun y hy M hM => ?_
  by_cases h1 : y.1 ∈ Kc
  · have h2 : y.2 ∉ tsupport u := fun h2 => hy ⟨h1, h2⟩
    simp [image_eq_zero_of_notMem_tsupport h2]
  · simp [hz _ h1 M hM]
theorem norm_iteratedFDeriv_Rf_le (s : IsHaarFundamentalDomainSetting c μ D) (hυ : SmI υ) (hu : IsLocallyConstantCompactSupport₂ u) (i : ℕ) : ∃ B, 0 ≤ B ∧
    ∀ φ ∈ SymplecticTransfer.C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D, ∀ g, ‖iteratedFDeriv ℝ i (lc (RightConvolution₄ μ (tf υ u) φ) g) 1‖ ≤ B * n2 μ D φ := by
  obtain ⟨a, ta, e⟩ := test_of hυ
  haveI := s.2.2.1
  obtain ⟨s0, S, Kc, so, s1, hS, s0S, Su, hK, hz⟩ := exists_smoothing_neighbourhood ta
  obtain ⟨d, ee, Cm, Cm0, hml⟩ := multilinear_norm_le_of_basis_bound (V := ArchimedeanMatrixAlgebra₂ K n) i
  let bτ : (Fin i → Fin d) → ArchimedeanMatrixAlgebra₂ K n → ℂ := fun τ R => iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * R)) 1 (ee τ)
  have tb : ∀ τ, SmI (fun x : ArchimedeanGL₃ K n => bτ τ (rI x)) := fun τ => by
    refine smI_comp_rI_of_contDiff ?_ (HasCompactSupport.intro hK fun y hy => ?_)
    · have hm := (RankinSelbergTheory.A1.mixed (G := ψa a) (O := univ) Units.isOpen isOpen_univ (contDiffOn_units_prod_univ ta.1) isUnit_one i).1
      have gen : ∀ {V : Type} {_ : NormedAddCommGroup V} {_ : NormedSpace ℝ V} {k : WithTop ℕ∞} (m : Fin i → V)
          {F : V → ContinuousMultilinearMap ℝ (fun _ : Fin i => V) ℂ}, ContDiff ℝ k F → ContDiff ℝ k fun x => F x m :=
        fun m _ h => (ContinuousMultilinearMap.apply ℝ _ ℂ m).contDiff.comp h
      have h2 := gen (ee τ) (contDiffOn_univ.1 hm)
      exact h2
    · show iteratedFDeriv ℝ i (fun M => a (Ring.inverse M * rI y)) 1 (ee τ) = 0
      have : (fun M => a (Ring.inverse M * rI y)) =ᶠ[𝓝 1] fun _ => 0 :=
        mem_of_superset (so.mem_nhds s1) fun M hM => hz y hy M hM
      rw [(this.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero]; rfl
  choose C C0 hC using fun τ => SmoothedCuspFormUniformBound.smoothed_cusp_form_bound_linear_L2 s (tb τ) hu
  have n0 : ∀ φ, 0 ≤ n2 μ D φ := fun φ => ENNReal.toReal_nonneg
  refine ⟨Cm * ∑ τ, C τ, mul_nonneg Cm0 (Finset.sum_nonneg fun _ _ => C0 _), fun φ hφ g => ?_⟩
  have H := (iteratedFDeriv_rightConvolution_integral s ta hu hφ.1 g).2 i
  rw [((rightConvolution_eventuallyEq_integral e φ g).iteratedFDeriv ℝ i).eq_of_nhds, H.2, mul_assoc]
  refine hml _ _ (mul_nonneg (Finset.sum_nonneg fun _ _ => C0 _) (n0 φ)) fun τ => ?_
  rw [ContinuousMultilinearMap.integral_apply H.1]
  refine le_trans (le_of_eq ?_) ((hC τ φ hφ g).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun _ _ => C0 _) (Finset.mem_univ τ)) (n0 φ)))
  congr 1; refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul, bτ]; ring
theorem exists_sem_Rf_bound (s : IsHaarFundamentalDomainSetting c μ D) (hυ : SmI υ) (hu : IsLocallyConstantCompactSupport₂ u) (k : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ φ ∈ SymplecticTransfer.C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D, RightDerivativesBounded₂ k (C * n2 μ D φ) (RightConvolution₄ μ (tf υ u) φ) := by
  choose B B0 hB using norm_iteratedFDeriv_Rf_le s hυ hu
  exact ⟨∑ i ∈ Finset.range (k + 1), B i, Finset.sum_nonneg fun _ _ => B0 _, fun φ hφ i hi g =>
    (hB i φ hφ g).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := B) (fun _ _ => B0 _)
      (Finset.mem_range.2 (by omega))) ENNReal.toReal_nonneg)⟩
theorem smooth_rightConvolution (s : IsHaarFundamentalDomainSetting c μ D) (hυ : SmI υ) (hu : IsLocallyConstantCompactSupport₂ u) {φ : G K n → ℂ} (hφ : Continuous φ) :
    Sm (RightConvolution₄ μ (tf υ u) φ) := by
  obtain ⟨a, ta, e⟩ := test_of hυ
  haveI := s.2.2.1
  exact smoothFunction_of_contDiffAt_one fun g => (iteratedFDeriv_rightConvolution_integral s ta hu hφ g).1.congr_of_eventuallyEq (rightConvolution_eventuallyEq_integral e φ g)
theorem fixed_rightConvolution_of_biInvariant [μ.IsMulLeftInvariant] {U : Subgroup (GF K n)} (hU : SimpleTraceFormula.BiInv U u) (φ : G K n → ℂ) :
    Fix U (RightConvolution₄ μ (tf υ u) φ) := fun v hv g => by
  show ∫ x, tf υ u x * φ (g * (1, v) * x) ∂μ = ∫ x, tf υ u x * φ (g * x) ∂μ
  rw [← integral_mul_left_eq_self (fun x => tf υ u x * φ (g * (1, v) * x)) (((1, v) : G K n)⁻¹)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e1 : (((1, v) : G K n)⁻¹ * x).1 = x.1 := by
    show (1 : ArchimedeanGL₃ K n)⁻¹ * x.1 = _
    simp
  have e2 : (((1, v) : G K n)⁻¹ * x).2 = v⁻¹ * x.2 := rfl
  have e3 : g * (1, v) * (((1, v) : G K n)⁻¹ * x) = g * x := by
    rw [mul_assoc, mul_inv_cancel_left]
  simp only [tf]
  rw [e1, e2, e3, (hU _ (inv_mem hv) x.2).1]
end DedekindConjecture.SmoothedCuspFormUniformBound
end
end
section
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.SmoothedCuspFormUniformBound
open AutomorphicRepresentationsGL RankinSelbergTheory
open SimpleTraceFormula (SmI IsLocallyConstantCompactSupport₂ Gam AdelicUnipotentRadicals)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ}
theorem cuspidal_restriction_of_cuspidal [NeZero n] (S : SimpleTraceFormula.Soft K n) (hc : 0 < c) {ψ : G K n → ℂ} (a : SymplecticTransfer.Cuspidal (Gam K n c) (AdelicUnipotentRadicals K n) ψ) :
    SymplecticTransfer.Cuspidal (Γ1 K _) (AutomorphicRepresentationsGL.𝒩 K _) (res1 ψ) := by
  rintro _ ⟨i, hi, rfl⟩ ν E q g
  obtain ⟨ν', E', q', e⟩ := SimpleTraceFormula.CuspidalSpectrum.exists_quotientMeasure_transport (Γ' := Gam K n c) (SimpleTraceFormula.CuspidalSpectrum.eU _).symm
    (fun u => (SimpleTraceFormula.CuspidalSpectrum.rad_gam S hc u.2).symm) q
  exact (e fun u => ψ (u.1 * g.1)).symm.trans (a _ ⟨i, hi, rfl⟩ _ _ q' g.1)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem of_c2 {μ : Measure (G K n)} {D : Set (G K n)} (hn : 0 < n) (hc : 0 < c) {φ : G K n → ℂ}
    (hφ : φ ∈ SymplecticTransfer.C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D) : Cu φ := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have S := SimpleTraceFormula.soft K n
  refine ⟨⟨hφ.1, fun γ g => hφ.2.1 _ (SimpleTraceFormula.CuspFormSmoothing.rat_gam c γ) g⟩, fun h => ?_⟩
  have cu : SymplecticTransfer.Cuspidal (Gam K n c) (AdelicUnipotentRadicals K n) (SymplecticTransfer.rt h φ) := fun U hU ν E q g => by
    have := hφ.2.2.2 U hU ν E q (g * h)
    simpa only [SymplecticTransfer.rt, mul_assoc] using this
  have cr : Continuous (res1 (SymplecticTransfer.rt h φ)) :=
    (hφ.1.comp (continuous_id.mul continuous_const)).comp continuous_subtype_val
  refine LocalHarmonicAnalysis.StrongMultiplicityOne₂.cuspidal_of_mem_cuspidal_L2 (μ := 0) (D := ∅) ⟨cr, fun γ b g => ?_, by simp, cuspidal_restriction_of_cuspidal S hc cu⟩
  show φ ((γ * g).1 * h) = φ (g.1 * h)
  rw [Subgroup.coe_mul, mul_assoc]
  exact hφ.2.1 _ (Subgroup.mem_sup_left b) _
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem cuspidal_integral_mul_translate (μ : Measure (G K n)) [μ.IsHaarMeasure] {φ : G K n → ℂ} (h : Cu φ) {a' : G K n → ℂ}
    (ha : LocalHarmonicAnalysis.StrongMultiplicityOne₂.Cc a') : Cu fun g => ∫ y, a' y * φ (g * y) ∂μ := by
  have S := SimpleTraceFormula.soft K n
  haveI := S.lgA
  have eS : ∀ f : G K n → ℂ, (∀ y ∉ tsupport a', f y = 0) → ∫ y in tsupport a', f y ∂μ = ∫ y, f y ∂μ :=
    fun f hf => setIntegral_eq_integral_of_forall_compl_eq_zero hf
  have z : ∀ (f : G K n → ℂ) y, y ∉ tsupport a' → a' y * f y = 0 := fun f y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  refine ⟨⟨?_, fun γ g => ?_⟩, fun g b hb νU E q g' => ?_⟩
  · have := continuous_parametric_integral_of_continuous (μ := μ) (f := fun g y => a' y * φ (g * y))
      ((ha.1.comp continuous_snd).mul (h.cont.comp (continuous_fst.mul continuous_snd)))
      ha.2.isCompact
    exact this.congr fun g => eS _ fun y hy => z (fun y => φ (g * y)) y hy
  · simp only [mul_assoc, h.inv]
  · show ∫ u in E, (∫ y, a' y * φ ((u.1 * g').1 * g * y) ∂μ) ∂νU = 0
    obtain ⟨Kc, hKc, hEK⟩ := q.2.2.2
    have : IsFiniteMeasure (νU.restrict E) := ⟨by simp [q.2.2.1]⟩
    haveI := q.1
    have hf : Continuous fun p : ↥(LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ n K (LocalHarmonicAnalysis.CuspFormDecay.wc b)) × G K n => a' p.2 * φ ((p.1.1 * g').1 * g * p.2) :=
      (ha.1.comp continuous_snd).mul (h.cont.comp (((continuous_subtype_val.comp ((continuous_subtype_val.comp
        continuous_fst).mul continuous_const)).mul continuous_const).mul continuous_snd))
    have hi : Integrable (Function.uncurry fun u y => a' y * φ ((u.1 * g').1 * g * y))
        ((νU.restrict E).prod (μ.restrict (tsupport a'))) := by
      rw [Measure.prod_restrict]
      exact (hf.continuousOn.integrableOn_compact (hKc.prod ha.2.isCompact)).mono_set (prod_mono hEK subset_rfl)
    have f2 : IsFiniteMeasure (μ.restrict (tsupport a')) := isFiniteMeasure_restrict.2 ha.2.isCompact.measure_lt_top.ne
    have s1 : SFinite (νU.restrict E) := @instSFiniteOfSigmaFinite _ _ _ (IsFiniteMeasure.toSigmaFinite _)
    have s2 : SFinite (μ.restrict (tsupport a')) := @instSFiniteOfSigmaFinite _ _ _ (IsFiniteMeasure.toSigmaFinite _)
    calc ∫ u in E, (∫ y, a' y * φ ((u.1 * g').1 * g * y) ∂μ) ∂νU
        = ∫ u in E, (∫ y in tsupport a', a' y * φ ((u.1 * g').1 * g * y) ∂μ) ∂νU :=
          integral_congr_ae (.of_forall fun u => (eS _ fun y hy => z (fun y => φ ((u.1 * g').1 * g * y)) y hy).symm)
      _ = ∫ y in tsupport a', (∫ u in E, a' y * φ ((u.1 * g').1 * g * y) ∂νU) ∂μ := integral_integral_swap hi
      _ = 0 := by
        refine (integral_congr_ae (.of_forall fun y => ?_)).trans (integral_zero _ _)
        rw [integral_const_mul]
        have := h.cuspidalTranslate (g * y) b hb νU E q g'
        simp only [res1, LinearMap.funLeft_apply, SymplecticTransfer.rt, mul_assoc] at this ⊢
        rw [this, mul_zero]
theorem testFunction_continuous_compactSupport {υ : ArchimedeanGL₃ K n → ℂ} {u : GF K n → ℂ} (h : SmI υ) (h' : IsLocallyConstantCompactSupport₂ u) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.Cc (tf υ u) :=
  have := (SimpleTraceFormula.soft K n).lgA
  have : T2Space (G K n) := inferInstance
  have : R1Space (G K n) := T2Space.r1Space
  ⟨(((SimpleTraceFormula.soft K n).smoothInverse υ h).1.comp continuous_fst).mul (h'.1.continuous.comp continuous_snd),
    HasCompactSupport.intro (h.1.isCompact.prod h'.2) fun x hx => not_not.1 fun z =>
      hx ⟨subset_tsupport _ (mul_ne_zero_iff.1 z).1, subset_tsupport _ (mul_ne_zero_iff.1 z).2⟩⟩
end DedekindConjecture.SmoothedCuspFormUniformBound
end
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
theorem smB : SmoothingLinearBound := by
  intro K _ _ n c μ D υ u s hυ hu
  have S := SimpleTraceFormula.soft K n
  haveI := S.lgF
  haveI := s.2.2.1
  obtain ⟨J, Jo, -, hJ⟩ := SimpleTraceFormula.SmoothConvolutionOperator.ex_bi S.tdF hu
  refine ⟨J, Jo, fun k => ?_⟩
  obtain ⟨C, C0, hC⟩ := SmoothedCuspFormUniformBound.exists_sem_Rf_bound s hυ hu k
  refine ⟨C, C0, fun φ hφ => ⟨⟨SmoothedCuspFormUniformBound.cuspidal_integral_mul_translate μ (SmoothedCuspFormUniformBound.of_c2 s.1 s.2.1 hφ) (SmoothedCuspFormUniformBound.testFunction_continuous_compactSupport hυ hu), SmoothedCuspFormUniformBound.smooth_rightConvolution s hυ hu hφ.1,
    ⟨J, Jo, SmoothedCuspFormUniformBound.fixed_rightConvolution_of_biInvariant hJ φ⟩, fun k' => ?_⟩, SmoothedCuspFormUniformBound.fixed_rightConvolution_of_biInvariant hJ φ, hC φ hφ⟩⟩
  obtain ⟨C', -, hC'⟩ := SmoothedCuspFormUniformBound.exists_sem_Rf_bound s hυ hu k'
  exact ⟨_, hC' φ hφ⟩
end DedekindConjecture
end
end
