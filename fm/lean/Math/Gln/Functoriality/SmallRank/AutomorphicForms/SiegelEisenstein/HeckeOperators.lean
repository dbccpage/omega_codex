import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.SmoothedCuspidalDecay
open NumberField Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift UnitaryHeckeSmoothing
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ matL pF jG)
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem tHecke : THecke := by
  intro hB E _ _ _ n hU hn hs π S du f hf hfd hbd
  obtain ⟨tIwa, tSieg, tHt, tMeas, tD4, tDec⟩ := hB
  have hHt : StHt E (EvenUnitaryIndex n) := tHt E (EvenUnitaryIndex n)
  have hM : StMeas (unitaryDatumH E n) := tMeas E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU
  have hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) := (tIwa E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU).1
  haveI : CompactSpace (AdelicMaximalCompactH E n) := isCompact_iff_compactSpace.1 hK
  haveI := S.haar
  haveI : S.μ.IsMulRightInvariant := (hM.2.2.2.1 S.μ S.haar).1
  let ν : Measure (AdelicMaximalCompactH E n) := Measure.haar
  have N := nd hHt hM
  have hD : IsFundamentalDomain (ΓH E n) S.D S.μ := S.fd
  have ffin : AutomorphicRepresentationsGL.IsRightTranslationFinite (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) f := hf.2.1
  have tf : ∀ h : {h // IsTest f h}, Continuous h.1 ∧ HasCompactSupport h.1 := fun h => test_mem h.2.1
  have rw' : ∀ x : AdelicUnitaryNN E n, Real.exp ((n : ℝ) / 2 * Real.log (hH x)) = hH x ^ ((n : ℝ) / 2) := fun x => by
    rw [Real.rpow_def_of_pos (hs.2.1 x), mul_comm]
  have hbd' : ∀ du', ∀ w, Sec π du' w → HasCompactTypeInTranslateSpan f w → ∃ Bw, ∀ x, ‖w x‖ ≤ Bw * hH x ^ ((n : ℝ) / 2) :=
    fun du' w h1 h2 => by
      have mem : w ∈ (S.data f).𝒲 := by
        cases du'
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨h1, h2⟩)
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨h1, h2⟩)
      obtain ⟨B, hB⟩ := hbd w mem
      exact ⟨B, fun x => (hB x).trans_eq (by rw [← rw' x]; rfl)⟩
  have Wc1 : ∀ du', ∀ w ∈ 𝒲 π f du', Continuous w ∧ HasCompactTypeInTranslateSpan f w := fun du' w hw => by
    induction hw using Submodule.span_induction with
    | mem w h => exact ⟨h.1.1, h.2⟩
    | zero => exact ⟨continuous_zero, fun x => zero_mem _⟩
    | add a b _ _ ha hb => exact ⟨ha.1.add hb.1, fun x => add_mem (ha.2 x) (hb.2 x)⟩
    | smul c a _ ha => exact ⟨ha.1.const_smul c, fun x => Submodule.smul_mem _ c (ha.2 x)⟩
  have Wc : ∀ w ∈ (S.data f).𝒲, Continuous w ∧ HasCompactTypeInTranslateSpan f w := fun w hw => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c1, e1⟩ := Wc1 false a ha
    obtain ⟨c2, e2⟩ := Wc1 true b hb
    exact ⟨c1.add c2, fun x => add_mem (e1 x) (e2 x)⟩
  have mG : ∀ (h : {h // IsTest f h}) (φ : AdelicUnitaryNN E n → ℂ), φ ∈ 𝒢 f → LocalHarmonicAnalysis.CuspFormDecay.cv S.μ h.1 φ ∈ 𝒢 f := fun h φ hφ =>
    ⟨continuous_convolution₂ (tf h).1 (tf h).2 hφ.1, hasCompactTypeOf_convolution ffin (tf h).1 (tf h).2 h.2.2 hφ.1⟩
  have mC : ∀ (h : {h // IsTest f h}) (φ : AdelicUnitaryNN E n → ℂ), φ ∈ 𝒞 f → LocalHarmonicAnalysis.CuspFormDecay.cv S.μ h.1 φ ∈ 𝒞 f := fun h φ hφ =>
    ⟨mG h φ hφ.1, fun γ hγ x => integral_congr_ae (.of_forall fun y => by
      dsimp only; rw [mul_assoc γ x y, hφ.2 γ hγ])⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h φ hφ φ' hφ'
    exact convolution_add_right₂ (tf h).1 (tf h).2 hφ.1 hφ'.1
  · intro h c φ
    exact convolution_smul_right₂ c φ
  · exact mG
  · exact mC
  · intro h j φ hφ
    funext x
    haveI : IsFiniteMeasure ((S.ν j).restrict (S.F j)) :=
      ⟨by rw [Measure.restrict_apply_univ, (S.q j).2.2.1]; exact ENNReal.one_lt_top⟩
    obtain ⟨K, hK', hFK⟩ := (S.q j).2.2.2
    show ∫ u, (1 : ℂ) * LocalHarmonicAnalysis.CuspFormDecay.cv S.μ h.1 φ (u.1 * x) ∂(S.ν j).restrict (S.F j) =
      LocalHarmonicAnalysis.CuspFormDecay.cv S.μ h.1 (fun z => ∫ u, (1 : ℂ) * φ (u.1 * z) ∂(S.ν j).restrict (S.F j)) x
    simp only [one_mul]
    exact integral_convolution_comm_constantTerm (tf h).1 (tf h).2 ⟨K, hK', (ae_restrict_mem₀ (S.q j).2.1.nullMeasurableSet).mono fun u hu => hFK hu⟩
      hφ.1.1 x
  · intro h
    obtain ⟨c, hc⟩ := H_low hs hK (tf h).2
    exact ⟨c, fun T Φ Φ' e x hx => R_loc hc T Φ Φ' e x hx⟩
  · intro h r
    obtain ⟨C, r', hC⟩ := pt_bd (μ := S.μ) N hD (tf h).1 (tf h).2 r
    exact ⟨C, r', fun φ hφ x => hC φ hφ.1.1.1 hφ.1.2 hφ.2 x⟩
  · intro h r
    obtain ⟨B, B0, hB⟩ := bd_L2 (μ := S.μ) N hD (tf h).1 (tf h).2 r
    refine ⟨B.toReal, fun φ hφ => ?_⟩
    have m := mC h φ hφ.1
    have b := hB φ hφ.1.1.1 hφ.1.2 hφ.2
    have fin := ENNReal.mul_ne_top B0 (MeasureTheory.memLp_iff.1 hφ.2).ne
    refine ⟨⟨m, MeasureTheory.memLp_iff.2 (b.trans_lt fin.lt_top)⟩, ?_⟩
    exact (ENNReal.toReal_mono fin b).trans_eq ENNReal.toReal_mul
  · intro h s w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    have e1 := (W_span (μ := S.μ) hs S hf (hbd' false) h.2 s a ha).2.2
    have e2 := (W_span (μ := S.μ) hs S hf (hbd' true) h.2 s b hb).2.2
    show heightPowerMul (-s) (LocalHarmonicAnalysis.CuspFormDecay.cv S.μ h.1 (heightPowerMul s (a + b))) ∈ _
    rw [heightPowerMul_add, convolution_add_right₂ (tf h).1 (tf h).2 (continuous_heightPowerMul hs s (Wc1 false a ha).1) (continuous_heightPowerMul hs s (Wc1 true b hb).1),
      heightPowerMul_add]
    exact Submodule.add_mem_sup e1 e2
  · intro h w hw x
    exact R_ent (tf h).1 (tf h).2 (L_cont hs) (Wc w hw).1 x
  · intro s₀
    let L : ℂ → (AdelicUnitaryNN E n → ℂ) →ₗ[ℂ] (AdelicUnitaryNN E n → ℂ) := fun s => ⟨⟨heightPowerMul s, heightPowerMul_add s⟩, fun c a => heightPowerMul_smul s c a⟩
    let V := (S.data f).𝒲.map (L s₀) ⊔ (S.data f).𝒲.map (L (-s₀))
    have hV1 : ∀ s, ∀ φ ∈ (S.data f).𝒲.map (L s), Continuous φ ∧ UnitaryHeckeSmoothing.EF (AdelicMaximalCompactH E n) f φ := by
      rintro s _ ⟨w, hw, rfl⟩
      exact ⟨continuous_heightPowerMul hs s (Wc w hw).1, efix_heightPowerMul hs s (Wc w hw).2⟩
    have hV : ∀ φ ∈ V, Continuous φ ∧ UnitaryHeckeSmoothing.EF (AdelicMaximalCompactH E n) f φ := fun φ hφ => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hφ
      obtain ⟨c1, e1⟩ := hV1 _ a ha
      obtain ⟨c2, e2⟩ := hV1 _ b hb
      exact ⟨c1.add c2, fun x => add_mem (e1 x) (e2 x)⟩
    obtain ⟨e, U, hUn, ce, lef, hinj⟩ := inj_gen (μ := S.μ) ν hf.1 ffin V hV
    obtain ⟨f', J, sf, Jo, cB, sB, Bnn, BU, B1⟩ := exists_test S.μ hUn
    have cB' : Continuous fun y => (B0 f' J y : ℂ) := Complex.continuous_ofReal.comp cB
    have sB' : HasCompactSupport fun y => (B0 f' J y : ℂ) := sB.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
    refine ⟨⟨eH ν e (fun y => (B0 f' J y : ℂ)), eH_mem_TestU ν sf Jo cB' sB' ce, eH_inv_mul_mem_compactTranslateSpan ν ffin ce cB' lef⟩,
      fun w hw h0 => ?_⟩
    have fin : ∀ s, heightPowerMul s w ∈ V → LocalHarmonicAnalysis.CuspFormDecay.cv S.μ (eH ν e fun y => (B0 f' J y : ℂ)) (heightPowerMul s w) = 0 → w = 0 :=
      fun s hm h1 => by
        have h2 := hinj (B0 f' J) cB sB Bnn BU B1 (heightPowerMul s w) hm h1
        have e2 : heightPowerMul (-s) (heightPowerMul s w) = w := funext fun z => by
          simp only [heightPowerMul, ← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]
        rw [← e2, h2]; funext z; simp [heightPowerMul]
    rcases h0 with h0 | h0
    · exact fin s₀ (Submodule.mem_sup_left ⟨w, hw, rfl⟩) h0
    · exact fin (-s₀) (Submodule.mem_sup_right ⟨w, hw, rfl⟩) h0
  · intro h s hs' w hw
    obtain ⟨Bw, hBw⟩ := hbd w hw
    have hs'' : (n : ℝ) / 2 < s.re := hs'
    obtain ⟨Bg, rg, hg⟩ := hs.2.2.2.2.2.2.1 (s.re + (n : ℝ) / 2) (by linarith)
    have bd : ∀ z, ‖heightPowerMul s w z‖ ≤ |Bw| * hH z ^ (s.re + (n : ℝ) / 2) := fun z => by
      have p := hs.2.1 z
      have e1 : ‖Complex.exp (s * (Real.log (hH z) : ℂ))‖ = hH z ^ s.re := by
        rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Real.rpow_def_of_pos p, mul_comm]
      have e2 : ‖w z‖ ≤ |Bw| * hH z ^ ((n : ℝ) / 2) := by
        refine (hBw z).trans ?_
        rw [show (S.data f).ρ * (S.data f).H z = (n : ℝ) / 2 * Real.log (hH z) from rfl, rw' z]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg p.le _)
      rw [heightPowerMul, norm_mul, e1, Real.rpow_add p]
      calc hH z ^ s.re * ‖w z‖ ≤ hH z ^ s.re * (|Bw| * hH z ^ ((n : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left e2 (Real.rpow_nonneg p.le _)
        _ = _ := by ring
    have cM : Continuous fun g : AdelicUnitaryNN E n => |Bw| * (Bg * ht g.1 ^ rg) :=
      continuous_const.mul (continuous_const.mul ((ht_cont hHt).rpow_const fun g =>
        .inl (zero_lt_one.trans_le (hHt.1 _)).ne'))
    have hM : ∀ g, ∀ t : Finset (RationalSiegelCosets E n), ∑ q ∈ t, ‖heightPowerMul s w (q.out.1 * g)‖ ≤ |Bw| * (Bg * ht g.1 ^ rg) :=
      fun g t => by
        refine (Finset.sum_le_sum fun q _ => bd _).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hg g t) (abs_nonneg _)
    funext x
    show LocalHarmonicAnalysis.CuspFormDecay.cv S.μ h.1 (fun z => ∑' q : RationalSiegelCosets E n, (1 : ℂ) * heightPowerMul s w (q.out.1 * z)) x =
      ∑' q : RationalSiegelCosets E n, (1 : ℂ) * LocalHarmonicAnalysis.CuspFormDecay.cv S.μ h.1 (heightPowerMul s w) (q.out.1 * x)
    simp only [one_mul]
    exact R_eis (tf h).1 (tf h).2 (fun q : RationalSiegelCosets E n => q.out.1) (continuous_heightPowerMul hs s (Wc w hw).1) cM hM x
  · intro h r Rad δ hδ
    obtain ⟨xs, hxs⟩ := UnitaryHeckeSmoothing.convolution_equicontinuous_weighted (μ := S.μ) N hD (tf h).1 (tf h).2 r Rad δ hδ
    exact ⟨xs, fun x hx => let ⟨x', a, c, b⟩ := hxs x hx; ⟨x', a, c, fun φ hφ => b φ hφ.1.1.1 hφ.1.2 hφ.2⟩⟩
end UnitaryWhittaker
