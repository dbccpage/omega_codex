import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Statement
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MirabolicUnfolding
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical ENNReal ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace UnitaryConverseTheorem.UnfoldingMajorants
open AutomorphicRepresentationsGL hiding WBC
open RankinSelbergTheory (em iT ad χb PartialWhittakerCoefficient pW IsRationalFundamentalDomain Au IsSmoothBoundedCuspidal Fix Adm Fac ΓR)
open UnitaryConverseTheorem.Cp (G RationalUnipotentQuotient ser IsGaugeBounded Conv Unfolding₂ UnfoldingOfConvergence₂)
open LocalHarmonicAnalysis.FlathNumberField (jG jG_tG_eq_self)
open RankinSelbergTheory.C2 (integral_unipotent_average setIntegral_eq_setIntegral_tsum lintegral_unfolding_fundamentalDomain ad_G)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def WhittakerUnfoldingIntegrability : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ b (W : G K (n + 1) → ℂ), IsGaugeBounded b W →
  ∀ (μ : Measure (G K n)) DN, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN →
  ∃ x₀ : ℝ, ∀ σ > x₀, IntegrableOn (fun h => ‖W (em n.le_succ h)‖ * ad h ^ (σ - 1 / 2)) DN μ
theorem adelicMatrix_upperLeftEmbedding (l : n ≤ n + 1) (h : G K n) : jG (em l h) = LocalHarmonicAnalysis.MirabolicRankinSelberg.emb l (jG h) := jG_tG_eq_self _
theorem W_em {b} {W : G K (n + 1) → ℂ} (hW : IsGaugeBounded b W) (l : n ≤ n + 1) {u : G K n} (hu : SymplecticTransfer.UniT (jG u)) (g) :
    W (em l u * g) = χb K b (SymplecticTransfer.supA (jG u).val) * W g := by
  rw [hW.wh _ (by rw [adelicMatrix_upperLeftEmbedding]; exact LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni l hu), adelicMatrix_upperLeftEmbedding, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup]
theorem em_cont (l : n ≤ n + 1) : Continuous (em l : G K n → G K (n + 1)) := by
  refine LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous_iff.2 ?_
  have e : jG ∘ (em l : G K n → G K (n + 1)) = LocalHarmonicAnalysis.MirabolicRankinSelberg.emb l ∘ jG := funext fun h => adelicMatrix_upperLeftEmbedding l h
  rw [e]
  refine Continuous.comp ?_ LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous
  have c : Continuous fun g : Matrix (Fin n) (Fin n) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) => LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix (n + 1) g := by
    unfold LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix; fun_prop
  exact Units.continuous_iff.2 ⟨c.comp Units.continuous_val, c.comp Units.continuous_coe_inv⟩
def eta (q : RationalUnipotentQuotient K n) : G K n := rationalToAdelicGL₄ K _ q.out
theorem eta_reps : SymplecticTransfer.AbstractUnfolding.RepsOf (ΓR K n n) (ΓR K n 0) (eta (K := K) (n := n)) := by
  refine ⟨fun q => RankinSelbergTheory.C2.mem_top _, ?_⟩
  rintro _ ⟨δ, -, rfl⟩
  have k : ∀ q : RationalUnipotentQuotient K n, rationalToAdelicGL₄ K _ δ * (eta q)⁻¹ ∈ ΓR K n 0 ↔ (⟦δ⟧ : RationalUnipotentQuotient K n) = q := fun q => by
    rw [eta, ← map_inv, ← map_mul, RankinSelbergTheory.C2.mem_ΓR]
    conv_rhs => rw [← Quotient.out_eq q]
    rw [Quotient.eq]
    show _ ↔ QuotientGroup.rightRel _ _ _
    rw [QuotientGroup.rightRel_apply, ← inv_mem_iff, _root_.mul_inv_rev, inv_inv]
  exact ⟨⟦δ⟧, (k _).2 rfl, fun y e => ((k y).1 e).symm⟩
theorem uni_rat {δ : G K n} (h : δ ∈ ΓR K n 0) : SymplecticTransfer.UniT (jG δ) := RankinSelbergTheory.Eu.uniT_jG_iff_mem_UA.2 (RankinSelbergTheory.Eu.ΓR_le h)
theorem chi_rat (b : Bool) {δ : G K n} (h : δ ∈ ΓR K n 0) : χb K b (SymplecticTransfer.supA (jG δ).val) = 1 := by
  obtain ⟨γ, -, rfl⟩ := h
  rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
  show χb K b (SymplecticTransfer.supA ((γ.val).map (LocalHarmonicAnalysis.FlathNumberField.φK K))) = 1
  rw [SymplecticTransfer.superdiagonalSum_map₂]
  exact (RankinSelbergTheory.C2.ps_b b).rat _
section main
variable {b : Bool} {W : G K (n + 1) → ℂ} (hW : IsGaugeBounded b W) {φ : G K n → ℂ} (hφ : Au φ) (s : ℂ)
def wf (W : G K (n + 1) → ℂ) (φ : G K n → ℂ) (s : ℂ) (z : G K n) : ℂ :=
  W (em n.le_succ z) * φ z * (ad z : ℂ) ^ (s - 1 / 2)
include hW hφ
theorem wf_meas : Measurable (wf W φ s) :=
  (((hW.cont.comp (em_cont _)).measurable.mul hφ.cont.measurable).mul
    (RankinSelbergTheory.ad_cont.measurable.complex_ofReal.pow_const _))
theorem wf_N : ∀ δ ∈ ΓR K n 0, ∀ z, wf W φ s (δ * z) = wf W φ s z := fun δ hδ z => by
  have h := RankinSelbergTheory.C2.mem_top (F := K) (n := n)
  obtain ⟨γ, hγ, rfl⟩ := id hδ
  simp only [wf, map_mul]
  rw [W_em hW _ (uni_rat hδ), chi_rat b hδ, one_mul, hφ.inv, ad_G]
theorem wf_eta (q : RationalUnipotentQuotient K n) (z) : wf W φ s (eta q * z) = W (em n.le_succ (eta q) * em n.le_succ z) * φ z * (ad z : ℂ) ^ (s - 1 / 2) := by
  simp only [wf, map_mul, eta]
  rw [hφ.inv, ad_G]
theorem wf_sum (z) : ∑' q, wf W φ s (eta q * z) = ser W (em n.le_succ z) * φ z * (ad z : ℂ) ^ (s - 1 / 2) := by
  simp_rw [wf_eta hW hφ s]
  rw [tsum_mul_right, tsum_mul_right]; rfl
end main
theorem q0 : ∃ ν' E', SymplecticTransfer.IsQ (ΓR K n 0) ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K 1).map (AutomorphicRepresentationsGL.G1 K (Fin n)).subtype) ν' E' ∧
    ∀ f : G K n → ℂ, ∫ e in E', f e.1 ∂ν' = ∫ e in LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K 1, f e.1.1 ∂LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K 1 := by
  obtain ⟨ν, E, q, -, e⟩ := RankinSelbergTheory.C2.isQ_map (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (F := K) (n := n) 1) (Δ := ΓR K n 0) fun u hu =>
    ⟨fun ⟨γ, _, e⟩ => LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL.2 ⟨γ, Subtype.ext e⟩, fun a =>
      let ⟨δ, e⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL.1 a; ⟨δ, LocalHarmonicAnalysis.StrongMultiplicityOne₂.rat_N (e ▸ hu), congrArg Subtype.val e⟩⟩
  exact ⟨ν, E, q, e⟩
theorem setIntegral_unipotent_average_eq_setIntegral {μ : Measure (G K n)} [μ.IsHaarMeasure] {D} (hD : IsRationalFundamentalDomain 0 μ D) {f : G K n → ℂ} (hm : Measurable f)
    (hf : ∀ δ ∈ ΓR K n 0, ∀ z, f (δ * z) = f z) (hi : IntegrableOn f D μ) :
    ∫ z in D, ∫ e in LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K 1, f (e.1.1 * z) ∂LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K 1 ∂μ = ∫ z in D, f z ∂μ := by
  obtain ⟨ν, E, q, e⟩ := q0 (K := K) (n := n)
  rw [← RankinSelbergTheory.C2.integral_left_average_fundamentalDomain hD q (fun δ a u => RankinSelbergTheory.C2.mem_unipotent_iff_conj_mem 1 δ (RankinSelbergTheory.C2.ΓR_le (Nat.zero_le 1) a) u) hm hf hi]
  exact integral_congr_ae (.of_forall fun z => (e fun x => f (x * z)).symm)
theorem conj_chi (b : Bool) (x) : conj (χb K (!b) x) = χb K b x := by
  have h := (RankinSelbergTheory.C2.ps_b (F := K) b).nrm x
  rw [RankinSelbergTheory.C2.χb_not, AddChar.inv_apply', Complex.inv_eq_conj h, Complex.conj_conj]
theorem wf_V {b : Bool} {W : G K (n + 1) → ℂ} (hW : IsGaugeBounded b W) {φ : G K n → ℂ} (s : ℂ) (e : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K 1) (z) :
    wf W φ s (e.1.1 * z) = W (em n.le_succ z) * (φ (e.1.1 * z) * conj (χb K (!b) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA e.1))) * (ad z : ℂ) ^ (s - 1 / 2) := by
  have hu : SymplecticTransfer.UniT (jG e.1.1) := LocalHarmonicAnalysis.Four.unitriangular_of_columnUnipotent (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicColumnRadical.1 e.2)
  rw [wf, map_mul, W_em hW _ hu, conj_chi, RankinSelbergTheory.ad_mul, show ad e.1.1 = 1 from ?_, one_mul]
  · show _ = _ * (_ * χb K b (SymplecticTransfer.supA (jG e.1.1).val)) * _
    ring
  · exact AutomorphicRepresentationsGL.mem_normOneSubgroup.1 e.1.2
theorem unfolding_of_integrability (I : WhittakerUnfoldingIntegrability) : UnfoldingOfConvergence₂ := by
  intro hC K _ _ n hn b W hW μ D DN hμ hD hDN
  obtain ⟨x₀, hx⟩ := I K n hn b W hW μ DN hμ hDN
  refine ⟨x₀, hx, fun φ hφ ⟨B, hB⟩ s hs => ?_⟩
  have hi := hx s.re hs
  have hm := wf_meas hW hφ s
  have hN := wf_N hW hφ s
  have wfi : IntegrableOn (wf W φ s) DN μ := by
    refine (hi.const_mul B).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [wf, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (RankinSelbergTheory.ad_pos z)]
    have := Real.rpow_nonneg (RankinSelbergTheory.ad_pos z).le ((s - 1 / 2).re)
    have e : (s - 1 / 2).re = s.re - 1 / 2 := by simp
    rw [e] at this ⊢
    have := mul_le_mul_of_nonneg_left (hB z) (norm_nonneg (W (em n.le_succ z)))
    nlinarith [Real.rpow_nonneg (RankinSelbergTheory.ad_pos z).le (s.re - 1 / 2)]
  have sc : Continuous (ser W) := (hC K n hn b W hW).2.1
  have le := RankinSelbergTheory.C2.ΓR_le (F := K) (n := n) (Nat.zero_le n)
  have e1 := lintegral_unfolding_fundamentalDomain hD hDN le eta_reps (f := fun z => ‖wf W φ s z‖ₑ) hm.enorm fun δ a z => by rw [hN δ a]
  have e2 := setIntegral_eq_setIntegral_tsum hD hDN le eta_reps hm hN wfi
  constructor
  · refine ⟨(((sc.comp (em_cont _)).measurable.mul hφ.cont.measurable).mul
      (RankinSelbergTheory.ad_cont.measurable.complex_ofReal.pow_const _)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc _ ≤ ∫⁻ z in D, ∑' q, ‖wf W φ s (eta q * z)‖ₑ ∂μ := lintegral_mono fun z => by
          rw [← wf_sum hW hφ]; exact enorm_tsum_le_tsum_enorm
      _ = ∫⁻ z in DN, ‖wf W φ s z‖ₑ ∂μ := e1.symm
      _ < ⊤ := wfi.2
  · calc _ = ∫ z in D, ∑' q, wf W φ s (eta q * z) ∂μ := by simp only [wf_sum hW hφ]
      _ = ∫ z in DN, wf W φ s z ∂μ := e2.symm
      _ = _ := (setIntegral_unipotent_average_eq_setIntegral hDN hm hN wfi).symm
      _ = _ := by
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only [wf_V hW s]
        rw [integral_mul_const, integral_const_mul]
        rfl
end UnitaryConverseTheorem.UnfoldingMajorants
