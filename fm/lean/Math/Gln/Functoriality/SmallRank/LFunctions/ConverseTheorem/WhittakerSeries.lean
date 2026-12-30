import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Statement
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.WhittakerCoefficients
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.CuspidalMatrixCoefficients
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.WhittakerSeries
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct)
open RankinSelbergTheory (em iT ad χb PartialWhittakerCoefficient pW IsRationalFundamentalDomain Au IsSmoothBoundedCuspidal Fix Adm Fac)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def qAct (γ : GL (Fin n) K) : RationalUnipotentQuotient K n ≃ RationalUnipotentQuotient K n where
  toFun := Quotient.map' (· * γ) fun a b h => by
    rw [QuotientGroup.rightRel_apply] at h ⊢
    simpa [mul_assoc] using h
  invFun := Quotient.map' (· * γ⁻¹) fun a b h => by
    rw [QuotientGroup.rightRel_apply] at h ⊢
    simpa [mul_assoc] using h
  left_inv q := by induction q using Quotient.inductionOn'; simp [Quotient.map'_mk'']
  right_inv q := by induction q using Quotient.inductionOn'; simp [Quotient.map'_mk'']
theorem qAct_out (γ : GL (Fin n) K) (q : RationalUnipotentQuotient K n) : ∃ ν ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n 0 K, (qAct γ q).out = ν * (q.out * γ) := by
  have e : qAct γ q = Quotient.mk'' (q.out * γ) := by
    conv_lhs => rw [← Quotient.out_eq' q]
    rfl
  have h : QuotientGroup.rightRel (CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n 0 K) (qAct γ q).out (q.out * γ) := by
    apply Quotient.exact'
    rw [Quotient.out_eq', e]
  rw [QuotientGroup.rightRel_apply] at h
  exact ⟨_, inv_mem h, by group⟩
theorem ser_rat {W : G K (n + 1) → ℂ} (hN : ∀ ν ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n 0 K, ∀ g, W (em n.le_succ (rationalToAdelicGL₄ K _ ν) * g) = W g)
    (γ : GL (Fin n) K) (g) : ser W (em n.le_succ (rationalToAdelicGL₄ K _ γ) * g) = ser W g := by
  refine Eq.trans ?_ (Equiv.tsum_eq (qAct γ) fun q => W (em n.le_succ (rationalToAdelicGL₄ K _ q.out) * g))
  refine tsum_congr fun q => ?_
  obtain ⟨ν, hν, e⟩ := qAct_out γ q
  rw [e, map_mul, map_mul, map_mul, map_mul, mul_assoc, hN ν hν, mul_assoc]
theorem χb_rat (b : Bool) (q : K) : χb K b (LocalHarmonicAnalysis.FlathNumberField.φK K q) = 1 := by
  cases b
  · simp only [RankinSelbergTheory.χb, Bool.false_eq_true, if_false, AddChar.inv_apply]
    rw [← map_neg, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_rat]
  · simp only [RankinSelbergTheory.χb, if_true]
    exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_rat q
theorem left_invariant_rowGrp_of_gau {b} {W : G K (n + 1) → ℂ} (h : IsGaugeBounded b W) : ∀ ν ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n 0 K, ∀ g,
    W (em n.le_succ (rationalToAdelicGL₄ K _ ν) * g) = W g := fun ν hν g => by
  have hr := _root_.RankinSelbergTheory.C2.emb_row n.le_succ hν
  rw [_root_.RankinSelbergTheory.RootExchange₂.em_rat]
  have hu : SymplecticTransfer.UniT (jG (rationalToAdelicGL₄ K (Fin (n + 1)) (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ ν))) := fun i j hij => by
    rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
    show LocalHarmonicAnalysis.FlathNumberField.φK K ((LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ ν).val i j) = _
    rw [hr i j (Nat.zero_le _) hij, Matrix.one_apply]
    by_cases e : j = i
    · simp [e]
    · simp [e, Ne.symm e]
  rw [h.wh _ hu, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
  show χb K b (SymplecticTransfer.supA ((LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ ν).val.map (LocalHarmonicAnalysis.FlathNumberField.φK K))) * W g = W g
  rw [SymplecticTransfer.superdiagonalSum_map₂, χb_rat, one_mul]
def IsTranslateMultiple (y : G K m) (c : ℂ) (A A' : G K m → ℂ) : Prop := ∀ z, A (z * y) = c * A' z
theorem IsTranslateMultiple.whittakerSeries_mul_right_of_translate {y : G K (n + 1)} {c} {A A'} (h : IsTranslateMultiple y c A A') (x) : ser A (x * y) = c * ser A' x := by
  unfold UnitaryConverseTheorem.Cp.ser
  rw [← tsum_mul_left]
  exact tsum_congr fun q => by rw [← mul_assoc, h]
theorem IsTranslateMultiple.translate_tilde {y : G K m} {c} {A A'} (h : IsTranslateMultiple y c A A') : IsTranslateMultiple (iT y) c (dualWhittaker₃ A) (dualWhittaker₃ A') := fun z => by
  simp only [UnitaryConverseTheorem.Cp.dualWhittaker₃, _root_.RankinSelbergTheory.adelicInvTranspose_mul, _root_.RankinSelbergTheory.adelicInvTranspose_adelicInvTranspose]
  rw [← mul_assoc]
  exact h _
def fU (C : ℂ) (A B : G K (n + 1) → ℂ) (h : G K n) : ℂ :=
  ser A (em n.le_succ h) - C * ser (UnitaryConverseTheorem.Cp.dualWhittaker₃ B) (iT (em n.le_succ h))
theorem fU_mul_right_of_TR {C c : ℂ} {T : G K n} {A A' B B'} (hA : IsTranslateMultiple (em n.le_succ T) c A A') (hB : IsTranslateMultiple (em n.le_succ T) c B B') (h) :
    fU C A B (h * T) = c * fU C A' B' h := by
  simp only [fU, map_mul, _root_.RankinSelbergTheory.adelicInvTranspose_mul]
  rw [hA.whittakerSeries_mul_right_of_translate, hB.translate_tilde.whittakerSeries_mul_right_of_translate]
  ring
end UnitaryConverseTheorem.Cp.WhittakerSeries
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.WhittakerSeries
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb)
open RankinSelbergTheory (em iT ad χb PartialWhittakerCoefficient pW IsRationalFundamentalDomain Au IsSmoothBoundedCuspidal Fix Adm Fac)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem em_snd (h : n ≤ m) (g : G K n) : (em h g).2 = emb h g.2 :=
  _root_.RankinSelbergTheory.RootExchange₂.emb_map (RingHom.snd (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) h (jG g)
theorem em_one (h : n ≤ m) (u : RankinSelbergTheory.GF K n) : em h ((1, u) : G K n) = (1, emb h u) := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) (em_snd h _)
  · refine (_root_.RankinSelbergTheory.RootExchange₂.emb_map (LocalHarmonicAnalysis.FlathNumberField.eR w) h (jG ((1, u) : G K n))).trans ?_
    exact (congrArg (emb h) (show _ = (1 : GL (Fin n) ℝ) from rfl)).trans (map_one _)
  · refine (_root_.RankinSelbergTheory.RootExchange₂.emb_map (LocalHarmonicAnalysis.FlathNumberField.eC w) h (jG ((1, u) : G K n))).trans ?_
    exact (congrArg (emb h) (show _ = (1 : GL (Fin n) ℂ) from rfl)).trans (map_one _)
theorem em_fst (h : n ≤ m) (x : RankinSelbergTheory.ArchimedeanGL₃ K n) : (em h ((x, 1) : G K n)).2 = 1 := by rw [em_snd, map_one]
theorem emb_cont (h : n ≤ m) : Continuous (emb h : RankinSelbergTheory.GF K n → RankinSelbergTheory.GF K m) := by
  have : Continuous fun u : RankinSelbergTheory.GF K n => (em h ((1, u) : G K n)).2 :=
    continuous_snd.comp ((_root_.RankinSelbergTheory.C2.em_cont h).comp (Continuous.prodMk_right 1))
  exact this.congr fun u => by rw [em_snd]
theorem iT_one_prod_fst_eq_one (u : RankinSelbergTheory.GF K n) : (iT ((1, u) : G K n)).1 = 1 := by
  refine Prod.ext (funext fun w => Units.ext (Matrix.ext fun i j => ?_)) (funext fun w => Units.ext (Matrix.ext fun i j => ?_))
  · show (((1, u) : G K n)⁻¹.1.1 w).val j i = (1 : GL (Fin n) ℝ).val i j
    simp [Matrix.one_apply, eq_comm]
  · show (((1, u) : G K n)⁻¹.1.2 w).val j i = (1 : GL (Fin n) ℂ).val i j
    simp [Matrix.one_apply, eq_comm]
theorem snd_iT_one_right (x : RankinSelbergTheory.ArchimedeanGL₃ K n) : (iT ((x, 1) : G K n)).2 = 1 :=
  Units.ext (Matrix.ext fun i j => by
    show (((x, 1) : G K n)⁻¹.2).val j i = (1 : RankinSelbergTheory.GF K n).val i j
    simp [Matrix.one_apply, eq_comm])
def finiteTransposeInverse : RankinSelbergTheory.GF K n →* RankinSelbergTheory.GF K n := MonoidHom.mk' (fun u => (iT ((1, u) : G K n)).2) fun a b => by
  rw [← Prod.snd_mul, ← _root_.RankinSelbergTheory.adelicInvTranspose_mul]; simp
theorem transposeInverse_one_mk (u : RankinSelbergTheory.GF K n) : iT ((1, u) : G K n) = (1, finiteTransposeInverse u) := Prod.ext (iT_one_prod_fst_eq_one u) rfl
theorem snd_transposeInverse (g : G K n) : (iT g).2 = finiteTransposeInverse g.2 := by
  have e : g = ((g.1, 1) : G K n) * (1, g.2) := Prod.ext (by simp) (by simp)
  conv_lhs => rw [e, _root_.RankinSelbergTheory.adelicInvTranspose_mul, Prod.snd_mul, snd_iT_one_right, one_mul]
  rfl
theorem continuous_finiteTransposeInverse : Continuous (finiteTransposeInverse : RankinSelbergTheory.GF K n → RankinSelbergTheory.GF K n) :=
  continuous_snd.comp (_root_.RankinSelbergTheory.continuous_adelicInvTranspose.comp (Continuous.prodMk_right 1))
theorem hI_one (a : UnitaryConverseTheorem.GLAdeles K n) : 1 ≤ hI a := by
  have h1 : 0 ≤ nI a := norm_nonneg _
  have h2 : 0 ≤ nI a⁻¹ := norm_nonneg _
  unfold hI; linarith
theorem ent_le (a : UnitaryConverseTheorem.GLAdeles K n) (i j) : ‖((jG a).val i j).1‖ ≤ nI a :=
  (norm_le_pi_norm (fun j => ((jG a).val i j).1) j).trans
    (norm_le_pi_norm (fun i j => ((jG a).val i j).1) i)
theorem nI_em_le (h : n ≤ m) (a : G K n) : nI (em h a) ≤ nI a + ‖(1 : ArchimedeanCompletionProduct K)‖ := by
  have h0 : 0 ≤ nI a + ‖(1 : ArchimedeanCompletionProduct K)‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  rw [_root_.RankinSelbergTheory.RootExchange₂.toAdelicGL_blockEmbedding_eq, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  split_ifs with c
  · exact (ent_le a _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
  · rw [Matrix.one_apply]
    split_ifs with e
    · exact le_add_of_nonneg_left (norm_nonneg _)
    · simpa using h0
theorem hI_em (h : n ≤ m) (a : G K n) : hI (em h a) ≤ (1 + 2 * ‖(1 : ArchimedeanCompletionProduct K)‖) * hI a := by
  have h1 := nI_em_le h a
  have h2 := nI_em_le h a⁻¹
  rw [map_inv] at h2
  have h3 := hI_one a
  have h4 : 0 ≤ ‖(1 : ArchimedeanCompletionProduct K)‖ := norm_nonneg _
  have : hI (em h a) ≤ hI a + 2 * ‖(1 : ArchimedeanCompletionProduct K)‖ := by unfold hI at *; linarith
  nlinarith
theorem nI_iT_le_nI_inv (a : G K n) : nI (iT a) ≤ nI a⁻¹ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  have e : (jG (iT a)).val i j = (jG a⁻¹).val j i := by rw [_root_.RankinSelbergTheory.iT, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]; rfl
  rw [e]
  exact ent_le _ _ _
theorem height_transposeInverse_le (a : G K n) : hI (iT a) ≤ 1 * hI a := by
  have h1 := nI_iT_le_nI_inv a
  have h2 := nI_iT_le_nI_inv a⁻¹
  rw [inv_inv, _root_.RankinSelbergTheory.adelicInvTranspose_inv] at h2
  unfold hI; linarith
theorem moderateGrowth_comp {T : G K n → G K m} (hΩ : ∀ Ω : Set (RankinSelbergTheory.GF K n), IsCompact Ω → ∃ Ω' : Set (RankinSelbergTheory.GF K m), IsCompact Ω' ∧
    ∀ a : G K n, a.2 ∈ Ω → (T a).2 ∈ Ω') {c : ℝ} (hc : ∀ a, hI (T a) ≤ c * hI a) {F : G K m → ℂ} (hF : HasLocallyUniformModerateGrowth F) :
    HasLocallyUniformModerateGrowth fun a => F (T a) := fun Ω hΩc => by
  obtain ⟨Ω', c', hm⟩ := hΩ Ω hΩc
  obtain ⟨C, A, h⟩ := hF Ω' c'
  refine ⟨|C| * (max c 1) ^ (max A 0), max A 0, fun a ha => ?_⟩
  have h1 := hI_one (T a)
  have h2 := hI_one a
  have h3 : 0 < max c 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h4 : hI (T a) ≤ max c 1 * hI a := (hc a).trans (by gcongr; exact le_max_left _ _)
  calc ‖F (T a)‖ ≤ C * hI (T a) ^ A := h _ (hm a ha)
    _ ≤ |C| * hI (T a) ^ (max A 0) := mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _))
      (by positivity) (abs_nonneg _)
    _ ≤ |C| * (max c 1 * hI a) ^ (max A 0) := by gcongr
    _ = _ := by rw [Real.mul_rpow h3.le (by linarith), mul_assoc]
theorem moderateGrowth_sub_const_mul {F F' : UnitaryConverseTheorem.GLAdeles K n → ℂ} (hF : HasLocallyUniformModerateGrowth F) (hF' : HasLocallyUniformModerateGrowth F') (c : ℂ) : HasLocallyUniformModerateGrowth fun a => F a - c * F' a := fun Ω hΩ => by
  obtain ⟨C, A, h⟩ := hF Ω hΩ
  obtain ⟨C', A', h'⟩ := hF' Ω hΩ
  refine ⟨|C| + ‖c‖ * |C'|, max A A', fun a ha => ?_⟩
  have h1 := hI_one a
  have e1 : hI a ^ A ≤ hI a ^ max A A' := Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)
  have e2 : hI a ^ A' ≤ hI a ^ max A A' := Real.rpow_le_rpow_of_exponent_le h1 (le_max_right _ _)
  have p : 0 ≤ hI a ^ A := by positivity
  have p' : 0 ≤ hI a ^ A' := by positivity
  calc ‖F a - c * F' a‖ ≤ ‖F a‖ + ‖c‖ * ‖F' a‖ := by simpa using norm_sub_le (F a) (c * F' a)
    _ ≤ |C| * hI a ^ max A A' + ‖c‖ * (|C'| * hI a ^ max A A') := by
      gcongr
      · exact (h a ha).trans (mul_le_mul (le_abs_self _) e1 p (abs_nonneg _))
      · exact (h' a ha).trans (mul_le_mul (le_abs_self _) e2 p' (abs_nonneg _))
    _ = _ := by ring
theorem moderateGrowth_comp_upperLeftEmbedding {F : G K (n + 1) → ℂ} (hF : HasLocallyUniformModerateGrowth F) : HasLocallyUniformModerateGrowth fun h : G K n => F (em n.le_succ h) := by
  refine moderateGrowth_comp (fun Ω hΩ => ⟨emb n.le_succ '' Ω, hΩ.image (emb_cont _), fun a ha => ?_⟩) (hI_em n.le_succ) hF
  rw [em_snd]; exact ⟨_, ha, rfl⟩
theorem moderateGrowth_comp_transposeInverse {F : G K n → ℂ} (hF : HasLocallyUniformModerateGrowth F) : HasLocallyUniformModerateGrowth fun h : G K n => F (iT h) := by
  refine moderateGrowth_comp (fun Ω hΩ => ⟨finiteTransposeInverse '' Ω, hΩ.image continuous_finiteTransposeInverse, fun a ha => ?_⟩) height_transposeInverse_le hF
  rw [snd_transposeInverse]; exact ⟨_, ha, rfl⟩
theorem ser_fix {U : Subgroup (RankinSelbergTheory.GF K (n + 1))} {A : G K (n + 1) → ℂ} (hU : Fix U A) : Fix U (ser A) := fun u hu g => by
  have : IsTranslateMultiple ((1, u) : G K (n + 1)) 1 A A := fun z => by rw [one_mul]; exact hU u hu z
  rw [this.whittakerSeries_mul_right_of_translate, one_mul]
theorem fU_au_modG_and_exists_open_fix (hC : Conv) (hn : 1 ≤ n) {A B : G K (n + 1) → ℂ} (gA : IsGaugeBounded true A) (gB : IsGaugeBounded false (UnitaryConverseTheorem.Cp.dualWhittaker₃ B)) (C : ℂ) :
    Au (fU C A B) ∧ HasLocallyUniformModerateGrowth (fU C A B) ∧ ∃ U : Subgroup (RankinSelbergTheory.GF K n), IsOpen (U : Set (RankinSelbergTheory.GF K n)) ∧ Fix U (fU C A B) := by
  obtain ⟨-, c1, m1⟩ := hC K n hn true A gA
  obtain ⟨-, c2, m2⟩ := hC K n hn false _ gB
  have e1 := _root_.RankinSelbergTheory.C2.em_cont (F := K) n.le_succ
  obtain ⟨U₁, o₁, f₁⟩ := gA.lev
  obtain ⟨U₂, o₂, f₂⟩ := gB.lev
  have f₁' := ser_fix f₁
  have f₂' := ser_fix f₂
  refine ⟨⟨(c1.comp e1).sub (continuous_const.mul (c2.comp (_root_.RankinSelbergTheory.continuous_adelicInvTranspose.comp e1))), fun γ g => ?_⟩, ?_, ?_⟩
  · have e : iT (em n.le_succ (rationalToAdelicGL₄ K _ γ)) = em n.le_succ (rationalToAdelicGL₄ K _ (_root_.RankinSelbergTheory.rationalInverseTranspose γ)) := by
      rw [_root_.RankinSelbergTheory.RootExchange₂.iT_em_comm, _root_.RankinSelbergTheory.iT_ratG]
    simp only [fU, map_mul, _root_.RankinSelbergTheory.adelicInvTranspose_mul]
    rw [ser_rat (left_invariant_rowGrp_of_gau gA), e, ser_rat (left_invariant_rowGrp_of_gau gB)]
  · have := moderateGrowth_sub_const_mul (moderateGrowth_comp_upperLeftEmbedding m1) (moderateGrowth_comp_upperLeftEmbedding (moderateGrowth_comp_transposeInverse m2)) C
    refine fun Ω hΩ => ?_
    obtain ⟨c, A', h⟩ := this Ω hΩ
    refine ⟨c, A', fun a ha => ?_⟩
    have := h a ha
    simpa [fU, _root_.RankinSelbergTheory.RootExchange₂.iT_em_comm] using this
  · refine ⟨U₁.comap (emb n.le_succ) ⊓ U₂.comap ((emb n.le_succ).comp finiteTransposeInverse), ?_, fun u hu g => ?_⟩
    · exact (o₁.preimage (emb_cont n.le_succ)).inter (o₂.preimage ((emb_cont n.le_succ).comp continuous_finiteTransposeInverse))
    · have a1 : emb n.le_succ u ∈ U₁ := hu.1
      have a2 : emb n.le_succ (finiteTransposeInverse u) ∈ U₂ := hu.2
      have e2 : iT (em n.le_succ ((1, u) : G K n)) = (1, emb n.le_succ (finiteTransposeInverse u)) := by
        rw [_root_.RankinSelbergTheory.RootExchange₂.iT_em_comm, transposeInverse_one_mk, em_one]
      simp only [fU, map_mul, _root_.RankinSelbergTheory.adelicInvTranspose_mul]
      rw [e2, em_one, f₁' _ a1, f₂' _ a2]
end UnitaryConverseTheorem.Cp.WhittakerSeries
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.WhittakerSeries
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct)
open RankinSelbergTheory (em iT ad χb PartialWhittakerCoefficient pW IsRationalFundamentalDomain Au IsSmoothBoundedCuspidal Fix Adm Fac)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem sc_bd {φ : G K n → ℂ} (h : IsSmoothBoundedCuspidal φ) : ∃ B, ∀ g, ‖φ g‖ ≤ B := by
  obtain ⟨B, hB⟩ := h.bd 0
  refine ⟨B, fun g => ?_⟩
  have := hB 0 le_rfl g
  rw [norm_iteratedFDeriv_zero] at this
  have e1 : RankinSelbergTheory.uI (1 : RankinSelbergTheory.ArchimedeanMatrixAlgebra₂ K n) = 1 := by
    have := _root_.RankinSelbergTheory.L2.unitOf_archimedeanMatrix (K := K) (n := n) 1
    rwa [map_one] at this
  have e : RankinSelbergTheory.lc φ g 1 = φ g := by
    rw [RankinSelbergTheory.lc, e1]
    exact congrArg φ (mul_one g)
  rwa [e] at this
variable {μ : Measure (G K n)}
theorem fd_mulR [μ.IsHaarMeasure] {D : Set (G K n)} (hD : IsRationalFundamentalDomain n μ D) (T : G K n) : IsRationalFundamentalDomain n μ ((· * T) ⁻¹' D) := by
  have := _root_.RankinSelbergTheory.L2.haar_right μ
  exact IsFundamentalDomain.preimage_of_equiv hD (measurePreserving_mul_right μ T).quasiMeasurePreserving (e := id)
    Function.bijective_id (fun g x => by show g.1 * x * T = g.1 * (x * T); rw [mul_assoc])
theorem measurePreserving_transposeInverse [μ.IsHaarMeasure] : MeasurePreserving (iT : G K n → G K n) μ μ :=
  ⟨_root_.RankinSelbergTheory.continuous_adelicInvTranspose.measurable, _root_.RankinSelbergTheory.L2.map_haar_inverseTranspose μ⟩
theorem fundamentalDomain_preimage_transposeInverse [μ.IsHaarMeasure] {D : Set (G K n)} (hD : IsRationalFundamentalDomain n μ D) : IsRationalFundamentalDomain n μ (iT ⁻¹' D) := by
  have hi : Function.Involutive fun γ : RankinSelbergTheory.ΓR K n n => (⟨iT γ.1, (_root_.RankinSelbergTheory.L2.mem_iff_iT_mem _).1 γ.2⟩ : RankinSelbergTheory.ΓR K n n) :=
    fun γ => Subtype.ext (_root_.RankinSelbergTheory.adelicInvTranspose_adelicInvTranspose _)
  exact IsFundamentalDomain.preimage_of_equiv hD measurePreserving_transposeInverse.quasiMeasurePreserving hi.bijective
    (fun g x => by show iT (iT g.1 * x) = g.1 * iT x; rw [_root_.RankinSelbergTheory.adelicInvTranspose_mul, _root_.RankinSelbergTheory.adelicInvTranspose_adelicInvTranspose])
theorem cpow_inv {a : ℝ} (ha : 0 < a) (z : ℂ) : ((a⁻¹ : ℝ) : ℂ) ^ (-z) = (a : ℂ) ^ z := by
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg ha.le]; exact Real.pi_pos.ne),
    Complex.cpow_neg, inv_inv]
theorem ortho (hU : Unfolding₂) (hM : MellinInversion) (hn : 1 ≤ n) [hμ : μ.IsHaarMeasure] {D DN : Set (G K n)} (hD : IsRationalFundamentalDomain n μ D) (hDN : IsRationalFundamentalDomain 0 μ DN)
    {A B : G K (n + 1) → ℂ} (gA : IsGaugeBounded true A) (gB : IsGaugeBounded false (UnitaryConverseTheorem.Cp.dualWhittaker₃ B)) {φ Wd : G K n → ℂ} (hφ : IsSmoothBoundedCuspidal φ)
    (hW : PartialWhittakerCoefficient (χb K false) 1 φ = Wd) {C : ℂ} {I : ℂ → ℂ} {x₁ : ℝ} (hI : Differentiable ℂ I) (hP : RankinSelbergTheory.Poly I)
    (hE : ∀ s : ℂ, x₁ < s.re → I s = ∫ h in DN, A (em n.le_succ h) * Wd h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = C * ∫ h in DN, UnitaryConverseTheorem.Cp.dualWhittaker₃ B (em n.le_succ h) * UnitaryConverseTheorem.Cp.dualWhittaker₃ Wd h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ)
    (θ : ℝ → ℂ) (hθ : Continuous θ) (hθ' : HasCompactSupport θ) :
    IntegrableOn (fun h => fU C A B h * φ h * θ (Real.log (ad h))) D μ ∧
      ∫ h in D, fU C A B h * φ h * θ (Real.log (ad h)) ∂μ = 0 := by
  obtain ⟨hiT, -, -, hinv⟩ := _root_.RankinSelbergTheory.L2.inv K n φ hφ
  obtain ⟨B₀, hB⟩ := sc_bd hφ
  have hD' := fundamentalDomain_preimage_transposeInverse hD
  obtain ⟨a₁, -, u₁⟩ := hU K n hn true A gA μ D DN hμ hD hDN
  obtain ⟨a₂, -, u₂⟩ := hU K n hn false (UnitaryConverseTheorem.Cp.dualWhittaker₃ B) gB μ _ DN hμ hD' hDN
  have hWt : PartialWhittakerCoefficient (χb K true) 1 (RankinSelbergTheory.ti φ) = UnitaryConverseTheorem.Cp.dualWhittaker₃ Wd := funext fun g => by
    rw [UnitaryConverseTheorem.Cp.dualWhittaker₃, ← hW]; exact (hinv false g).1
  have hM' := hM (G K n) (μ.restrict D) (fun h => ser A (em n.le_succ h) * φ h)
    (fun h => C * ser (UnitaryConverseTheorem.Cp.dualWhittaker₃ B) (iT (em n.le_succ h)) * φ h) ad I (max (max a₁ a₂) x₁)
    _root_.RankinSelbergTheory.ad_cont.measurable _root_.RankinSelbergTheory.ad_pos hI hP ?_ ?_ θ hθ hθ'
  · have e : (fun h => fU C A B h * φ h * θ (Real.log (ad h))) = fun h => (ser A (em n.le_succ h) * φ h -
        C * ser (UnitaryConverseTheorem.Cp.dualWhittaker₃ B) (iT (em n.le_succ h)) * φ h) * θ (Real.log (ad h)) := funext fun h => by
      simp only [fU]; ring
    rw [e]
    exact hM'
  · intro s hs
    have h1 : a₁ < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hs
    have h2 : x₁ < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    have t := u₁ φ hφ.toAu ⟨B₀, hB⟩ s h1
    refine ⟨t.1, (hE s h2).1.trans ?_⟩
    have t2 := t.2
    simp only [Bool.not_true, hW] at t2
    exact t2.symm
  · intro s hs
    have e1 : (1 - s).re = 1 - s.re := by simp
    have h0 := lt_of_le_of_lt (le_max_left _ _) (show max (max a₁ a₂) x₁ < (1 - s).re by rw [e1]; linarith)
    have h1 : a₂ < (1 - s).re := lt_of_le_of_lt (le_max_right _ _) h0
    have h2 : x₁ < (1 - s).re := lt_of_le_of_lt (le_max_right _ _) (show max (max a₁ a₂) x₁ < (1 - s).re by rw [e1]; linarith)
    have t := u₂ (RankinSelbergTheory.ti φ) hiT.toAu ⟨B₀, fun h => hB _⟩ (1 - s) h1
    have t2 := t.2
    simp only [Bool.not_false, hWt] at t2
    have em' : MeasurableEmbedding (iT : G K n → G K n) := _root_.RankinSelbergTheory.L2.iTE.toHomeomorph.measurableEmbedding
    set F : G K n → ℂ := fun h => ser (UnitaryConverseTheorem.Cp.dualWhittaker₃ B) (em n.le_succ h) * RankinSelbergTheory.ti φ h * (ad h : ℂ) ^ (1 - s - 1 / 2) with hF
    have e0 : (iT : G K n → G K n) ⁻¹' (iT ⁻¹' D) = D := by ext x; simp [_root_.RankinSelbergTheory.adelicInvTranspose_adelicInvTranspose]
    have i1 : IntegrableOn (F ∘ iT) (iT ⁻¹' (iT ⁻¹' D)) μ := (measurePreserving_transposeInverse.integrableOn_comp_preimage em').2 t.1
    have i2 : ∫ x in iT ⁻¹' (iT ⁻¹' D), F (iT x) ∂μ = ∫ y in iT ⁻¹' D, F y ∂μ := measurePreserving_transposeInverse.setIntegral_preimage_emb em' F _
    rw [e0] at i1 i2
    have e : (fun h => C * ser (UnitaryConverseTheorem.Cp.dualWhittaker₃ B) (iT (em n.le_succ h)) * φ h * (ad h : ℂ) ^ (s - 1 / 2)) = fun h => C * F (iT h) :=
      funext fun h => by
        have e2 : (1 - s - 1 / 2 : ℂ) = -(s - 1 / 2) := by ring
        simp only [hF, RankinSelbergTheory.ti, _root_.RankinSelbergTheory.adelicInvTranspose_adelicInvTranspose, _root_.RankinSelbergTheory.absDet_adelicInvTranspose, ← _root_.RankinSelbergTheory.RootExchange₂.iT_em_comm, e2, cpow_inv (_root_.RankinSelbergTheory.ad_pos h)]
        ring
    rw [e]
    refine ⟨Integrable.const_mul i1 C, ?_⟩
    rw [integral_const_mul, i2, t2]
    have := (hE (1 - s) h2).2
    rwa [sub_sub_cancel] at this
end UnitaryConverseTheorem.Cp.WhittakerSeries
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.WhittakerSeries
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂ cp_jF_snd localComponent_finiteEmbedding_of_ne₂)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb)
open SymplecticTransfer (rt rightTranslate_apply₂ rightTranslate_one₃ rightTranslate_mul₂)
open RankinSelbergTheory (em iT ad χb PartialWhittakerCoefficient pW IsRationalFundamentalDomain Au IsSmoothBoundedCuspidal Fix Adm Fac)
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem rightTranslate_pureTensorWhittaker (w : RankinSelbergTheory.ArchimedeanGL₃ K n → ℂ) (W : ∀ v : AdelicSymplecticBasics.Pl K, GLv (Fin n) v → ℂ) (a : RankinSelbergTheory.GF K n) :
    rt ((1, a) : G K n) (pW w W) = pW w fun v => rt (cp v a) (W v) := funext fun g => by
  simp only [rightTranslate_apply₂, pW, Prod.fst_mul, Prod.snd_mul, mul_one, map_mul]
theorem admissibleFamily_rightTranslate {π : Cusp K (Fin n)} {W : ∀ v : AdelicSymplecticBasics.Pl K, GLv (Fin n) v → ℂ} (h : Adm false π W) (a : RankinSelbergTheory.GF K n) :
    Adm false π fun v => rt (cp v a) (W v) := by
  refine ⟨fun v => _root_.RankinSelbergTheory.rightTranslate_mem_whittakerModel (h.1 v) _, (h.2.and (eventually_localComponent_mem_integral₂ a)).mono fun v c => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := c
  refine ⟨?_, fun k hk g => ?_⟩
  · simp only [rightTranslate_apply₂, one_mul]
    have := h2 _ h3 1
    rw [one_mul] at this
    exact this.trans h1
  · simp only [rightTranslate_apply₂]
    rw [mul_assoc, h2 _ (mul_mem hk h3), h2 _ h3]
theorem whittakerCoefficient_rightTranslate (χ) (k : ℕ) (g : G K n) (φ : G K n → ℂ) : PartialWhittakerCoefficient χ k (rt g φ) = rt g (PartialWhittakerCoefficient χ k φ) := funext fun h => by
  simp only [RankinSelbergTheory.PartialWhittakerCoefficient, rightTranslate_apply₂, mul_assoc]
def PureWhittakerCuspForms (π : Cusp K (Fin n)) (w : RankinSelbergTheory.ArchimedeanGL₃ K n → ℂ) : Set (G K n → ℂ) :=
  {φ | φ ∈ π.1 ∧ IsSmoothBoundedCuspidal φ ∧ ∃ (x : RankinSelbergTheory.ArchimedeanGL₃ K n) (W : ∀ v : AdelicSymplecticBasics.Pl K, GLv (Fin n) v → ℂ), Adm false π W ∧
    PartialWhittakerCoefficient (χb K false) 1 (rt ((x, 1) : G K n) φ) = pW w W}
theorem rightTranslate_mem_stable_subspace {π : Cusp K (Fin n)} {w φ} (h : φ ∈ PureWhittakerCuspForms π w) (g : G K n) : rt g φ ∈ PureWhittakerCuspForms π w := by
  obtain ⟨h1, h2, x, W, a, e⟩ := h
  refine ⟨π.rinv _ _ h1, _root_.RankinSelbergTheory.L2.smoothCuspidal_rightTranslate h2 g, x * g.1⁻¹, _, admissibleFamily_rightTranslate a g.2, ?_⟩
  rw [← rightTranslate_pureTensorWhittaker, ← e, ← whittakerCoefficient_rightTranslate, ← rightTranslate_mul₂, ← rightTranslate_mul₂]
  congr 2
  exact Prod.ext (by simp) (by simp)
theorem St_ne (hn : 0 < n) {π : Cusp K (Fin n)} (u : π.Unitary) {w : RankinSelbergTheory.ArchimedeanGL₃ K n → ℂ} (w0 : w ≠ 0) (hF : Fac false π w) :
    ∃ φ ∈ PureWhittakerCuspForms π w, φ ≠ 0 := by
  obtain ⟨W, a, h1⟩ := _root_.RankinSelbergTheory.CuspidalMatrixCoefficients.ex_one (b := false) (π := π) fun v =>
    _root_.RankinSelbergTheory.C4.ψf v ▸ (_root_.RankinSelbergTheory.C4.gw _root_.RankinSelbergTheory.Main.facEx hn u v).inv
  obtain ⟨φ, m, s, e⟩ := hF W a
  obtain ⟨x, hx⟩ := Function.ne_iff.1 w0
  refine ⟨φ, ⟨m, s, 1, W, a, ?_⟩, fun e0 => ?_⟩
  · rw [show ((1, 1) : G K n) = 1 from rfl, rightTranslate_one₃]; exact e
  · have := congrFun e ((x, 1) : G K n)
    rw [e0] at this
    simp [pW, RankinSelbergTheory.PartialWhittakerCoefficient, h1] at this
    exact hx this.symm
end gen
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
variable {k : Fld} [NumberField k] {n : ℕ}
theorem simpleSupercuspidal_character_one {v : AutomorphicTensorProduct.Pl k} (t : SimpleTraceFormula.SimpleSupercuspidalType v n) : t.χ 1 = 1 := t.one.self_of_nhds
theorem upperLeftBlock_one₂ {v : AutomorphicTensorProduct.Pl k} : ul (1 : GLv (Fin (n + 1)) v) = 1 :=
  _root_.RankinSelbergTheory.RootExchange₂.toGL_eq' (Matrix.ext fun i j => by simp [Matrix.one_apply, Fin.castSucc_inj])
theorem upperLeftBlock_embedding {v : AutomorphicTensorProduct.Pl k} (j : GLv (Fin n) v) : ul (emb n.le_succ j) = j :=
  _root_.RankinSelbergTheory.RootExchange₂.toGL_eq' (Matrix.ext fun a b => by
    rw [Matrix.submatrix_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, dif_pos ⟨a.2, b.2⟩]; rfl)
theorem inv_residueCard_pow_nonneg₂ (v : AutomorphicTensorProduct.Pl k) (r : ℕ) : 0 ≤ (SymplecticTransfer.qv v)⁻¹ ^ r :=
  pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
theorem emb_K {v : AutomorphicTensorProduct.Pl k} {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {ω f} (L : RamifiedLocalData t ω f) {j} (hj : j ∈ t.J) : emb n.le_succ j ∈ L.K' := by
  have h : emb n.le_succ j ∈ (L.K' : Set _) := by
    rw [L.hK]
    have e1 : ∀ i : Fin n, (emb n.le_succ j).val i.castSucc (Fin.last n) = 0 := fun i => by
      rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, dif_neg (by simp), Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne]
    have e2 : ∀ i : Fin n, (emb n.le_succ j).val (Fin.last n) i.castSucc = 0 := fun i => by
      rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, dif_neg (by simp), Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne']
    have e3 : (emb n.le_succ j).val (Fin.last n) (Fin.last n) = 1 := by
      rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, dif_neg (by simp), Matrix.one_apply_eq]
    refine ⟨⟨j, hj, Matrix.ext fun a b => ?_⟩, fun i => ⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.submatrix_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, dif_pos ⟨a.2, b.2⟩]; rfl
    · rw [e1, norm_zero]; exact inv_residueCard_pow_nonneg₂ v _
    · rw [e2, norm_zero]; exact inv_residueCard_pow_nonneg₂ v _
    · rw [e3, sub_self, norm_zero]; exact inv_residueCard_pow_nonneg₂ v _
  exact h
variable {D : Dat k n} (L : D.L)
def cK (y : G k (n + 1)) : ℂ := ∏ u ∈ D.S, ((D.t u).χ (ul (cp u y.2)))⁻¹
theorem globalWhittakerProduct_translate_of_inRamifiedLevel (b W ξ) {y : G k (n + 1)} (hy : InRamifiedLevel L y) :
    IsTranslateMultiple y (cK (D := D) y) (GlobalWhittakerProduct₂ L b W ξ) (GlobalWhittakerProduct₂ L b (rt y.1 W) (rt y.2 ξ)) := fun z => by
  have h : ∀ u ∈ D.S, (L u).w b (cp u (z * y).2) = ((D.t u).χ (ul (cp u y.2)))⁻¹ * (L u).w b (cp u z.2) := fun u hu => by
    rw [Prod.snd_mul, map_mul]; exact (L u).rk b _ (hy u hu) _
  simp only [GlobalWhittakerProduct₂, cK]
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib]
  simp only [rightTranslate_apply₂, Prod.fst_mul, Prod.snd_mul]
  ring
theorem globalWhittakerProduct_translate_archimedean₂ (b W ξ) (x : RankinSelbergTheory.ArchimedeanGL₃ k n) : IsTranslateMultiple (em n.le_succ ((x, 1) : G k n)) 1 (GlobalWhittakerProduct₂ L b W ξ)
    (GlobalWhittakerProduct₂ L b (rt (em n.le_succ ((x, 1) : G k n)).1 W) ξ) := fun z => by
  have e : (z * em n.le_succ ((x, 1) : G k n)).2 = z.2 := by rw [Prod.snd_mul, em_fst, mul_one]
  simp only [GlobalWhittakerProduct₂, e, one_mul]
  rfl
theorem globalWhittakerProduct_translate_typeSubgroup (b W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) {v : AutomorphicTensorProduct.Pl k} (hv : v ∈ D.S) {j} (hj : j ∈ (D.t v).J) :
    IsTranslateMultiple (em n.le_succ (finitePlaceEmbeddingGL v j)) ((D.t v).χ j)⁻¹ (GlobalWhittakerProduct₂ L b W ξ) (GlobalWhittakerProduct₂ L b W ξ) := by
  have ey : em n.le_succ (finitePlaceEmbeddingGL v j) = (1, emb n.le_succ (finitePlaceEmbeddingGL v j).2) := by rw [← UnitaryConverseTheorem.one_prod_finiteEmbedding_snd, em_one]
  have hc : ∀ (u : AutomorphicTensorProduct.Pl k) (a : GL (Fin n) (FiniteAdeles₄ k)), cp u (emb n.le_succ a) = emb n.le_succ (cp u a) := fun u a =>
    _root_.RankinSelbergTheory.RootExchange₂.emb_map (ev u) n.le_succ a
  have h1 : ∀ u, u ≠ v → cp u (emb n.le_succ (finitePlaceEmbeddingGL v j).2) = 1 := fun u hu => by rw [hc, localComponent_finiteEmbedding_of_ne₂ hu, map_one]
  have h2 : cp v (emb n.le_succ (finitePlaceEmbeddingGL v j).2) = emb n.le_succ j := by rw [hc, cp_jF_snd]
  have hK : InRamifiedLevel L (em n.le_succ (finitePlaceEmbeddingGL v j)) := fun u hu => by
    rw [ey]
    by_cases e : u = v
    · subst e; rw [show _ = cp u (emb n.le_succ (finitePlaceEmbeddingGL u j).2) from rfl, h2]; exact emb_K (L u) hj
    · rw [show _ = cp u (emb n.le_succ (finitePlaceEmbeddingGL v j).2) from rfl, h1 u e]; exact one_mem _
  have t := globalWhittakerProduct_translate_of_inRamifiedLevel L b W ξ hK
  have e1 : rt (em n.le_succ (finitePlaceEmbeddingGL v j)).1 W = W := by rw [ey]; exact rightTranslate_one₃ W
  have e2 : rt (em n.le_succ (finitePlaceEmbeddingGL v j)).2 ξ = ξ := by
    refine (UnitaryConverseTheorem.rt_congr_off_finset (P := LocalWhittakerSpaces D.φ) hξ (h' := 1) fun u hu => ?_).trans (rightTranslate_one₃ ξ)
    rw [ey, map_one]
    exact h1 u fun e => hu (e ▸ hv)
  have e3 : cK (D := D) (em n.le_succ (finitePlaceEmbeddingGL v j)) = ((D.t v).χ j)⁻¹ := by
    rw [cK, ey, Finset.prod_eq_single_of_mem v hv]
    · show ((D.t v).χ (ul (cp v (emb n.le_succ (finitePlaceEmbeddingGL v j).2))))⁻¹ = _
      rw [h2, upperLeftBlock_embedding]
    · intro u hu e
      show ((D.t u).χ (ul (cp u (emb n.le_succ (finitePlaceEmbeddingGL v j).2))))⁻¹ = 1
      rw [h1 u e, upperLeftBlock_one₂, simpleSupercuspidal_character_one, inv_one]
  rw [e1, e2, e3] at t
  exact t
end UnitaryConverseTheorem.Cp.WhittakerSeries
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.WhittakerSeries
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct)
open SymplecticTransfer (rt rightTranslate_apply₂ rightTranslate_one₃)
open RankinSelbergTheory (em iT ad χb PartialWhittakerCoefficient pW IsRationalFundamentalDomain Au IsSmoothBoundedCuspidal Fix Adm Fac)
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem summable_whittakerSeries (hC : Conv) (hn : 1 ≤ n) {b} {W : G K (n + 1) → ℂ} (g : IsGaugeBounded b W) (x) :
    Summable fun q : RationalUnipotentQuotient K n => W (em n.le_succ (rationalToAdelicGL₄ K _ q.out) * x) := by
  obtain ⟨s, hs⟩ := (hC K n hn b W g).1
  exact Summable.of_norm ⟨s x, (tendstoLocallyUniformlyOn_univ.2 hs).tendsto_at (Set.mem_univ x)⟩
theorem ser_add {A A' : G K (n + 1) → ℂ} {x} (h : Summable fun q : RationalUnipotentQuotient K n => A (em n.le_succ (rationalToAdelicGL₄ K _ q.out) * x))
    (h' : Summable fun q : RationalUnipotentQuotient K n => A' (em n.le_succ (rationalToAdelicGL₄ K _ q.out) * x)) : ser (A + A') x = ser A x + ser A' x :=
  h.tsum_add h'
theorem fU_add_add (hC : Conv) (hn : 1 ≤ n) {A₁ A₂ B₁ B₂ : G K (n + 1) → ℂ} (a₁ : IsGaugeBounded true A₁) (a₂ : IsGaugeBounded true A₂)
    (b₁ : IsGaugeBounded false (UnitaryConverseTheorem.Cp.dualWhittaker₃ B₁)) (b₂ : IsGaugeBounded false (UnitaryConverseTheorem.Cp.dualWhittaker₃ B₂)) (C : ℂ) (h : G K n) :
    fU C (A₁ + A₂) (B₁ + B₂) h = fU C A₁ B₁ h + fU C A₂ B₂ h := by
  have e : UnitaryConverseTheorem.Cp.dualWhittaker₃ (B₁ + B₂) = UnitaryConverseTheorem.Cp.dualWhittaker₃ B₁ + UnitaryConverseTheorem.Cp.dualWhittaker₃ B₂ := rfl
  simp only [fU, e]
  rw [ser_add (summable_whittakerSeries hC hn a₁ _) (summable_whittakerSeries hC hn a₂ _), ser_add (summable_whittakerSeries hC hn b₁ _) (summable_whittakerSeries hC hn b₂ _)]
  ring
theorem ser_smul (c : ℂ) (A : G K (n + 1) → ℂ) (x) : ser (c • A) x = c * ser A x := tsum_mul_left
theorem fU_smul_smul (c C : ℂ) (A B : G K (n + 1) → ℂ) (h : G K n) : fU C (c • A) (c • B) h = c * fU C A B h := by
  have e : UnitaryConverseTheorem.Cp.dualWhittaker₃ (c • B) = c • UnitaryConverseTheorem.Cp.dualWhittaker₃ B := rfl
  simp only [fU, e, ser_smul]
  ring
end gen
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n} (L : D.L)
theorem globalWhittakerProduct_add₂ (b W ξ ξ') : GlobalWhittakerProduct₂ L b W (ξ + ξ') = GlobalWhittakerProduct₂ L b W ξ + GlobalWhittakerProduct₂ L b W ξ' := funext fun g => by
  simp only [GlobalWhittakerProduct₂, Pi.add_apply]; ring
theorem globalWhittakerProduct_smul₂ (b W) (c : ℂ) (ξ) : GlobalWhittakerProduct₂ L b W (c • ξ) = c • GlobalWhittakerProduct₂ L b W ξ := funext fun g => by
  simp only [GlobalWhittakerProduct₂, Pi.smul_apply, smul_eq_mul]; ring
theorem globalWhittakerProduct_zero₂ (b W) : GlobalWhittakerProduct₂ L b W 0 = 0 := funext fun g => by simp [GlobalWhittakerProduct₂]
theorem orth_St (hU : Unfolding₂) (hM : MellinInversion) (hn : 1 ≤ n) {μ : Measure (G k n)} [hμ : μ.IsHaarMeasure] {Dn DN : Set (G k n)}
    (hDn : IsRationalFundamentalDomain n μ Dn) (hDN : IsRationalFundamentalDomain 0 μ DN) {W} (hW : W ∈ D.𝒲) {ξ} (gA : ∀ W ∈ D.𝒲, IsGaugeBounded true (GlobalWhittakerProduct₂ L true W ξ))
    (gB : ∀ W ∈ D.𝒲, IsGaugeBounded false (UnitaryConverseTheorem.Cp.dualWhittaker₃ (GlobalWhittakerProduct₂ L false W ξ))) {π : Cusp k (Fin n)} {w : RankinSelbergTheory.ArchimedeanGL₃ k n → ℂ} {C : ℂ}
    (hE : ∀ W ∈ D.𝒲, ∀ W', Adm false π W' → ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ RankinSelbergTheory.Poly I ∧ ∀ s : ℂ, x₁ < s.re →
      I s = ∫ h in DN, GlobalWhittakerProduct₂ L true W ξ (em n.le_succ h) * pW w W' h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = C * ∫ h in DN, UnitaryConverseTheorem.Cp.dualWhittaker₃ (GlobalWhittakerProduct₂ L false W ξ) (em n.le_succ h) * UnitaryConverseTheorem.Cp.dualWhittaker₃ (pW w W') h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ)
    {φ} (hφ : φ ∈ PureWhittakerCuspForms π w) (θ : ℝ → ℂ) (hθ : Continuous θ) (hθ' : HasCompactSupport θ) :
    IntegrableOn (fun h => fU C (GlobalWhittakerProduct₂ L true W ξ) (GlobalWhittakerProduct₂ L false W ξ) h * φ h * θ (Real.log (ad h))) Dn μ ∧
      ∫ h in Dn, fU C (GlobalWhittakerProduct₂ L true W ξ) (GlobalWhittakerProduct₂ L false W ξ) h * φ h * θ (Real.log (ad h)) ∂μ = 0 := by
  obtain ⟨-, s, x, W', a, e⟩ := hφ
  have := _root_.RankinSelbergTheory.L2.haar_right μ
  set T : G k n := (x, 1) with hT
  have hW₁ : rt (em n.le_succ T).1 W ∈ D.𝒲 := D.fam.rt W hW _
  obtain ⟨I, x₁, hI, hP, hE'⟩ := hE _ hW₁ W' a
  set c := Real.log (ad T) with hc
  have hθ₂ : HasCompactSupport fun t => θ (t + c) := hθ'.comp_homeomorph (Homeomorph.addRight c)
  have core := ortho hU hM hn (fd_mulR hDn T) hDN (gA _ hW₁) (gB _ hW₁) (_root_.RankinSelbergTheory.L2.smoothCuspidal_rightTranslate s T) e hI hP hE'
    (fun t => θ (t + c)) (hθ.comp (continuous_id.add continuous_const)) hθ₂
  set Ψ : G k n → ℂ := fun h => fU C (GlobalWhittakerProduct₂ L true W ξ) (GlobalWhittakerProduct₂ L false W ξ) h * φ h * θ (Real.log (ad h)) with hΨ
  have e1 : ∀ h, Ψ (h * T) = fU C (GlobalWhittakerProduct₂ L true (rt (em n.le_succ T).1 W) ξ) (GlobalWhittakerProduct₂ L false (rt (em n.le_succ T).1 W) ξ) h *
      rt T φ h * θ (Real.log (ad h) + c) := fun h => by
    have f1 : fU C (GlobalWhittakerProduct₂ L true W ξ) (GlobalWhittakerProduct₂ L false W ξ) (h * T) = 1 * fU C (GlobalWhittakerProduct₂ L true (rt (em n.le_succ T).1 W) ξ)
        (GlobalWhittakerProduct₂ L false (rt (em n.le_succ T).1 W) ξ) h := fU_mul_right_of_TR (globalWhittakerProduct_translate_archimedean₂ L true W ξ x) (globalWhittakerProduct_translate_archimedean₂ L false W ξ x) h
    simp only [hΨ, rightTranslate_apply₂]
    rw [f1, one_mul, _root_.RankinSelbergTheory.ad_mul, Real.log_mul (_root_.RankinSelbergTheory.ad_pos h).ne' (_root_.RankinSelbergTheory.ad_pos T).ne']
  have mp := measurePreserving_mul_right μ T
  have me := measurableEmbedding_mulRight T
  have c1 : IntegrableOn (Ψ ∘ (· * T)) ((· * T) ⁻¹' Dn) μ := by
    have : Ψ ∘ (· * T) = fun h => Ψ (h * T) := rfl
    rw [this]
    simp only [e1]
    exact core.1
  refine ⟨(mp.integrableOn_comp_preimage me).1 c1, ?_⟩
  rw [← mp.setIntegral_preimage_emb me Ψ Dn]
  simp only [e1]
  exact core.2
theorem pure_one (hC' : Conv) (hU : Unfolding₂) (hM : MellinInversion) (hS : Spec) (hn : 1 ≤ n) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ))
    (gA : ∀ W ∈ D.𝒲, IsGaugeBounded true (GlobalWhittakerProduct₂ L true W ξ)) (gB : ∀ W ∈ D.𝒲, IsGaugeBounded false (UnitaryConverseTheorem.Cp.dualWhittaker₃ (GlobalWhittakerProduct₂ L false W ξ))) {C : ℂ}
    (hC : ∀ (μ : Measure (G k n)) DN, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN → ∀ π : Cusp k (Fin n), π.Unitary →
      ∃ w : RankinSelbergTheory.ArchimedeanGL₃ k n → ℂ, w ≠ 0 ∧ Fac false π w ∧ ∀ W ∈ D.𝒲, ∀ W', Adm false π W' →
        ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ RankinSelbergTheory.Poly I ∧ ∀ s : ℂ, x₁ < s.re →
      I s = ∫ h in DN, GlobalWhittakerProduct₂ L true W ξ (em n.le_succ h) * pW w W' h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = C * ∫ h in DN, UnitaryConverseTheorem.Cp.dualWhittaker₃ (GlobalWhittakerProduct₂ L false W ξ) (em n.le_succ h) * UnitaryConverseTheorem.Cp.dualWhittaker₃ (pW w W') h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ)
    {W} (hW : W ∈ D.𝒲) : fU C (GlobalWhittakerProduct₂ L true W ξ) (GlobalWhittakerProduct₂ L false W ξ) 1 = 0 := by
  let μ : Measure (G k n) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨hfd, -⟩ := _root_.RankinSelbergTheory.L2.exists_fundamentalDomain_holds k n μ hμ
  obtain ⟨Dn, hDn⟩ := hfd n
  obtain ⟨DN, hDN⟩ := hfd 0
  obtain ⟨v, hv⟩ := D.ne
  obtain ⟨au, mg, lv⟩ := fU_au_modG_and_exists_open_fix hC' hn (gA W hW) (gB W hW) C
  refine congrFun (hS k n hn _ v (D.t v) μ Dn hμ hDn au mg lv (fun j hj h =>
    fU_mul_right_of_TR (globalWhittakerProduct_translate_typeSubgroup L true W hξ hv hj) (globalWhittakerProduct_translate_typeSubgroup L false W hξ hv hj) h) fun π hπ => ?_) 1
  obtain ⟨w, w0, hF, hE⟩ := hC μ DN hμ hDN π ⟨0, by simp, hπ⟩
  obtain ⟨φ, hφ, h0⟩ := St_ne (by omega) ⟨0, by simp, hπ⟩ w0 hF
  exact ⟨PureWhittakerCuspForms π w, ⟨φ, hφ, h0⟩, fun φ hφ => ⟨hφ.1, hφ.2.1, rightTranslate_mem_stable_subspace hφ, fun θ hθ hθ' =>
    orth_St L hU hM hn hDn hDN hW gA gB hE hφ θ hθ hθ'⟩⟩
theorem tUV : SeriesAgreementOfEulerProduct := by
  intro hLoc hGau hConv hUnf hMel hSpec hEul hIn k _ n D L
  obtain ⟨C, hC⟩ := hEul hIn k n D L
  refine ⟨C, ?_⟩
  have hn : 1 ≤ n := le_trans (by norm_num) D.hn
  have hP := (hLoc hIn k n D).1
  have gau := hGau hIn k n D L
  have gA : ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), IsGaugeBounded true (GlobalWhittakerProduct₂ L true W ξ) := fun W hW ξ hξ => (gau W hW ξ hξ true).1
  have gB : ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), IsGaugeBounded false (UnitaryConverseTheorem.Cp.dualWhittaker₃ (GlobalWhittakerProduct₂ L false W ξ)) := fun W hW ξ hξ => (gau W hW ξ hξ false).2
  have gen : ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), fU C (GlobalWhittakerProduct₂ L true W ξ) (GlobalWhittakerProduct₂ L false W ξ) 1 = 0 := fun W hW ξ hξ => by
    refine Pif_ind (P := LocalWhittakerSpaces D.φ) (p := fun ξ => fU C (GlobalWhittakerProduct₂ L true W ξ) (GlobalWhittakerProduct₂ L false W ξ) 1 = 0) (fun xi hxi => ?_) ?_
      (fun x hx y hy a b => ?_) (fun c x hx a => ?_) hξ
    · refine pure_one L hConv hUnf hMel hSpec hn hxi.mem (fun W hW => gA W hW _ hxi.mem) (fun W hW => gB W hW _ hxi.mem) ?_ hW
      intro μ DN hμ hDN π u
      obtain ⟨w, w0, hF, hE⟩ := hC μ DN hμ hDN π u
      exact ⟨w, w0, hF, fun W hW W' a => by
        obtain ⟨I, x₁, h1, h2, h3⟩ := hE W hW xi hxi W' a
        exact ⟨I, x₁, h1, h2, h3⟩⟩
    · have := fU_smul_smul 0 C (0 : G k (n + 1) → ℂ) 0 1
      simp only [smul_zero, zero_mul] at this
      simpa only [globalWhittakerProduct_zero₂] using this
    · rw [globalWhittakerProduct_add₂, globalWhittakerProduct_add₂, fU_add_add hConv hn (gA W hW x hx) (gA W hW y hy) (gB W hW x hx) (gB W hW y hy), a, b, add_zero]
    · rw [globalWhittakerProduct_smul₂, globalWhittakerProduct_smul₂, fU_smul_smul, a, mul_zero]
  intro W hW ξ hξ g hg
  have h0 := gen _ (D.fam.rt W hW g.1) _ (rInv_Pif_of_locFam hP g.2 ξ hξ)
  have a := (globalWhittakerProduct_translate_of_inRamifiedLevel L true W ξ hg).whittakerSeries_mul_right_of_translate 1
  have b := (globalWhittakerProduct_translate_of_inRamifiedLevel L false W ξ hg).translate_tilde.whittakerSeries_mul_right_of_translate 1
  rw [one_mul] at a b
  rw [fU, map_one, _root_.RankinSelbergTheory.adelicInvTranspose_one, sub_eq_zero] at h0
  rw [a, b, h0]
  ring
end UnitaryConverseTheorem.Cp.WhittakerSeries
namespace UnitaryConverseTheorem.Cp
theorem tUV : SeriesAgreementOfEulerProduct := WhittakerSeries.tUV
end UnitaryConverseTheorem.Cp
end
end
