import Gln.Functoriality.TensorProducts.Statements.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.SumsOfFamilies
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.EulerProductNonvanishing
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.StandardCharacterFactors
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.GammaProductConstants
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Gluing
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RealGammaFactors
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.HeckeProductFormula
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.LocalShape
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.GaloisConjugate
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Main
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.TateFactorIdentities
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.InductionParameters
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory.TensorNiceness
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (locR laws_real)
open SymmetricPowerDeduction (RI)
open SymmetricPowerDeduction.Loc (tenP)
open BaseChangeAndInduction (MeromorphicEq gR gC)
open ArchimedeanWhittakerTheory.R (IsDiscreteSeriesBlockData bp cn cZ st Str)
open CyclicBaseChange.C (BlockParityCondition blockRealParameter prC invArchLFactorOfParameters iLR iLC invArchRankinSelbergL)
open CyclicBaseChange.C.ArchimedeanLFactorLemmas (bk bk_of_eq_zero bk_eq_inr_of_pos)
open UnitaryWhittaker.GammaStripBound (sc HasDisjointPairBlocksAt nx bq PairBlockProduct prod_eq_prod_pairBlocks bq_eq_add_half_of_not_sc bq_nx_eq_sub_half nextIndex_val)
open TotallyRealFunctoriality.Rx (Ex ex Bk G tn)
open CompletedLFunctionTheory.GammaProductConstants (multisetGammaFactor₂)
open CompletedLFunctionTheory.In (fR fC)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ tensorRealParameter₂ dimR)
open AdmissibleField.In (tenC)
variable {m n : ℕ}
def P2 (e kk : Fin m → ℕ) : Prop := ∀ i j : Fin m, 0 < kk i → j.val = i.val + 1 → (e i + e j + kk i + 1) % 2 = 0
def bM (e kk : Fin m → ℕ) (c : Fin m → ℂ) : Bk := (Finset.univ.filter fun i => ¬ sc kk i).val.map fun i => (bk e kk c i, e (nx i))
theorem bM_map_fst_eq_blkP (e kk : Fin m → ℕ) (c : Fin m → ℂ) : (bM e kk c).map Prod.fst = blockRealParameter e kk c := by
  rw [bM, Multiset.map_map]; rfl
theorem odd_par (a : ℕ) : (decide (Odd a)).toNat % 2 = a % 2 := by
  rcases Nat.even_or_odd a with h | h
  · simp [Nat.not_odd_iff_even.2 h, Nat.even_iff.1 h]
  · simp [h, Nat.odd_iff.1 h]
theorem blk_prod {e kk : Fin m → ℕ} (h : HasDisjointPairBlocksAt kk) (p : P2 e kk) (c : Fin m → ℂ) (F : ℕ × ℂ → ℂ)
    (hF : ∀ a b u, a % 2 = b % 2 → F (a, u) = F (b, u)) : ∏ i, F (e i, bq kk c i) = ((ex (bM e kk c)).map F).prod := by
  rw [prod_eq_prod_pairBlocks h, ex, bM, Multiset.bind_map, Multiset.map_bind, Multiset.prod_bind]
  show _ = ∏ i ∈ Finset.univ.filter fun i => ¬ sc kk i, ((Ex (bk e kk c i) (e (nx i))).map F).prod
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases s : sc kk i
  · rw [UnitaryWhittaker.GammaStripBound.Gp_eq_one_of_sc _ s, if_neg (not_not.2 s)]
  rw [if_pos s]
  rcases Nat.eq_zero_or_pos (kk i) with z | z
  · rw [UnitaryWhittaker.GammaStripBound.Gp_eq_self_of_eq_zero _ s z, bk_of_eq_zero z, TotallyRealFunctoriality.Rx.Ex_l, Multiset.map_singleton, Multiset.prod_singleton, bq_eq_add_half_of_not_sc _ s, z, hF _ _ _ (odd_par _)]
    simp
  · rw [UnitaryWhittaker.GammaStripBound.Gp_eq_mul_nx_of_pos _ s z, bk_eq_inr_of_pos z, TotallyRealFunctoriality.Rx.Ex_r, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton,
      bq_eq_add_half_of_not_sc _ s, bq_nx_eq_sub_half _ h z, Complex.re_add_im]
    have := p i (nx i) z (nextIndex_val h z)
    rw [hF (e i) (kk i + 1 + e (nx i)) _ (by omega)]
    rfl
theorem prod_realGammaFactor_equiv_tensor_blockParameter {e kk : Fin m → ℕ} {e' kk' : Fin n → ℕ} (h : HasDisjointPairBlocksAt kk) (p : P2 e kk) (h' : HasDisjointPairBlocksAt kk') (p' : P2 e' kk') (c : Fin m → ℂ) (c' : Fin n → ℂ) :
    MeromorphicEq (fun s => ∏ i, ∏ j, gR (e i + e' j) (bq kk c i + bq kk' c' j) s) (multisetGammaFactor₂ (tensorRealParameter₂ (blockRealParameter e kk c) (blockRealParameter e' kk' c'))) := by
  rw [← bM_map_fst_eq_blkP, ← bM_map_fst_eq_blkP]
  refine (MeromorphicEq.of_eq fun s => ?_).trans (CompletedLFunctionTheory.GammaProductConstants.gammaProduct_tensor_blocks _ _)
  have inner : ∀ q : ℕ × ℂ, ∏ j, gR (q.1 + e' j) (q.2 + bq kk' c' j) s =
      ((ex (bM e' kk' c')).map fun q' => gR (q.1 + q'.1) (q.2 + q'.2) s).prod := fun q =>
    blk_prod h' p' c' (fun q' => gR (q.1 + q'.1) (q.2 + q'.2) s) fun a b u hab => CompletedLFunctionTheory.GammaProductConstants.realGammaFactor_eq_of_mod_two_eq (by omega) _ _
  rw [blk_prod h p c (fun q => ∏ j, gR (q.1 + e' j) (q.2 + bq kk' c' j) s)
    (fun a b u hab => Finset.prod_congr rfl fun j _ => CompletedLFunctionTheory.GammaProductConstants.realGammaFactor_eq_of_mod_two_eq (by omega) _ _), tn, TotallyRealFunctoriality.Rx.G_bind]
  refine congrArg _ (Multiset.map_congr rfl fun q _ => ?_)
  rw [inner]
  simp only [G, Multiset.map_map, Function.comp_def, add_zero]
theorem cen_re {e kk : Fin m → ℕ} (h : HasDisjointPairBlocksAt kk) (p : P2 e kk) (c : Fin m → ℂ) {x : ℝ} (hx : x ≠ 0) :
    chR (∑ a, e a) (∑ a, bq kk c a) x = ((blockRealParameter e kk c).map (fR ((SignType.sign x : ℝ) : ℂ) (Real.log |x|))).prod := by
  have sq : ((SignType.sign x : ℝ) : ℂ) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hx with q | q
    · simp [sign_neg q]
    · simp [sign_pos q]
  generalize hε : ((SignType.sign x : ℝ) : ℂ) = ε at sq
  have pw : ∀ a b : ℕ, a % 2 = b % 2 → ε ^ a = ε ^ b := fun a b hab => by
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, pow_add, pow_add, pow_mul, pow_mul, sq, one_pow, one_pow, hab]
  rw [← UnitaryWhittaker.ArchimedeanExponentAgreement.prod_realCharacter _ _ hx, blk_prod h p c (fun q => chR q.1 q.2 x)
    (fun a b u hab => by simp only [CompletedLFunctionTheory.In.realCharacter_eq_sign_pow_mul_exp _ _ hx, hε, pw a b hab]), ← bM_map_fst_eq_blkP, ex, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun q _ => ?_)
  obtain ⟨⟨d | d, y⟩, j⟩ := q
  · simp [TotallyRealFunctoriality.Rx.Ex_l, CompletedLFunctionTheory.In.realCharacter_eq_sign_pow_mul_exp _ _ hx, hε, fR]
  · simp only [TotallyRealFunctoriality.Rx.Ex_r, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton, CompletedLFunctionTheory.In.realCharacter_eq_sign_pow_mul_exp _ _ hx, hε, fR,
      Function.comp, Sum.elim_inr]
    rw [mul_mul_mul_comm, ← pow_add, ← Complex.exp_add, pw _ ((d.1 : ℕ) + 1) (by omega)]
    congr 2; ring
theorem st_ns' {kk : Fin m → ℕ} (h : HasDisjointPairBlocksAt kk) (i : Fin m) : ¬ sc kk (st kk i) := by
  by_cases s : sc kk i
  · rw [st, dif_pos (show ∃ j : Fin m, j.val + 1 = i.val ∧ 0 < kk j from s)]
    intro q
    have := UnitaryWhittaker.GammaStripBound.sc_z h q
    have := (show ∃ j : Fin m, j.val + 1 = i.val ∧ 0 < kk j from s).choose_spec.2
    omega
  · rwa [UnitaryWhittaker.GammaStripBound.blockStart_eq_self_of_not_second s]
theorem exists_mem_blockParameter_snd_eq_re {e kk : Fin m → ℕ} (h : HasDisjointPairBlocksAt kk) (c : Fin m → ℂ) (i : Fin m) : ∃ a ∈ blockRealParameter e kk c, a.2 = (c (st kk i)).re :=
  ⟨bk e kk c (st kk i), Multiset.mem_map_of_mem (bk e kk c) (by simpa using st_ns' h i), rfl⟩
theorem complexTensorParameter_comm (φ ψ : ComplexParameter₄) : tenC φ ψ = tenC ψ φ := by
  simp only [tenC]
  rw [Multiset.bind_map_comm]
  simp only [add_comm]
theorem complexTensorParameter_assoc (φ ψ χ : ComplexParameter₄) : tenC (tenC φ ψ) χ = tenC φ (tenC ψ χ) := by
  simp only [tenC, Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, add_assoc]
theorem tenC_bind₂ {α : Type} (S : Multiset α) (f : α → ComplexParameter₄) (φ : ComplexParameter₄) : tenC (S.bind f) φ = S.bind fun a => tenC (f a) φ := by
  simp only [tenC, Multiset.bind_assoc]
theorem invComplexLFactor_eq_tensor (φ ψ : ComplexParameter₄) (s : ℂ) : iLC φ ψ s = CompletedLFunctionTheory.LC (tenC φ ψ) s := by
  simp only [iLC, CompletedLFunctionTheory.LC, tenC, Multiset.map_bind, Multiset.map_map, Function.comp_def, Prod.fst_add, Prod.snd_add]
theorem card_complexTensorParameter (φ ψ : ComplexParameter₄) : (tenC φ ψ).card = φ.card * ψ.card := by simp [tenC, Multiset.card_bind]
section glob
variable {K : Type} [Field K] [NumberField K]
def qF (re : RP K → RealParameter₃) (co : CP K → ComplexParameter₄) (s : ℂ) : ℂ := (∏ w, multisetGammaFactor₂ (re w) s) * ∏ w, ((co w).map fun c => gC c.1 c.2 s).prod
theorem archGammaFactor_equiv_tensor_parameters {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {k : RP K → Fin m → ℕ} {c : ArchimedeanWhittakerTheory.Par K m}
    {e' : RP K → Fin n → ℕ} {l' : CP K → Fin n → ℤ} {k' : RP K → Fin n → ℕ} {c' : ArchimedeanWhittakerTheory.Par K n}
    (b : IsDiscreteSeriesBlockData k) (p : BlockParityCondition e k) (b' : IsDiscreteSeriesBlockData k') (p' : BlockParityCondition e' k') :
    MeromorphicEq (ArchimedeanWhittakerTheory.TateGammaProduct e l (bp k c) e' l' (bp k' c')) (qF (fun w => tensorRealParameter₂ (blockRealParameter (e w) (k w) (c.1 w)) (blockRealParameter (e' w) (k' w) (c'.1 w)))
      fun w => tenC (prC (l w) (c.2 w)) (prC (l' w) (c'.2 w))) := by
  refine MeromorphicEq.mul (MeromorphicEq.prod Finset.univ fun w _ => prod_realGammaFactor_equiv_tensor_blockParameter (b w) (p w) (b' w) (p' w) (c.1 w) (c'.1 w)) (MeromorphicEq.of_eq fun s => ?_)
  exact Finset.prod_congr rfl fun w _ => (CompletedLFunctionTheory.GammaProductConstants.complexGammaProduct_tensor_eq_prod (fun i => (l w i, c.2 w i)) (fun i => (l' w i, c'.2 w i)) s).symm
theorem prod_map_qF_eq_qF_bind {α : Type} (X : Multiset α) (re : α → RP K → RealParameter₃) (co : α → CP K → ComplexParameter₄) (s : ℂ) :
    (X.map fun a => qF (re a) (co a) s).prod = qF (fun w => X.bind fun a => re a w) (fun w => X.bind fun a => co a w) s := by
  induction X using Multiset.induction_on with
  | empty => simp [qF, CompletedLFunctionTheory.GammaProductConstants.qM_zero_eq_one]
  | cons a X ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    simp only [qF, Multiset.cons_bind, CompletedLFunctionTheory.GammaProductConstants.qM_add_eq_mul, Multiset.map_add, Multiset.prod_add, Finset.prod_mul_distrib]
    ring
theorem cen_blk (ω : Hecke K) {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {k : RP K → Fin m → ℕ} {c : ArchimedeanWhittakerTheory.Par K m}
    (b : IsDiscreteSeriesBlockData k) (p : BlockParityCondition e k)
    (hr : ∀ w (x : ℝˣ), (ω.re w x : ℂ) =
      ((blockRealParameter (e w) (k w) (c.1 w)).map (fR ((SignType.sign (x : ℝ) : ℝ) : ℂ) (Real.log |(x : ℝ)|))).prod)
    (hc : ∀ w (z : ℂˣ), (ω.co w z : ℂ) = ((prC (l w) (c.2 w)).map (fC z)).prod) (z : IdeleGroup₃ K) :
    (ω.χ (z.1, 1) : ℂ) = cZ e l (bp k c) z := by
  refine UnitaryWhittaker.ArchimedeanExponentAgreement.cen_of ω e l (bp k c) (fun w x => (hr w x).trans (cen_re (b w) (p w) (c.1 w) x.ne_zero).symm) (fun w x => ?_) z
  show _ = chC (∑ a, l w a) (∑ a, c.2 w a) x
  rw [hc, ← CompletedLFunctionTheory.In.complexCharacter_sum_eq_prod x.ne_zero]
  simp only [prC, Multiset.map_map, Function.comp_def]
  rfl
theorem str_p {c : ArchimedeanWhittakerTheory.Par K m} {c' : ArchimedeanWhittakerTheory.Par K n} (h : ∀ i, (∀ w, |(c.1 w i).re| < 1) ∧ ∀ w, |(c.2 w i).re| < 1)
    (h' : ∀ i, (∀ v, (c'.1 v i).re = 0) ∧ ∀ v, (c'.2 v i).re = 0) {s : ℂ} :
    (1 ≤ s.re → Str 0 ⊤ s c c') ∧ (s.re ≤ 0 → Str ⊥ 1 s c c') := by
  refine ⟨fun hs i j => ⟨fun w => ⟨?_, EReal.coe_lt_top _⟩, fun w => ⟨?_, EReal.coe_lt_top _⟩⟩,
    fun hs i j => ⟨fun w => ⟨EReal.bot_lt_coe _, ?_⟩, fun w => ⟨EReal.bot_lt_coe _, ?_⟩⟩⟩
  · have a := abs_lt.1 ((h i).1 w); have b := (h' j).1 w
    have : 0 < (s + c.1 w i + c'.1 w j).re := by simp only [Complex.add_re]; linarith
    exact_mod_cast this
  · have a := abs_lt.1 ((h i).2 w); have b := (h' j).2 w
    have : 0 < (s + c.2 w i + c'.2 w j).re := by simp only [Complex.add_re]; linarith
    exact_mod_cast this
  · have a := abs_lt.1 ((h i).1 w); have b := (h' j).1 w
    have : (s + c.1 w i + c'.1 w j).re < 1 := by simp only [Complex.add_re]; linarith
    exact_mod_cast this
  · have a := abs_lt.1 ((h i).2 w); have b := (h' j).2 w
    have : (s + c.2 w i + c'.2 w j).re < 1 := by simp only [Complex.add_re]; linarith
    exact_mod_cast this
end glob
variable {k : Fld} [NumberField k]
theorem gam_q {σ : Cusp k (Fin m)} {π : Cusp k (Fin n)} (hm : 0 < m) (hn : 0 < n) (u : σ.Unitary) (u' : π.Unitary) {x y : ℂ → ℂ}
    (h : RankinSelbergTheory.Gam σ π x y) : MeromorphicEq (x / y) (qF (fun w => tensorRealParameter₂ (σ.parR w) (π.parR w)) fun w => tenC (σ.parC w) (π.parC w)) := by
  obtain ⟨e, l, kk, c, MR, MC, b, -, p, r, q, iR, iC⟩ := CyclicBaseChange.C.BlockParameterFamily.params' RankinSelbergTheory.Main.ms σ hm u
  obtain ⟨e', l', kk', c', MR', MC', b', -, p', r', q', iR', iC'⟩ := CyclicBaseChange.C.BlockParameterFamily.params' RankinSelbergTheory.Main.ms π hn u'
  have I : RankinSelbergTheory.Ind σ e (bp kk c).1 l (bp kk c).2 := ⟨fun w => ⟨MR w, (iR w).1, (iR w).2.1, (iR w).2.2.1⟩, fun w => ⟨MC w, iC w⟩⟩
  have I' : RankinSelbergTheory.Ind π e' (bp kk' c').1 l' (bp kk' c').2 := ⟨fun w => ⟨MR' w, (iR' w).1, (iR' w).2.1, (iR' w).2.2.1⟩, fun w => ⟨MC' w, iC' w⟩⟩
  have M := ArchimedeanWhittakerTheory.mbX k m n σ π _ _ _ _ _ _ _ _ x y hm hn trivial u u' I I' h
  simp only [r, q, r', q']
  exact M.trans (archGammaFactor_equiv_tensor_parameters b p b' p')
end FontaineMazurTheory.TensorNiceness
