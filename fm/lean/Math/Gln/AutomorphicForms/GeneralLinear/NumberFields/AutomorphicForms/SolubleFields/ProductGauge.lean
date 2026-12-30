import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ComplexPlaceGauge

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace GeneralLinearForms.OneLevel.Gauge
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff)

open GeneralLinearForms.GodementJacquet.TotallyRealInfiniteNorms (maxInv_nonneg maxInv_one mx_pow_le_pow_of_le IdeleDenominatorConstant zero_le_KM fin_le)
open GeneralLinearForms.GodementJacquet.WhittakerCharacterFactorisation (sup_map sup_one psi_ev psi_prod)
open GeneralLinearForms.Proofs₂.IdeleLogNorm (norm_localPart_idele_pos fin_supp nrm_pos fp_pos)
open Main.Top

variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] {n : ℕ} (A : UniformInfinitePlaces k ℂ ι)

theorem step (hb : AdeleComponentProperties k) (β M : (Ad k)ˣ) (hI : IsIntegralAdele₂ (M.val * β.val)) {r R : ℕ} (hr : r ≤ R) (N : ℕ) :
    (mixedEmbedding.norm (pinf β.val) ^ R)⁻¹ * ((1 + ‖pinf β.val‖) ^ N)⁻¹ * ∏ᶠ v : Pl k, mx ‖pv v β.val‖ ^ r ≤
      max (IdeleDenominatorConstant M R) 1 * (gz N M β.val * Real.exp (-(R : ℝ) * ln β)) := by
  have s : ∀ e : ℕ, Function.mulSupport (fun v : Pl k => mx ‖pv v β.val‖ ^ e) ⊆ (fin_supp hb β).toFinset := fun e v hv =>
    (fin_supp hb β).mem_toFinset.2 fun h => hv (by simp only at h ⊢; rw [h, maxInv_one, one_pow])
  have h1 : ∏ᶠ v : Pl k, mx ‖pv v β.val‖ ^ r ≤ ∏ᶠ v : Pl k, mx ‖pv v β.val‖ ^ R := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s r), finprod_eq_prod_of_mulSupport_subset _ (s R)]
    exact Finset.prod_le_prod₀ (fun v _ => pow_nonneg (maxInv_nonneg (norm_localPart_idele_pos _ v)) _) fun v _ => mx_pow_le_pow_of_le (norm_localPart_idele_pos _ v) hr
  have hP := nrm_pos β
  have hF := fp_pos hb β
  have h2 := (h1.trans (fin_le hb β M hI R)).trans (mul_le_mul_of_nonneg_left (le_max_left _ 1) (by positivity))
  have hgz : gz N M β.val = ((1 + ‖pinf β.val‖) ^ N)⁻¹ := by unfold gz; rw [if_pos hI]
  rw [hgz, neg_mul, Real.exp_neg, Real.exp_nat_mul, ln, Real.exp_log (mul_pos hP hF)]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  rw [mul_pow, mul_inv]; ring

variable {S : Finset (Pl k)} {a : Sys k} {sh : G k n → ℂ} {w : ι → GL (Fin n) ℂ → ℂ}

theorem gw [IsTotallyComplex k] (hU : WhittakerRays.IsUnramifiedCharacterOff (1 : k) S) (hs : IsSphericalWhittakerOff 1 S a sh) (hw : ∀ i, IsWhittakerTypeWithGauges 1 (w i)) (x : G k n) :
    IsDominatedByGauge S fun g => (∏ i, w i (gA A i g)) * sh (g * x) := by
  have hB := s_converseTheoremPreliminaries_St_base
  obtain ⟨b, hb, eb⟩ := s_ArchimedeanConverse_St_shP k n S a sh hU hs
  obtain ⟨rR, hR⟩ := arch A hw
  obtain ⟨rF, M, BF, hF⟩ := Proofs₂.GammaPoleCount_gwY.finitePart_translate_bound hB s_converseTheoremPreliminaries_St_sim existsLocalLevelsAndUniformisers_holds s_converseTheoremPreliminaries_St_f1
    everyPlace_iwa_holds shintaniFormula_holds converseParameterLists_pb_holds symmetric_functions_uniqueness k n S a b (fun v hv => ⟨(hs.sat v hv).1.1, (hs.sat v hv).2⟩) hb x
  refine ⟨(continuous_finset_prod _ fun i _ => (hw i).1.comp (Proofs₂.ClosedTranslateSpanLemmas.continuous_adelicPlaceComponent A i)).mul (hs.cont.comp (continuous_mul_const x)),
    ((rR + rF : ℕ) : ℝ), fun C N => ?_⟩
  obtain ⟨BR, B0, hBR⟩ := hR (rR + rF) (Nat.le_add_right _ _) C N
  refine ⟨M, BR * |BF| * max (IdeleDenominatorConstant M (rR + rF)) 1 ^ n, fun y t o hy ho ht hT => ?_⟩
  obtain ⟨hF1, hF2⟩ := hF y t o hy (Proofs₂.IwasawaCompactSets.localComponent_mem_integralGL_of_boundedSet (hB.cmp k n) C o ho) ht hT
  rw [← eb] at hF1 hF2
  have hR1 := hBR y t o hy ho ht
  have hK1 : 0 ≤ max (IdeleDenominatorConstant M (rR + rF)) 1 := le_max_of_le_right zero_le_one
  have hrhs : 0 ≤ ∏ i : Fin n with i.val + 1 < n, gz N M (rt t i).val * Real.exp (-((rR + rF : ℕ) : ℝ) * ln (rt t i)) :=
    Finset.prod_nonneg fun i _ => mul_nonneg (Proofs₂.IntegrabilityTorusMajorant.decayWeight_nonneg₃ _ _ _) (Real.exp_pos _).le
  beta_reduce
  rw [norm_mul]
  by_cases h0 : sh (y * dg t * o * x) = 0
  · rw [h0, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) hrhs
  have hf : ∀ i : Fin n, 0 ≤ ∏ᶠ v : Pl k, mx ‖pv v (rt t i).val‖ ^ rF := fun i => finprod_nonneg fun v => pow_nonneg (maxInv_nonneg (norm_localPart_idele_pos _ v)) _
  have hQ := hF1.trans (mul_le_mul_of_nonneg_right (le_abs_self BF) (Finset.prod_nonneg fun i _ => hf i))
  refine (mul_le_mul hR1 hQ (norm_nonneg _) ((norm_nonneg _).trans hR1)).trans ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (le_of_eq (mul_assoc _ _ _).symm)
  refine (Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by have := nrm_pos (rt t i); positivity) (hf i)) fun i hi =>
    step (hB.bas k) (rt t i) M (hF2 h0 i (Finset.mem_filter.1 hi).2) (Nat.le_add_left rF rR) N).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_right _ _) ((Finset.card_le_univ _).trans (Fintype.card_fin n).le)) hrhs

theorem gA_congr_of_ginf_eq (i : ι) {g h : G k n} (e : glInfiniteComponent g = glInfiniteComponent h) : gA A i g = gA A i h := congrArg (A.gI i) e

theorem fam (hU : WhittakerRays.IsUnramifiedCharacterOff (1 : k) S) (hs : IsSphericalWhittakerOff 1 S a sh) (hw : ∀ i, IsWhittakerTypeWithGauges 1 (w i)) :
    ConverseTheoremPreliminaries.Fam S 1 fun g => (∏ i, w i (gA A i g)) * sh g := by
  have hB := s_converseTheoremPreliminaries_St_base
  have B := hB.bas k
  obtain ⟨b, hb, eb⟩ := s_ArchimedeanConverse_St_shP k n S a sh hU hs
  refine ⟨fun g h e hT => ?_, fun y g hy hT => ?_⟩
  · beta_reduce
    rw [hs.dep g h hT, Finset.prod_congr rfl fun i _ => by rw [gA_congr_of_ginf_eq A i e]]
  · have hev : ∀ᶠ v in cofinite, v ∉ S → b v (gv v g) = 1 :=
      ((hB.cmp k n).ae g).mono fun v hv hvT => by rw [← one_mul (gv v g), (hb v hvT).1.2.2.1 _ hv, (hb v hvT).2]
    have hfb : (Function.mulSupport fun v : {v // v ∉ S} => b v.1 (gv v.1 g)).Finite :=
      ((Filter.eventually_cofinite.1 hev).preimage Subtype.val_injective.injOn).subset fun v hv h => hv (h v.2)
    have hep : ∀ᶠ v in cofinite, psi (ev v (pv v (sup 0 y))) = 1 := (B.ae (sup 0 y)).mono fun v hv => psi_ev B hB.psi v hv
    have hfp : (Function.mulSupport fun v : {v // v ∉ S} => psi (ev v.1 (pv v.1 (sup 0 y)))).Finite :=
      ((Filter.eventually_cofinite.1 hep).preimage Subtype.val_injective.injOn).subset fun v hv => hv
    have hT' : ∀ v ∈ S, pv v (sup 0 y) = 0 := fun v hv => by
      rw [← sup_map (pv v) 0 y]; exact (congrArg (sup 0) (hT v hv)).trans (sup_one 0)
    have hloc : ∀ v : {v // v ∉ S}, b v.1 (gv v.1 (y * g)) = psi (ev v.1 (pv v.1 (sup 0 y))) * b v.1 (gv v.1 g) := by
      intro v
      rw [map_mul, (hb v.1 v.2).1.2.1 (gv v.1 y) (gv v.1 g) (Proofs₂.UnipotentFamily.uni_map (pv v.1) hy)]
      rw [show sup 0 (gv v.1 y) = pv v.1 (sup 0 y) from sup_map (pv v.1) 0 y]
    have hinf : ∀ i, w i (gA A i (y * g)) = ek (A.E (pinf (sup 0 y)) i) * w i (gA A i g) := fun i => by
      rw [map_mul, (hw i).2.1 _ _ (uni_gA A i hy), one_mul, complexComponent_eq_map₂ A i y, sup_map]; rfl
    have hee : ∀ x : EE k, ee x = ∏ i, ek (A.E x i) := fun x => by
      rw [← A.psi, (hB.psi k).2.2.2.2 (infiniteInclusion x) (fun v => by rw [(B.infiniteEmbeddingComponents x).2 v, norm_zero]; exact zero_le_one), (B.infiniteEmbeddingComponents x).1]
    beta_reduce
    rw [eb (y * g), eb g, Finset.prod_congr rfl fun i _ => hinf i, finprod_congr hloc, Finset.prod_mul_distrib,
      finprod_mul_distrib hfp hfb, map_one, one_mul, psi_prod B hB.psi S (sup 0 y) hT', hee]
    ring

end GeneralLinearForms.OneLevel.Gauge
