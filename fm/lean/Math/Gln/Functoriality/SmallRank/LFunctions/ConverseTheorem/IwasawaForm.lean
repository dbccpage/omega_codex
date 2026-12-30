import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.DiagonalComparison
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.LocalKernels
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnfoldingMajorants
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp Kf)
open SymplecticTransfer (qv tμ UniT IntegralGLSubgroup)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (ArchimedeanGL₃ IsSec adI ad em archimedeanEmbedding)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix_apply emb_val)
open UnitaryConverseTheorem.Cp (G rtF af)
open RankinSelbergTheory.ArchimedeanIwasawa (IsDiagonalElement₃ ArchimedeanMaximalCompact₂ ent)
open RankinSelbergTheory.Eu (IwasawaCellIndex tA)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem dec (h : G K n) : ∃ (U : G K n) (a : ArchimedeanGL₃ K n) (m : IwasawaCellIndex K n) (Q : G K n),
    IsArchimedeanUnitriangular U.1 ∧ UniT U.2 ∧ IsDiagonalElement₃ a ∧ Q.1 ∈ ArchimedeanMaximalCompact₂ K n ∧ Q.2 ∈ Kf K (Fin n) ∧ h = U * ((a, tA m) : G K n) * Q := by
  obtain ⟨k, hk, u, a, hu, ha, -, e⟩ := RankinSelbergTheory.ArchimedeanIwasawa.exists_mul_compact_eq_unipotent_mul_diagonal h.1
  obtain ⟨m, x, hx, k2, hk2, e2⟩ := RankinSelbergTheory.Eu.cov h.2
  refine ⟨(u, x), a, m, (k⁻¹, k2), hu, hx, ha, ⟨fun w _ => inv_mem (hk.1 w trivial), fun w _ => inv_mem (hk.2 w trivial)⟩,
    hk2, Prod.ext ?_ e2⟩
  show h.1 = u * a * k⁻¹
  rw [← e]; simp
theorem zero_lt_iwasawaDiagonal (g : ArchimedeanGL₃ K n) (w) (a) : 0 < dd g w a := by
  rcases w with w | w
  · exact LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _
  · exact LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos _ _
theorem snoc_dd_one_pos (g : ArchimedeanGL₃ K n) (w) (j) : 0 < (Fin.snoc (dd g w) 1 : Fin (n + 1) → ℝ) j := by
  induction j using Fin.lastCases with
  | last => simp
  | cast a => simpa using zero_lt_iwasawaDiagonal g w a
theorem zero_lt_iwasawaRoot (g : ArchimedeanGL₃ K n) (w) (a) : 0 < rt g w a := div_pos (snoc_dd_one_pos g w _) (snoc_dd_one_pos g w _)
def gD (A M : ℕ) (g : ArchimedeanGL₃ K n) : ℝ := ∏ w, ∏ a, rt g w a ^ A * (1 + rt g w a) ^ M
theorem zero_lt_gD (A M) (g : ArchimedeanGL₃ K n) : 0 < gD A M g :=
  Finset.prod_pos fun w _ => Finset.prod_pos fun a _ => by
    have := zero_lt_iwasawaRoot g w a
    positivity
theorem zero_le_fA (A M s) (g : ArchimedeanGL₃ K n) : 0 ≤ fA A M s g :=
  mul_nonneg (Real.rpow_nonneg (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos g).le _) (inv_nonneg.2 (zero_lt_gD A M g).le)
def hH (x : ArchimedeanGL₃ K n) : ℝ := 1 + ‖fun i j : Fin n => ent x i j‖ + ‖fun i j : Fin n => ent x⁻¹ i j‖
theorem continuous_archimedeanIwasawaFunction : Continuous (hH : ArchimedeanGL₃ K n → ℝ) := by
  have c1 : Continuous fun x : ArchimedeanGL₃ K n => fun i j : Fin n => ent x i j :=
    continuous_pi fun i => continuous_pi fun j => RankinSelbergTheory.ArchimedeanIwasawa.ent_cont i j
  exact (continuous_const.add c1.norm).add (c1.comp continuous_inv).norm
theorem hI_eq (a : G K n) : UnitaryConverseTheorem.hI a = hH a.1 := rfl
theorem continuous_archimedeanEmbedding₃ (l : n ≤ n + 1) : Continuous (archimedeanEmbedding (K := K) l) :=
  continuous_fst.comp ((em_cont l).comp (continuous_id.prodMk continuous_const))
theorem hI_bd (l : n ≤ n + 1) : ∃ Hb : ℝ, 1 ≤ Hb ∧ ∀ Q : G K n, Q.1 ∈ ArchimedeanMaximalCompact₂ K n → UnitaryConverseTheorem.hI (em l Q) ≤ Hb := by
  obtain ⟨B, hB⟩ := (RankinSelbergTheory.ArchimedeanIwasawa.isCompact_archimedeanMaximalCompact.image (continuous_archimedeanIwasawaFunction.comp (continuous_archimedeanEmbedding₃ (K := K) l))).bddAbove
  refine ⟨max B 1, le_max_right _ _, fun Q hQ => ?_⟩
  have e : UnitaryConverseTheorem.hI (em l Q) = hH (archimedeanEmbedding l Q.1) := by
    have : (em l Q).1 = archimedeanEmbedding l Q.1 := em_fst l Q.1 Q.2
    rw [hI_eq, this]
  rw [e]
  exact (hB ⟨Q.1, hQ, rfl⟩).trans (le_max_left _ _)
theorem ad_form (h : G K n) : ad h = adI h.1 * abF (adelicDet h).2 := by
  rw [RankinSelbergTheory.E5.ad_eq]
  simp [RankinSelbergTheory.E5.adI, RankinSelbergTheory.adI, ad, abI, adelicDet]
theorem norm_eval_det_eq_zpow_sum_exponent (h : G K n) (v : Pl K) : ‖ev v (adelicDet h).2.val‖ = qv v ^ (-∑ i, mu (cp v h.2) i) := by
  obtain ⟨u, k, hk, hu, e⟩ := mu_spec (cp v h.2)
  have e1 : ev v (adelicDet h).2.val = (cp v h.2).val.det := by
    show ev v (h.2.val.det) = _
    rw [RingHom.map_det]; rfl
  conv_rhs => rw [← SymplecticTransfer.norm_det_tμ (v := v) (mu (cp v h.2))]
  rw [e1]
  conv_lhs => rw [e]
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, SymplecticTransfer.norm_det_K hk, hu.det]
  simp
end UnitaryConverseTheorem.UnfoldingMajorants
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnfoldingMajorants
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf)
open SymplecticTransfer (qv tμ UniT IntegralGLSubgroup)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open RankinSelbergTheory (ArchimedeanGL₃ IsSec adI ad em archimedeanEmbedding pW)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix_apply emb_val)
open UnitaryConverseTheorem.Cp (G rtF af IsGaugeBounded)
open RankinSelbergTheory.ArchimedeanIwasawa (IsDiagonalElement₃ ArchimedeanMaximalCompact₂ ent)
open RankinSelbergTheory.Eu (IwasawaCellIndex tA)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def cc (K : Type) [Field K] [NumberField K] (n L : ℕ) (v : Pl K) : ℕ := cL K L v + n * cL K L v
def LocalMajorantConstant (n L : ℕ) (s : ℝ) (v : Pl K) : ℝ := qv v ^ (((cc K n L v : ℕ) : ℝ) * (n * (s + n)))
def LocalMajorant (n L : ℕ) (s : ℝ) (v : Pl K) : GLv (Fin n) v → ℂ := Fl (cc K n L v) (qv v ^ (-2 : ℝ)) (LocalMajorantConstant n L s v)
theorem cc_fin {L : ℕ} (hL : 0 < L) (s : ℝ) : ∀ᶠ v : Pl K in cofinite, cc K n L v = 0 ∧ LocalMajorantConstant (K := K) n L s v = 1 := by
  filter_upwards [cL_zero (K := K) hL] with v hv
  have : cc K n L v = 0 := by simp [cc, hv]
  exact ⟨this, by simp [LocalMajorantConstant, this]⟩
theorem Em_pos (L s) (v : Pl K) : 0 < LocalMajorantConstant (K := K) n L s v := Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ v) _
theorem Phi_nonneg {c : ℕ} {x E : ℝ} (h0 : 0 < x) (hE : 0 ≤ E) (v : Pl K) (μ : Fin n → ℤ) : 0 ≤ Phi v c x E μ :=
  mul_nonneg (mul_nonneg hE (sq_nonneg _)) (Finset.prod_nonneg fun i _ => truncatedGeometric_nonneg₂ h0 _)
def Fr (n L : ℕ) (s : ℝ) (m : Pl K → Fin n → ℤ) (v : Pl K) : ℝ :=
  Phi v (cc K n L v) (qv v ^ (-2 : ℝ)) (LocalMajorantConstant n L s v) (m v)
theorem Fr_nonneg (L s) (m : Pl K → Fin n → ℤ) (v) : 0 ≤ Fr n L s m v :=
  Phi_nonneg (Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ v) _) (Em_pos L s v).le v _
theorem Fr_one {L s} {m : Pl K → Fin n → ℤ} {v} (h0 : cc K n L v = 0) (h1 : LocalMajorantConstant (K := K) n L s v = 1) (h2 : m v = 0) :
    Fr n L s m v = 1 := by
  simp [Fr, Phi, h0, h1, h2, truncatedZpowMajorant, SymplecticTransfer.δnh]
theorem whittakerProduct_form {A M : ℕ} {L s} {h : G K n} {m : Pl K → Fin n → ℤ} (hmu : ∀ v, mu (cp v h.2) = m v) {S : Finset (Pl K)}
    (hS : ∀ v ∉ S, cc K n L v = 0 ∧ LocalMajorantConstant (K := K) n L s v = 1 ∧ m v = 0) :
    ‖pW (fun g => (fA A M s g : ℂ)) (LocalMajorant n L s) h‖ = fA A M s h.1 * ∏ v ∈ S, Fr n L s m v := by
  have e : ∀ v, LocalMajorant n L s v (cp v h.2) = ((Fr n L s m v : ℝ) : ℂ) := fun v => by
    rw [LocalMajorant, Fl, hmu]; rfl
  rw [pW]
  simp only [e]
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => ?_, norm_mul, norm_prod, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_fA _ _ _ _)]
  · simp only [Complex.norm_real, Real.norm_of_nonneg (Fr_nonneg L s m _)]
  · by_contra hc
    obtain ⟨a, b, c⟩ := hS v hc
    exact hv (by simp [Fr_one a b c])
theorem af_rtF_eq_prod {t : RankinSelbergTheory.GF K (n + 1)} {m : Pl K → Fin n → ℤ} {S : Finset (Pl K)} (hS : ∀ v ∉ S, m v = 0)
    (h : ∀ v i, ‖ev v (rtF t i)‖ = qv v ^ (-bv (m v) i)) (i) : af (rtF t i) = ∏ v ∈ S, qv v ^ (-bv (m v) i) := by
  simp only [UnitaryConverseTheorem.Cp.af, h]
  refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
  by_contra hc
  refine hv ?_
  have : ∀ j, sn (0 : Fin n → ℤ) j = 0 := fun j => by
    induction j using Fin.lastCases with
    | last => simp [sn]
    | cast a => simp [sn]
  simp [hS v hc, bv, this]
theorem finiteIdeleNorm_det_eq_prod {h : G K n} {m : Pl K → Fin n → ℤ} (hmu : ∀ v, mu (cp v h.2) = m v) {S : Finset (Pl K)}
    (hS : ∀ v ∉ S, m v = 0) : abF (adelicDet h).2 = ∏ v ∈ S, qv v ^ (-∑ i, m v i) := by
  simp only [abF, norm_eval_det_eq_zpow_sum_exponent, hmu]
  refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
  by_contra hc
  exact hv (by simp [hS v hc])
theorem expo {A : ℕ} {s : ℝ} {m : Pl K → Fin n → ℤ} (S : Finset (Pl K)) :
    (∏ v ∈ S, qv v ^ (A * ∑ i, (bv (m v) i : ℝ) - s * ∑ i, (m v i : ℝ))) *
      (∏ i, ∏ v ∈ S, qv v ^ (-bv (m v) i)) ^ A = (∏ v ∈ S, qv v ^ (-∑ i, m v i)) ^ s := by
  rw [Finset.prod_comm, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Real.finsetProd_rpow _ _ fun v _ => (zpow_pos (SymplecticTransfer.residueCard_pos₃ v) _).le]
  refine Finset.prod_congr rfl fun v _ => ?_
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have e1 : (∏ i, qv v ^ (-bv (m v) i)) ^ A = qv v ^ (-(A * ∑ i, (bv (m v) i : ℝ))) := by
    have : ∏ i, qv v ^ (-bv (m v) i) = qv v ^ (-∑ i, (bv (m v) i : ℝ)) := by
      rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos q0]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_intCast]; push_cast; rfl
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul q0.le]
    congr 1; ring
  have e2 : (qv v ^ (-∑ i, m v i)) ^ s = qv v ^ (-(s * ∑ i, (m v i : ℝ))) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul q0.le]
    congr 1; push_cast; ring
  rw [e1, e2, ← Real.rpow_add q0]
  congr 1; ring
end UnitaryConverseTheorem.UnfoldingMajorants
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace UnitaryConverseTheorem.UnfoldingMajorants
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf)
open SymplecticTransfer (qv tμ UniT IntegralGLSubgroup)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open RankinSelbergTheory (ArchimedeanGL₃ IsSec adI ad em archimedeanEmbedding pW IsRationalFundamentalDomain)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix_apply emb_val)
open UnitaryConverseTheorem.Cp (G rtF af IsGaugeBounded)
open RankinSelbergTheory.ArchimedeanIwasawa (IsDiagonalElement₃ ArchimedeanMaximalCompact₂ ent)
open RankinSelbergTheory.Eu (IwasawaCellIndex tA)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem em_diag (l : n ≤ n + 1) (a : ArchimedeanGL₃ K n) (m : IwasawaCellIndex K n) : (em l ((a, tA m) : G K n)).2.val.IsDiag := by
  intro i j e
  refine ext_ev fun v => ?_
  have h : (emb l (tμ n v (m v))).val.IsDiag := emb_diag l (by
    intro p q e
    show (tμ n v (m v)).val p q = 0
    rw [tμ, SymplecticTransfer.diagonalGL_val, diagonal_apply_ne _ e])
  have k : cp v (em l ((a, tA m) : G K n)).2 = emb l (tμ n v (m v)) := by rw [RankinSelbergTheory.RootExchange₂.cp_em_eq_emb, RankinSelbergTheory.Eu.cp_tA_eq_torus_element]
  have := h e
  rw [← k] at this
  simpa using this
theorem em_Kf (l : n ≤ n + 1) {Q : G K n} (h : Q.2 ∈ Kf K (Fin n)) : (em l Q).2 ∈ Kf K (Fin (n + 1)) :=
  mem_Kf.2 fun v => by
    rw [RankinSelbergTheory.RootExchange₂.cp_em_eq_emb]; exact LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_K l (mem_Kf.1 h v)
theorem maj {b} {W : G K (n + 1) → ℂ} (hW : IsGaugeBounded b W) (hn : 1 ≤ n) {A M B' : ℕ} {C : ℝ} {L : ℕ} (hL : 0 < L) {s : ℝ}
    (hs : A + n + 2 ≤ s)
    (H : ∀ t g : G K (n + 1), TotallyRealFunctoriality.IsDiagonalAtInfinity t.1 → t.2.val.IsDiag → g.2 ∈ Kf K (Fin (n + 1)) → W (t * g) ≠ 0 →
      (∀ i, (L : FiniteAdeles₄ K) * rtF t.2 i ∈ IntegralFiniteAdeles₃ K) ∧ ‖W (t * g)‖ * TotallyRealFunctoriality.gau A M t.1 * (∏ i, af (rtF t.2 i)) ^ A ≤ C * UnitaryConverseTheorem.hI g ^ B') :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ h : G K n, ‖W (em n.le_succ h)‖ * ad h ^ s ≤ C₁ * ‖pW (fun g => (fA A M s g : ℂ)) (LocalMajorant n L s) h‖ := by
  obtain ⟨Hb, Hb1, hHb⟩ := hI_bd (K := K) n.le_succ
  have Hb0 : 0 ≤ Hb := by linarith
  refine ⟨|C| * Hb ^ B', by positivity, fun h => ?_⟩
  obtain ⟨U, a, m, Q, hU1, hU2, ha, hQ1, hQ2, e⟩ := dec h
  have hUj : UniT (jG U) := RankinSelbergTheory.Eu.uniT_jG_iff_mem_UA.2 (RankinSelbergTheory.Eu.mem_UA_iff.2 ⟨hU1, hU2⟩)
  have eW : ‖W (em n.le_succ h)‖ = ‖W (em n.le_succ ((a, tA m) : G K n) * em n.le_succ Q)‖ := by
    rw [e, map_mul, map_mul, mul_assoc, W_em hW _ hUj, norm_mul, (RankinSelbergTheory.C2.ps_b b).nrm, one_mul]
  have hmu : ∀ v, mu (cp v h.2) = m v := fun v => by
    have : cp v h.2 = cp v U.2 * tμ n v (m v) * cp v Q.2 := by
      have e2 : h.2 = U.2 * tA m * Q.2 := congrArg Prod.snd e
      rw [e2, map_mul, map_mul, RankinSelbergTheory.Eu.cp_tA_eq_torus_element]
    rw [this]; exact mu_eq (hU2.map _) (mem_Kf.1 hQ2 v)
  have ed : dd h.1 = dv a := by
    have e1 : h.1 = U.1 * a * Q.1 := congrArg Prod.fst e
    rw [e1]; exact dd_iwasawa_eq_dv hU1 ha hQ1
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl K), ∀ v ∉ S, cc K n L v = 0 ∧ LocalMajorantConstant (K := K) n L s v = 1 ∧ m v = 0 := by
    have hf := (cc_fin (K := K) (n := n) hL s)
    refine ⟨(Filter.eventually_cofinite.1 hf).toFinset ∪ m.support, fun v hv => ?_⟩
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.mem_support_iff, not_or, not_not] at hv
    exact ⟨hv.1.1, hv.1.2, hv.2⟩
  rw [whittakerProduct_form (m := fun v => m v) hmu hS]
  by_cases hX : W (em n.le_succ ((a, tA m) : G K n) * em n.le_succ Q) = 0
  · rw [eW, hX, norm_zero, zero_mul]
    exact mul_nonneg (by positivity) (mul_nonneg (zero_le_fA _ _ _ _) (Finset.prod_nonneg fun v _ => Fr_nonneg L s _ v))
  obtain ⟨hint, hb⟩ := H _ _ (blockEmbedding_archimedean_isDiag _ ha _) (em_diag _ a m) (em_Kf _ hQ2) hX
  have hrt := fun v i => norm_eval_finiteSimpleRoot_blockEmbedding n.le_succ (T := ((a, tA m) : G K n)) rfl v i
  have hpl : ∀ v, qv v ^ (A * ∑ i, (bv (m v) i : ℝ) - s * ∑ i, (m v i : ℝ)) ≤ Fr n L s (fun v => m v) v := fun v =>
    place hn hs (cL_le hL v) fun i => by
      have k := mem_integralFiniteAdeles.1 (hint i) v
      rwa [map_mul, norm_mul, map_natCast, hrt v i] at k
  have hS' : ∀ v ∉ S, (fun v => m v) v = 0 := fun v hv => (hS v hv).2.2
  have eaf := af_rtF_eq_prod (m := fun v => m v) hS' hrt
  have eab := finiteIdeleNorm_det_eq_prod (m := fun v => m v) hmu hS'
  have ex := expo (A := A) (s := s) (m := fun v => m v) S
  simp only [← eaf, ← eab] at ex
  have eg : TotallyRealFunctoriality.gau A M (em n.le_succ ((a, tA m) : G K n)).1 = gD A M h.1 := by
    rw [gauge_blockEmbedding_eq_prod, gD, iwasawaRoot_eq_diagonalRoot, ed]
  rw [eg] at hb
  generalize hP : ∏ v ∈ S, qv v ^ (A * ∑ i, (bv (m v) i : ℝ) - s * ∑ i, (m v i : ℝ)) = P at ex
  have P0 : 0 ≤ P := hP ▸ Finset.prod_nonneg fun v _ => (Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ v) _).le
  have PF : P ≤ ∏ v ∈ S, Fr n L s (fun v => m v) v := hP ▸ Finset.prod_le_prod₀
    (fun v _ => (Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ v) _).le) fun v _ => hpl v
  have hG := zero_lt_gD A M h.1
  have hC : C * UnitaryConverseTheorem.hI (em n.le_succ Q) ^ B' ≤ |C| * Hb ^ B' := by
    have h1 : 0 ≤ UnitaryConverseTheorem.hI (em n.le_succ Q) := by
      rw [hI_eq]; unfold hH; positivity
    have h2 := pow_le_pow_left₀ h1 (hHb Q hQ1) B'
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))
  have hA0 := RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos h.1
  have hD0 : 0 ≤ abF (adelicDet h).2 := (finiteIdeleNorm_pos₂ _).le
  rw [ad_form, Real.mul_rpow hA0.le hD0, ← ex, eW]
  have hb' := hb.trans hC
  have a0 : 0 ≤ adI h.1 ^ s := Real.rpow_nonneg hA0.le _
  generalize hAi : ∏ i, af (rtF (em n.le_succ ((a, tA m) : G K n)).2 i) = Ai at hb' ⊢
  generalize hX' : ‖W (em n.le_succ ((a, tA m) : G K n) * em n.le_succ Q)‖ = X at hb' ⊢
  have fe : fA A M s h.1 = adI h.1 ^ s * (gD A M h.1)⁻¹ := rfl
  have c0 : 0 ≤ |C| * Hb ^ B' := by positivity
  calc X * (adI h.1 ^ s * (P * Ai ^ A)) = (X * gD A M h.1 * Ai ^ A) * (fA A M s h.1 * P) := by
        rw [fe]; field_simp
    _ ≤ |C| * Hb ^ B' * (fA A M s h.1 * P) :=
        mul_le_mul_of_nonneg_right hb' (mul_nonneg (zero_le_fA _ _ _ _) P0)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left PF (zero_le_fA _ _ _ _)) c0
theorem q2 (v : Pl K) : 0 < qv v ^ (-2 : ℝ) ∧ qv v ^ (-2 : ℝ) < 1 :=
  ⟨Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ v) _, Real.rpow_lt_one_of_one_lt_of_neg (SymplecticTransfer.one_lt_residueCard₇ v) (by norm_num)⟩
theorem int1 (hA : ArchimedeanMajorantIntegrable₂) : WhittakerUnfoldingIntegrability := by
  intro K _ _ n hn b W hW μ DN hμ hDN
  obtain ⟨ν, B, hν, hf⟩ := hA K n hn
  obtain ⟨A, hbd⟩ := hW.bd
  obtain ⟨L, hL, HM⟩ := hbd (Kf K (Fin (n + 1))) AutomorphicRepresentationsGL.Loc.Kf_compact
  refine ⟨max (A + B) (A + n + 2) + 1 / 2, fun σ hσ => ?_⟩
  have hs1 : A + B ≤ σ - 1 / 2 := by have := le_max_left (A + B) ((A : ℝ) + n + 2); linarith
  have hs2 : A + n + 2 ≤ σ - 1 / 2 := by have := le_max_right (A + B) ((A : ℝ) + n + 2); linarith
  generalize σ - 1 / 2 = s at hs1 hs2 ⊢
  obtain ⟨M, fc, fN, fi⟩ := hf A s hs1
  obtain ⟨C, B', H⟩ := HM M
  obtain ⟨C₁, C0, hm⟩ := maj hW hn hL hs2 H
  obtain ⟨c, c0, E⟩ := RankinSelbergTheory.Eu.euler K n μ DN ν hμ hDN hν
  have I := (E (fun g => (fA A M s g : ℂ)) (LocalMajorant n L s) (Complex.continuous_ofReal.comp fc)
    (fun u hu g => by simp only [fN u hu g]) (fun v => continuous_iwasawaExponentMajorant) (fun v u hu g => Fl_unipotent_mul hu g) ?ae).2 fi
    (fun v => integrable_iwasawaExponentMajorant (q2 v).1 (q2 v).2 (Em_pos L s v).le)
    (summable_integral_norm_Fl (fun v => (Em_pos L s v).le) (cc_fin hL s))
  case ae =>
    filter_upwards [cc_fin (K := K) (n := n) hL s] with v hv
    exact ⟨by rw [LocalMajorant, iwasawaExponentMajorant_one, hv.2]; simp, fun k hk g => iwasawaExponentMajorant_mul_integral g hk⟩
  have J := I.norm.const_mul C₁
  refine J.mono' ((hW.cont.comp (em_cont _)).norm.mul
    (RankinSelbergTheory.ad_cont.rpow_const fun h => Or.inl (RankinSelbergTheory.ad_pos h).ne')).aestronglyMeasurable (ae_of_all _ fun h => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (RankinSelbergTheory.ad_pos h).le _))]
  exact hm h
end UnitaryConverseTheorem.UnfoldingMajorants
end
end
section
namespace UnitaryConverseTheorem.Cp
theorem tUnf_of_archI (h : UnfoldingMajorants.ArchimedeanMajorantIntegrable₂) : UnfoldingOfConvergence₂ := UnfoldingMajorants.unfolding_of_integrability (UnfoldingMajorants.int1 h)
end UnitaryConverseTheorem.Cp
end
