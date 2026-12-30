import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.ZetaIntegrals.KernelIntegrability

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.Steinberg (AdicGeneralLinear)
open GeneralLinearForms.Arcs (Bump intAt muAt)
open Grand.Jacquet (RealMat realMat)
open GeneralLinearForms.Arcs.LocalHaarMeasure GeneralLinearForms.Arcs.MatrixEulerProduct GeneralLinearForms.Main.Top
open RamanujanBound.Cusp (comp)
open Grand.Cusp (unitsOff)
open Grand.Edge (power)
open GeneralLinearForms.Proofs₂.RankinSelbergPairLocalFactors (up_jFin)
namespace Kern
variable {r : ℕ} {S : Finset (Pl ℚ)} {K : Cut r} {c : Coef} {w : Pl ℚ}

theorem localComponent_blockEmbedding₃ (g : G ℚ r) : gv w (up r.le_succ g) = up r.le_succ (gv w g) := Proofs₂.BandIdentityComparison.map_up _ _ g

theorem isBoundedContinuous_whittakerFunction₂ {n : ℕ} {f : Fn n} (hf : Bc f) : Bc (whittakerFunction f) := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨L, -, hL⟩ := (s_Rw_St_co1 ℚ n 1).clm 0
  have e : ⇑(L (BoundedContinuousFunction.ofNormedAddCommGroup f hf.cont C hC)) = whittakerFunction f := hL _
  rw [← e]
  exact ⟨BoundedContinuousFunction.continuous _, _, BoundedContinuousFunction.norm_coe_le_norm _⟩

theorem boundedContinuous_whittaker_up {f : Fn (r + 1)} (hf : Bc f) : Bc fun h : G ℚ r => whittakerFunction f (up r.le_succ h) :=
  ⟨(isBoundedContinuous_whittakerFunction₂ hf).cont.comp (GeneralLinearForms.Proofs₂.LastRowFamilies.cont_up _), (isBoundedContinuous_whittakerFunction₂ hf).bdd.imp fun _ h _ => h _⟩

theorem continuous_logNormDet₆ : Continuous (lnd : G ℚ r → ℝ) := by
  have : (lnd : G ℚ r → ℝ) = fun g => -RamanujanBound.Change.detPos g := funext fun g => by rw [detPos_eq, neg_neg]
  rw [this]
  exact RamanujanBound.Change.continuous_detPos.neg

theorem diff_zeta {F : Fn r} (hF : Continuous F) : Differentiable ℂ (zeta S K 0 F) := by
  intro s
  have hl : Continuous fun h : G ℚ r => (lnd h : ℂ) := continuous_ofReal.comp continuous_logNormDet₆
  have he (z : ℂ) : Continuous fun h : G ℚ r => cexp (z * lnd h) := (continuous_const.mul hl).cexp
  have hc (z : ℂ) : Continuous fun h => ker S K 0 h * cexp (z * lnd h) * F h := (ker_cont.mul (he z)).mul hF
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Measure.haar) (F := fun z h => ker S K 0 h * cexp (z * lnd h) * F h)
    (F' := fun z h => ker S K 0 h * (cexp (z * lnd h) * lnd h) * F h)
    (bound := fun h => ‖ker S K 0 h‖ * (Real.exp ((‖s‖ + 1) * ‖(lnd h : ℂ)‖) * ‖(lnd h : ℂ)‖) * ‖F h‖) (Metric.ball_mem_nhds s one_pos)
    (.of_forall fun z => (hc z).aestronglyMeasurable) ((hc s).integrable_of_hasCompactSupport ker_zero.mul_right.mul_right)
    ((ker_cont.mul ((he s).mul hl)).mul hF).aestronglyMeasurable (.of_forall fun h z hz => ?_) ?_ (.of_forall fun h z _ => ?_)).2.differentiableAt
  · have : ‖z‖ ≤ ‖s‖ + 1 := (norm_lt_of_mem_ball hz).le
    rw [norm_mul, norm_mul, norm_mul]
    gcongr
    refine (norm_exp_le_exp_norm _).trans ?_
    rw [norm_mul]
    gcongr
  · exact ((ker_cont.norm.mul ((Real.continuous_exp.comp (continuous_const.mul hl.norm)).mul hl.norm)).mul hF.norm).integrable_of_hasCompactSupport
      ker_zero.norm.mul_right.mul_right
  · exact (((hasDerivAt_mul_const (lnd h : ℂ)).cexp).const_mul _).mul_const _

theorem ker_split (hw : w ∉ S) {y : G ℚ r} (hy : gv w y ∈ KO w r) (a : AdicGeneralLinear w r) :
    ker S K (only w c) (y * finitePlaceEmbedding w ((gv w y)⁻¹ * a)) = ker S K 0 y * kv w (c · w) (r + 1) a := by
  have J := (adelicAnalysis_aux_three_holds ℚ r).jF w ((gv w y)⁻¹ * a)
  have h1 : ∀ v ≠ w, gv v (y * finitePlaceEmbedding w ((gv w y)⁻¹ * a)) = gv v y := fun v e => by rw [map_mul, J.2.2 v e, mul_one]
  obtain ⟨T, hT, hS⟩ := exists_off S y
  have s1 : S ⊆ T.erase w := Finset.subset_erase.2 ⟨hS, hw⟩
  have m1 : y ∈ unitsOff r (T.erase w) := mem_off.2 fun v e => by
    by_cases d : v = w
    · exact d ▸ hy
    · exact mem_off.1 hT v fun t => e (Finset.mem_erase.2 ⟨d, t⟩)
  have m2 : y * finitePlaceEmbedding w ((gv w y)⁻¹ * a) ∈ unitsOff r (insert w (T.erase w)) := mem_off.2 fun v e => by
    rw [Finset.mem_insert, not_or] at e
    rw [h1 v e.1]
    exact mem_off.1 m1 v e.2
  have e0 : rm (y * finitePlaceEmbedding w ((gv w y)⁻¹ * a)) = rm y :=
    Arcs.KernelSupportBounds.real_congr (show glInfiniteComponent (y * finitePlaceEmbedding w ((gv w y)⁻¹ * a)) = glInfiniteComponent y by rw [map_mul, J.1, mul_one])
  rw [ker_eq, ker_eq, fin_eq lf_eq_kv_of_notMem s1 m1, fin_eq lf_eq_kv_of_notMem (s1.trans (Finset.subset_insert _ _)) m2, Finset.prod_insert (Finset.notMem_erase _ _), e0,
    lf_eq_kv_of_notMem w hw, map_mul, J.2.1, mul_inv_cancel_left, mul_assoc, mul_comm (kv _ _ _ _)]
  congr 2
  · refine Finset.prod_congr rfl fun v hv => ?_
    have d := (Finset.mem_erase.1 hv).1
    rw [h1 v d]
    simp only [lf, only, ite_eq_right d, Pi.zero_apply]
  · simp only [only, ite_true]

theorem residueCardNegPow_shift_pow (s : ℂ) (j : ℕ) : qs w (s - 1 + r / 2) ^ j = qs w s ^ j * (q w ^ ((j : ℝ) * (1 - r / 2)) : ℝ) := by
  have h0 := zero_lt_one.trans (one_lt_q w)
  rw [qs, qs, ofReal_cpow h0.le, ← cpow_nat_mul, ← cpow_nat_mul, ← cpow_add _ _ (ofReal_ne_zero.2 h0.ne')]
  congr 1
  push_cast
  ring

theorem term (hw : w ∉ S) {Φ ψ : Fn (r + 1)} {s : ℂ} {j : ℕ} (hψ : IsSphericalForBlock w ψ) (he : ∀ g, gv w g = 1 → eulerFactorCoeff w (c · w) j (loc w Φ g) = whittakerFunction ψ g)
    (hi : Integrable (fun h => ker S K (only w c) h * cexp ((s - 1 + r / 2) * lnd h) * whittakerFunction Φ (up r.le_succ h)) Measure.haar)
    (hm : MeasurableSet {h : G ℚ r | ordDet (gv w h) = j}) :
    ∫ h in {h : G ℚ r | ordDet (gv w h) = j}, ker S K (only w c) h * cexp ((s - 1 + r / 2) * lnd h) * whittakerFunction Φ (up r.le_succ h) ∂Measure.haar =
      qs w s ^ j * zI S K 0 ψ s := by
  have h1 := hi.indicator hm
  have h2 := (split' (r := r) (v := w)).integrable_comp_of_integrable h1
  have h3 := integral_map (split' (r := r) (v := w)).measurable.aemeasurable ((split' (r := r) (v := w)).map_eq.symm ▸ h1.aestronglyMeasurable)
  rw [split'.map_eq] at h3
  rw [← integral_indicator hm, h3, zI, zeta, ← integral_const_mul]
  refine (integral_prod _ h2).trans ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := .haar) (s := comp w ⁻¹' RamanujanBound.Statement.maximalCompact r w)]
  · refine setIntegral_congr_fun (Grand.Jacquet.measurableSet_compact w) fun y (hy : gv w y ∈ KO w r) => ?_
    have J := (adelicAnalysis_aux_three_holds ℚ r).jF w
    have e1 : whittakerFunction ψ (up r.le_succ y) = whittakerFunction ψ (up r.le_succ y * finitePlaceEmbedding w (up r.le_succ (gv w y)⁻¹)) := by
      rw [whittakerFunction, ← (s_Rw_St_co1 ℚ (r + 1) 1).rt]
      simp only [hψ _ (inv_mem hy)]
    have e2 : gv w (up r.le_succ y * finitePlaceEmbedding w (up r.le_succ (gv w y)⁻¹)) = 1 := by
      rw [map_mul, localComponent_blockEmbedding₃, ((adelicAnalysis_aux_three_holds ℚ (r + 1)).jF w _).2.1, ← map_mul, mul_inv_cancel, map_one]
    change ∫ a, Set.indicator _ _ (y * finitePlaceEmbedding w ((gv w y)⁻¹ * a)) ∂muAt r w = _
    rw [e1, ← he _ e2, eulerFactorCoeff, Arcs.LocalHaarMeasure.int]
    simp only [← integral_const_mul]
    congr 1
    funext a
    have e3 : y * finitePlaceEmbedding w ((gv w y)⁻¹ * a) ∈ {h : G ℚ r | ordDet (gv w h) = j} ↔ ordDet a = j := by
      rw [Set.mem_ofPred_eq, map_mul, (J _).2.1, mul_inv_cancel_left]
    split_ifs with e
    · rw [Set.indicator_of_mem (e3.2 e), ker_split hw hy, exp_eq, exp_eq, Grand.Jacquet.power_mul, ← absPow_eq_power, apow_eq_qs_zpow_ordDet, ord_left (inv_mem hy), e, zpow_natCast, residueCardNegPow_shift_pow, loc,
        map_mul (up _), up_jFin, map_mul (up _), map_mul (finitePlaceEmbedding w), ← mul_assoc (up _ y)]
      ring
    · rw [Set.indicator_of_notMem (mt e3.1 e)]
      simp
  · intro y hy
    have : ker S K 0 y = 0 := by
      by_contra e
      exact hy (mem_off.1 (ker_zero_off e) w hw)
    simp [this]

end Kern
open Kern in
theorem s_only : St_only := by
  intro r hr S K Φ hΦ
  have hW := boundedContinuous_whittaker_up hΦ.toBc
  refine ⟨(diff_zeta hW.cont).comp (by fun_prop : Differentiable ℂ fun s : ℂ => s - 1 + r / 2), fun c hc w hw ψ hψ s hs => ?_⟩
  obtain ⟨C, hC⟩ := hW.bdd
  have hd : Disc S (only w c) := fun i v e => by
    rw [only]
    split_ifs
    · exact hc i v e
    · simp
  have hz : (r : ℝ) < (s - 1 + r / 2).re := by
    have : (0 : ℝ) ≤ r := r.cast_nonneg
    simp; linarith
  have hi := (ker_int (K := K) hr hd hz).mul_bdd hW.cont.aestronglyMeasurable (.of_forall hC)
  have hm (j : ℕ) : MeasurableSet {h : G ℚ r | ordDet (gv w h) = j} :=
    (((lc (f := ordDet) fun _ h g => ord_right h g).isOpen_fiber (j : ℤ)).preimage (continuous_localComponent₈ w)).measurableSet
  have H := hasSum_integral_iUnion hm (fun i j e => Set.disjoint_left.2 fun h a b => e (Nat.cast_injective (R := ℤ) (Eq.trans (Eq.symm a) b)))
    hi.integrableOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at H
  · simp only [fun j => term hw (hψ j).2.1 (hψ j).2.2 hi (hm j)] at H
    exact H
  · intro h hh
    have : ker S K (only w c) h = 0 := by
      by_contra e
      have := ord_ge (isIntegralAt_of_godementJacquetKernel_ne_zero _ _ _ ((ker_ne e).2.2 w hw))
      exact hh (Set.mem_iUnion.2 ⟨(ordDet (gv w h)).toNat, (Int.toNat_of_nonneg this).symm⟩)
    simp [this]

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
