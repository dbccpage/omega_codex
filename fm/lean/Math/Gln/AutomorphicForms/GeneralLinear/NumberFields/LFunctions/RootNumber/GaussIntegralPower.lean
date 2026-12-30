import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.GaussIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂.GodementJacquetTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS
open GeneralLinearForms.Proofs₂.DeepTwistGaussSums (P unit_near determinantExpansion_val_aux characterTestFunction_val Tch_mem_TsF norm_scaled_entry_le_one norm_pv_mul_norm_pv_sq_eq_one mul_ev)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_sum_le_adicCompletion₂ ev_add B0_meas)
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def ch0 (χ : (Ad k)ˣ →* ℂ) (l : Pl k) (x : l.adicCompletion k) : ℂ := if h : x = 0 then 0 else cu χ l (Units.mk0 x h)
def scaledLocalAddCharacter (a : (Ad k)ˣ) (l : Pl k) (x : l.adicCompletion k) : ℂ := psi (ev l (-pv l a.val * x))
instance instProperSpaceAdicCompletionRingOfIntegers (l : Pl k) : ProperSpace (l.adicCompletion k) := (s_GodementJacquet_St_lcF k l).1
instance instSecondCountableTopologyAdicCompletionRingOfIntegers_automorphicForms (l : Pl k) : SecondCountableTopology (l.adicCompletion k) := secondCountable_of_proper

theorem ch0_val (χ : (Ad k)ˣ →* ℂ) (l : Pl k) (u : (l.adicCompletion k)ˣ) : ch0 χ l u = cu χ l u := by simp [ch0]
theorem ch0_mul (χ : (Ad k)ˣ →* ℂ) (l : Pl k) (x y) : ch0 χ l (x * y) = ch0 χ l x * ch0 χ l y := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [ch0, hx, hy, ← localCharacter_mul₆]
theorem localAddChar_add (a : (Ad k)ˣ) (l : Pl k) (x y) : scaledLocalAddCharacter a l (x + y) = scaledLocalAddCharacter a l x * scaledLocalAddCharacter a l y := by simp only [scaledLocalAddCharacter, mul_add, ev_add, (adelic_analysis_additive_character k).1]
theorem psi_cont (l : Pl k) : Continuous fun x => psi (ev l x) := (adelic_analysis_additive_character k).2.2.1.comp ((adelic_analysis_basis_statement k).cont.2.2 l).2
theorem psi_dif {D : (Ad k)ˣ} (hD : IsDif D) (l : Pl k) (z) (h : ‖z‖ ≤ ‖pv l D.val‖) : psi (ev l z) = 1 := by
  have := (hD.2.2 l (z / pv l D.val)).2 (by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)) 1 norm_one.le
  rwa [mul_ev (adelic_analysis_basis_statement k), mul_one, mul_div_cancel₀ _ (idele_component_ne_zero_congruence l D)] at this
theorem P_iff {l : Pl k} {t} {x : Mx n _} : P l t x ↔ x ∈ Metric.closedBall (of.symm 1) ‖t‖ := by
  rw [mem_closedBall_iff_norm, norm_matrix_le_iff_entries _ _ (norm_nonneg _)]; rfl
theorem P_kl {l : Pl k} {t} (t0 : t ≠ 0) (t1 : ‖t‖ < 1) {x : Mx n _} (h : P l t x) : ∃ κ ∈ PrincipalCongruenceSubgroup₉ l n t, κ.val = of x :=
  have hu := unit_near (adelic_analysis_basis_statement k) l t t0 t1 x h
  ⟨hu.unit, (ball_kl (adelic_analysis_basis_statement k) l _ t1 hu.unit).1 ((norm_matrix_le_iff_entries _ _ (norm_nonneg _)).2 h), rfl⟩

section
variable {T : Finset (Pl k)} {N a D : (Ad k)ˣ} {χ : (Ad k)ˣ →* ℂ} (hp : TwistingDatum T N a χ) (l : Pl k) (hN : ‖pv l N.val‖ < 1)
include hp hN
theorem ch0_meas : Measurable (ch0 χ l) := by
  refine measurable_of_continuousOn_compl_singleton 0 fun x (hx : x ≠ 0) => ContinuousAt.continuousWithinAt ?_
  have c : Continuous fun y => y / x - 1 := by fun_prop
  refine ((((psi_cont l).comp (c.const_mul (pv l a.val))).const_mul (ch0 χ l x)).continuousAt (x := x)).congr ?_
  filter_upwards [eventually_ne_nhds hx, (c.norm.tendsto x).eventually_le_const (show _ < ‖pv l N.val‖ by simpa [hx] using idele_component_ne_zero_congruence l N)] with y h0 h1
  conv_rhs => rw [← mul_div_cancel₀ y hx, ch0_mul, ch0, dif_neg hx, ch0, dif_neg (div_ne_zero h0 hx), determinantExpansion_val_aux (adelic_analysis_basis_statement k) (adelicAnalysis_aux_three_holds k 1) hp l (Units.mk0 (y / x) _) hN h1]
  rw [ch0, dif_neg hx]; rfl

theorem gi_bd (t : l.adicCompletion k) : Measurable (GaussIntegrand₂ (n := n) (scaledLocalAddCharacter a l) (ch0 χ l) ‖t‖) ∧ ∀ x : Mx n _, ‖GaussIntegrand₂ (scaledLocalAddCharacter a l) (ch0 χ l) ‖t‖ x‖ ≤ (Metric.closedBall (of.symm 1) ‖t‖).indicator 1 x := by
  refine ⟨Measurable.ite ((Set.ext fun _ => P_iff : {x : Mx n _ | P l t x} = _) ▸ measurableSet_closedBall :) (((psi_cont l).comp (by fun_prop)).measurable.mul
    ((ch0_meas hp l hN).comp (show Continuous fun x : Mx n (l.adicCompletion k) => (of x).det from Continuous.matrix_det continuous_id).measurable)) measurable_const, fun x => ?_⟩
  unfold GaussIntegrand₂
  split_ifs with h
  · rw [Set.indicator_of_mem (P_iff.1 h), norm_mul, scaledLocalAddCharacter, (adelic_analysis_additive_character k).2.1, one_mul, ch0]
    split_ifs
    · simp
    · exact (hp.ch.abs _).le
  · rw [norm_zero]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem testFunction_val (hD : IsDif D) (μ : Measure (l.adicCompletion k)) [μ.IsAddHaarMeasure] : ∃ c : ℝ, 0 < c ∧ ∀ x : Mx n _,
    LocalMatrixFourierTransform₂ l μ (DetCharacterTestFunction χ l (pv l N.val)) (fun i j => -pv l a.val * x j i) = if P l (pv l (N * D).val) x then c * conj (scaledLocalAddCharacter a l (∑ i, x i i)) else 0 := by
  have t0 := norm_pos_iff.2 (idele_component_ne_zero_congruence l N)
  have d0 := norm_pos_iff.2 (idele_component_ne_zero_congruence l D)
  have nm := norm_pv_mul_norm_pv_sq_eq_one hp l
  have e : ∀ (x : Mx n (l.adicCompletion k)) i j, -pv l a.val * x j i + pv l a.val * (1 : Matrix (Fin n) (Fin n) _) i j = -pv l a.val * (x j i - (1 : Matrix (Fin n) (Fin n) _) j i) := fun x i j => by
    simp only [Matrix.one_apply, eq_comm (a := i)]; ring
  refine ⟨(muM μ n n).real (Metric.closedBall (of.symm 1) ‖pv l N.val‖), ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ t0).ne' measure_closedBall_lt_top.ne, fun x => ?_⟩
  split_ifs with h
  · rw [← real_smul, ← integral_indicator_const _ measurableSet_closedBall, LocalMatrixFourierTransform₂]
    refine congrArg _ (funext fun y => ?_)
    rw [characterTestFunction_val adelic_analysis_basis_statement adelic_analysis_additive_character (adelicAnalysis_aux_three_holds k 1) hp l hN, Set.indicator_apply, ite_mul, zero_mul]
    refine if_ctx_congr P_iff (fun hy => ?_) fun _ => rfl
    have : pv l a.val * ∑ i, (y i i - 1) + ∑ i, ∑ j, y i j * (-pv l a.val * x j i) = -pv l a.val * ∑ i, x i i +
        ∑ i, ∑ j, (y i j - (1 : Matrix (Fin n) (Fin n) _) i j) * (-pv l a.val * (x j i - (1 : Matrix (Fin n) (Fin n) _) j i)) := by
      simp only [← e, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.one_apply, mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    rw [← map_mul, ← (adelic_analysis_additive_character k).1, ← ev_add, this, ev_add, (adelic_analysis_additive_character k).1, psi_dif hD l (∑ i, _), mul_one, scaledLocalAddCharacter]
    refine norm_sum_le_adicCompletion₂ (adelic_analysis_basis_statement k) l _ _ d0.le fun i _ => norm_sum_le_adicCompletion₂ (adelic_analysis_basis_statement k) l _ _ d0.le fun j _ => ?_
    have h2 := h j i
    rw [Units.val_mul, map_mul, norm_mul] at h2
    rw [norm_mul, norm_mul, norm_neg, ← one_mul ‖pv l D.val‖, ← nm]
    exact (mul_le_mul (P_iff.2 hy i j) (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity) t0.le).trans_eq (by ring)
  · by_contra hF
    refine h fun j i => ?_
    have h1 := norm_scaled_entry_le_one adelic_analysis_basis_statement adelic_analysis_additive_character (adelicAnalysis_aux_three_holds k 1) hp hD l μ hN _ hF i j
    rw [e, norm_mul, norm_mul, norm_mul, norm_inv, norm_neg, mul_assoc, inv_mul_le_iff₀ d0, mul_one] at h1
    rw [Units.val_mul, map_mul, norm_mul, ← one_mul ‖x j i - _‖, ← nm]
    exact (mul_le_mul_of_nonneg_left h1 t0.le).trans_eq' (by ring)
end

variable [AdeleTopologyProperties k]
theorem integral_local_factor_one_place (l : Pl k) (μ : Measure (l.adicCompletion k)) [μ.IsAddHaarMeasure] (M : (Ad k)ˣ) (hM : ‖pv l M.val‖ < 1) : ∃ c : ℝ, 0 < c ∧ ∀ (F : Mx n _ → ℂ) (R : G k n → ℂ), Measurable F →
    (∀ x, F x ≠ 0 → P l (pv l M.val) x) → (∀ κ ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val), ∀ y, R (y * finitePlaceEmbedding l κ) = R y) → Integrable (fun y => F (gv l y).val * R y) Measure.haar →
    ∫ y, F (gv l y).val * R y ∂Measure.haar = c * (∫ x, F x ∂muM μ n n) * ∫ y in CongruenceSetAt l n (pv l M.val), R y ∂Measure.haar := by
  have Bs := adelic_analysis_basis_statement k
  have C := adelicAnalysis_aux_three_holds k n
  obtain ⟨c, hc, h⟩ := s_LocalZetaFunction_haarSplitsAtOnePlace k l n μ _ (idele_component_ne_zero_congruence l M) hM.le
  refine ⟨c, hc, fun F R mF sF hR hi => ?_⟩
  rw [h _ hi, mul_assoc]
  refine congrArg ((c : ℂ) * ·) ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_Av Bs C l M) fun y hy => ?_
  have dt := fun κ h => GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ (m := n) Bs l κ h
  have h1 := ((s_GodementJacquet_St_lin _ μ _ _ (s_GodementJacquet_St_lcF2 k l μ ‹_›)).2 n n).2.2.1 (gv l y)
  rw [dt _ hy.1, inv_one, one_pow, ENNReal.ofReal_one, one_smul] at h1
  have h2 := integral_map (μ := muM μ n n) (show Continuous fun x : Mx n (l.adicCompletion k) => of.symm ((gv l y).val * of x) from continuous_const.matrix_mul continuous_id).measurable.aemeasurable mF.aestronglyMeasurable
  rw [h1] at h2
  beta_reduce
  rw [h2, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ex0, map_mul, (C.jF l _).2.1]
  by_cases h0 : F (of.symm ((gv l y).val * of x)) = 0
  · rw [h0]
    split_ifs
    · rw [zero_mul]; exact mul_eq_zero_of_left (mul_eq_zero_of_left h0 _) _
    · simp
  obtain ⟨κ, hκ, e⟩ := P_kl (idele_component_ne_zero_congruence l M) hM (sF _ h0)
  have e2 : ((gv l y)⁻¹ * κ).val = of x := by rw [Units.val_mul, e]; exact Units.inv_mul_cancel_left _ _
  have hu : IsUnit (of x) := ⟨_, e2⟩
  have m : hu.unit ∈ KlS Bs C l (pv l M.val) := by
    rw [← (Units.ext e2 : (gv l y)⁻¹ * κ = hu.unit)]
    exact (KlS Bs C l _).mul_mem ((KlS Bs C l _).inv_mem hy) hκ
  have d1 := dt _ m.1
  rw [hu.unit_spec] at d1
  rw [dif_pos hu, hR _ m, d1, one_pow, inv_one, ofReal_one, mul_one, Units.val_mul, hu.unit_spec]; rfl

theorem integral_local_factor_finset (T : Finset (Pl k)) (μ : ∀ l : Pl k, Measure (l.adicCompletion k)) (hμ : ∀ l, (μ l).IsAddHaarMeasure) (M : (Ad k)ˣ) (F : ∀ l : Pl k, Mx n (l.adicCompletion k) → ℂ)
    (h : ∀ l ∈ T, ‖pv l M.val‖ < 1 ∧ Measurable (F l) ∧ (∀ x, ‖F l x‖ ≤ 1) ∧ ∀ x, F l x ≠ 0 → P l (pv l M.val) x) : ∃ c : ℝ, 0 < c ∧ ∀ R : G k n → ℂ,
    (∀ l ∈ T, ∀ κ ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val), ∀ y, R (y * finitePlaceEmbedding l κ) = R y) → Integrable R Measure.haar →
    ∫ y, (∏ l ∈ T, F l (gv l y).val) * R y ∂Measure.haar = c * (∏ l ∈ T, ∫ x, F l x ∂muM (μ l) n n) * ∫ y in CongruenceSetAtPlaces n T M, R y ∂Measure.haar := by
  have C := adelicAnalysis_aux_three_holds k n
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun R _ _ => by simp [CongruenceSetAtPlaces]⟩
  | insert u T hu ih =>
    obtain ⟨c, hc, ih⟩ := ih fun l hl => h l (Finset.mem_insert_of_mem hl)
    have mu := Finset.mem_insert_self u T
    have := hμ u
    obtain ⟨c₀, hc₀, h0⟩ := integral_local_factor_one_place (n := n) u (μ u) M (h u mu).1
    refine ⟨c₀ * c, mul_pos hc₀ hc, fun R hR hi => ?_⟩
    have mA := measurableSet_Av (adelic_analysis_basis_statement k) C u M
    have ne : ∀ {l w : Pl k}, w ≠ l → ∀ (y : G k n) κ, gv w (y * finitePlaceEmbedding l κ) = gv w y := fun e y κ => by rw [map_mul, (C.jF _ _).2.2 _ e, mul_one]
    have i1 := hi.bdd_mul (f := fun y => ∏ l ∈ insert u T, F l (gv l y).val) (c := 1)
      (Finset.measurable_prod _ fun l hl => (h l hl).2.1.comp (Units.continuous_val.comp (C.cont.2.2 l)).measurable).aestronglyMeasurable
      (.of_forall fun y => (norm_prod _ _).trans_le (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l hl => (h l hl).2.2.1 _))
    simp only [Finset.prod_insert hu, mul_assoc] at i1 ⊢
    rw [h0 _ _ (h u mu).2.1 (h u mu).2.2.2 (fun κ hκ y => by
      rw [hR u mu κ hκ, Finset.prod_congr rfl fun l hl => by rw [ne (ne_of_mem_of_not_mem hl hu)]]) i1, ← integral_indicator mA]
    simp only [Set.indicator_mul_right _ (f := fun y : G k n => ∏ l ∈ T, F l (gv l y).val)]
    rw [ih _ (fun l hl κ hκ y => by simp only [Set.indicator_apply, CongruenceSetAt, Set.mem_setOf_eq, ne (ne_of_mem_of_not_mem hl hu).symm, hR l (Finset.mem_insert_of_mem hl) κ hκ]) (hi.indicator mA),
      setIntegral_indicator mA, show CongruenceSetAtPlaces n T M ∩ CongruenceSetAt u n (pv u M.val) = CongruenceSetAtPlaces n (insert u T) M by ext; simp [CongruenceSetAtPlaces, CongruenceSetAt, and_comm]]
    push_cast; ring

def gam (ν : ∀ l : Pl k, Measure (l.adicCompletion k)) (T : Finset (Pl k)) (N a D : (Ad k)ˣ) (χ : (Ad k)ˣ →* ℂ) : ℂ :=
  ∏ l ∈ T, conj (∫ u, G1 (scaledLocalAddCharacter a l) (ch0 χ l) ‖pv l (N * D).val‖ u ∂ν l)

open scoped Matrix.Norms.Operator in
theorem integral_twist_eq_gauss_pow {T : Finset (Pl k)} {N a D M : (Ad k)ˣ} {χ : (Ad k)ˣ →* ℂ} (hp : TwistingDatum T N a χ) (hD : IsDif D) (μ ν : ∀ l : Pl k, Measure (l.adicCompletion k))
    (hμ : ∀ l, (μ l).IsAddHaarMeasure) (hν : ∀ l, (ν l).IsAddHaarMeasure) (al : ∀ l : Pl k, (l.adicCompletion k)ˣ)
    (h : ∀ l ∈ T, (al l).val = -pv l a.val ∧ ‖pv l N.val‖ < 1 ∧ ‖pv l (N * D).val‖ ≤ ‖pv l M.val‖ ∧ ‖pv l M.val‖ < 1) :
    (∀ l ∈ T, ∀ y : Mx n (l.adicCompletion k), PsT N χ μ l y ≠ 0 → ∃ κ ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val), ∀ i j, y i j = (al l).val * κ.val i j) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ R : G k n → ℂ, Lev T M R → Integrable (fun y => fT T al (PsT N χ μ) χ y * R y) Measure.haar →
      ∫ y, fT T al (PsT N χ μ) χ y * R y ∂Measure.haar = ρ * gam ν T N a D χ ^ n * ∫ y in CongruenceSetAtPlaces n T M, R y ∂Measure.haar := by
  have Bs := adelic_analysis_basis_statement k
  have C := adelicAnalysis_aux_three_holds k n
  choose! c hc hF using fun l (hl : l ∈ T) => testFunction_val (n := n) hp l (h l hl).2.1 hD (μ l)
  have hs : ∀ l ∈ T, ∀ y : Mx n (l.adicCompletion k), PsT N χ μ l y ≠ 0 → ∃ κ ∈ PrincipalCongruenceSubgroup₉ l n (pv l M.val), ∀ i j, y i j = (al l).val * κ.val i j := fun l hl y hy => by
    have := hF l hl fun i j => (al l)⁻¹.val * y j i
    simp only [← (h l hl).1, Units.mul_inv_cancel_left] at this
    obtain ⟨κ, hκ, e⟩ := P_kl (idele_component_ne_zero_congruence l M) (h l hl).2.2.2 (x := fun i j => (al l)⁻¹.val * y j i) fun i j =>
      ((by_contra fun h => hy (this.trans (if_neg h)) : P l _ _) i j).trans (h l hl).2.2.1
    exact ⟨tG κ, kl_tr C hκ, fun i j => by rw [show (tG κ).val i j = κ.val j i from rfl, e]; exact (Units.mul_inv_cancel_left _ _).symm⟩
  have ts := fun l (hl : l ∈ T) => Tch_mem_TsF (n := n) adelic_analysis_basis_statement adelic_analysis_additive_character (adelicAnalysis_aux_three_holds k 1) hp l (h l hl).2.1
  obtain ⟨c', hm⟩ := integral_fT_mul_eq_mul_setIntegral s_LocalZetaFunction_St_bit s_LocalZetaFunction_modulusWithGivenComponent s_ClassAdmissibility_St_eM everyPlace_unim_holds Bs C T M N al (PsT N χ μ) χ (fun l hl => (h l hl).2.1.le)
    (fun l hl => s_LocalZetaFunction_St_fvT k l n (μ l) _ (ts l hl)) ts hs
  have bd := fun m l (hl : l ∈ T) => gi_bd (n := m) hp l (h l hl).2.1 (pv l (N * D).val)
  let F : ∀ l : Pl k, Mx n (l.adicCompletion k) → ℂ := fun l x => conj (GaussIntegrand₂ (scaledLocalAddCharacter a l) (ch0 χ l) ‖pv l (N * D).val‖ x)
  have hFb : ∀ l ∈ T, ‖pv l M.val‖ < 1 ∧ Measurable (F l) ∧ (∀ x, ‖F l x‖ ≤ 1) ∧ ∀ x, F l x ≠ 0 → P l (pv l M.val) x := fun l hl =>
    ⟨(h l hl).2.2.2, continuous_conj.measurable.comp (bd n l hl).1, fun x => (norm_conj _).trans_le (((bd n l hl).2 x).trans (Set.indicator_le_self' (fun _ _ => zero_le_one) x)),
      fun x hx i j => ((by_contra fun h => hx ((congrArg conj (if_neg h)).trans (map_zero _)) : P l _ _) i j).trans (h l hl).2.2.1⟩
  obtain ⟨c₁, hc₁, h1⟩ := integral_local_factor_finset T ν hν M F hFb
  have hg : ∀ l ∈ T, ∃ r : ℝ, 0 < r ∧ ∫ x, F l x ∂muM (ν l) n n = r * conj (∫ u, G1 (scaledLocalAddCharacter a l) (ch0 χ l) ‖pv l (N * D).val‖ u ∂ν l) ^ n := fun l hl => by
    have a0 := norm_pos_iff.2 (idele_component_ne_zero_congruence l a)
    obtain ⟨r, hr, e⟩ := gauss (ν l) (ρ := ‖pv l D.val‖ / ‖pv l a.val‖) (norm_pos_iff.2 (idele_component_ne_zero_congruence l (N * D))) ((h l hl).2.2.1.trans_lt (h l hl).2.2.2) (localAddChar_add a l) (ch0_mul χ l)
      ((ch0_val χ l 1).trans (localCharacter_one χ l)) ((psi_cont l).comp (by fun_prop)) (div_pos (norm_pos_iff.2 (idele_component_ne_zero_congruence l D)) a0)
      (fun x hx => psi_dif hD l _ (by rwa [norm_mul, norm_neg, ← le_div_iff₀' a0]))
      (fun m => ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall).mono' (bd m l hl).1.aestronglyMeasurable (.of_forall (bd m l hl).2)) n
    exact ⟨r, hr, by rw [integral_conj, e]; simp⟩
  choose! r hr hg using hg
  have e : ∀ y, fT T al (PsT N χ μ) χ y = (∏ l ∈ T, c l : ℝ) * ∏ l ∈ T, F l (gv l y).val := fun y => by
    rw [fT, ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [fl, (h l hl).1, PsT, hF l hl (gv l y).val, ← ch0_val, ite_mul]
    simp only [F, GaussIntegrand₂, P, apply_ite conj, map_mul, map_zero, mul_ite, mul_zero, zero_mul, mul_assoc]; rfl
  refine ⟨hs, (∏ l ∈ T, c l) * c₁ * ∏ l ∈ T, r l, mul_pos (mul_pos (Finset.prod_pos hc) hc₁) (Finset.prod_pos hr), fun R hR hi => ?_⟩
  have fin := GeneralLinearForms.Proofs₂.FactorisationAtPlaces.B0_fin (reduction_theory_aux_two k n) C
  have iR := (integrableOn_const (C := (1 : ℂ)) fin.ne).integrable_indicator (B0_meas adelicAnalysis_aux_three_holds)
  have inv : ∀ κ y : G k n, glInfiniteComponent κ = 1 → (∀ u, gv u κ ∈ KO u n) → (GammaMultiplicativity.B0 k n).indicator (fun _ => (1 : ℂ)) (y * κ) = (GammaMultiplicativity.B0 k n).indicator (fun _ => 1) y := fun κ y e1 e2 => by
    simp only [Set.indicator_apply, GammaMultiplicativity.B0, Set.mem_setOf_eq, map_mul, e1, mul_one]
    exact if_congr (and_congr_right fun _ => forall_congr' fun u => mul_mem_cancel_right (e2 u)) rfl rfl
  have h2 := hm _ (fun κ y hκ => inv κ y (Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hκ.1))) fun u => (hκ.2.2 u).1) (by
    simp only [e, mul_assoc]
    exact (iR.bdd_mul (c := 1) (Finset.measurable_prod _ fun l hl => (hFb l hl).2.1.comp (Units.continuous_val.comp (C.cont.2.2 l)).measurable).aestronglyMeasurable
      (.of_forall fun y => (norm_prod _ _).trans_le (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l hl => (hFb l hl).2.2.1 _))).const_mul _)
  simp only [e, mul_assoc] at h2
  rw [integral_const_mul, h1 _ (fun l _ κ hκ y => inv _ y (C.jF l κ).1 fun u => by
    rcases eq_or_ne u l with rfl | e
    · rw [(C.jF _ κ).2.1]; exact hκ.1
    · rw [(C.jF _ κ).2.2 u e]; exact one_mem _) iR, ← mul_assoc, Finset.prod_congr rfl hg] at h2
  rw [hm R hR hi, ← mul_right_cancel₀ _ h2]
  · simp only [gam, Finset.prod_mul_distrib, Finset.prod_pow]; push_cast; ring
  rw [setIntegral_indicator (B0_meas adelicAnalysis_aux_three_holds), setIntegral_const, real_smul, mul_one, ofReal_ne_zero]
  exact (ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ (mem_of_superset (C.opn (1 / 2) M one_half_pos) fun y hy => by exact ⟨fun l _ => hy.2.2 l, hy.1, fun u => (hy.2.2 u).1⟩)).ne'
    ((measure_mono Set.inter_subset_right).trans_lt fin).ne).ne'

end GeneralLinearForms.EpsilonFactors₂.GodementJacquetTwist
