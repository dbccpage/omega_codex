import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.LargeElements
import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleCompactness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis NumberField.mixedEmbedding NumberField.InfinitePlace

variable {k : Type} [Field k] [NumberField k]

theorem logNorm_integral_idele_le_add (hb : AdeleComponentProperties k) (a : (Ad k)ˣ) (ha : IsIntegralAdele₂ a.val) (v : Pl k) :
    RankinSelbergDefinitions.ln a ≤ Real.log (mixedEmbedding.norm (pinf a.val)) + Real.log ‖pv v a.val‖ ∧
      0 < mixedEmbedding.norm (pinf a.val) ∧ 0 < ‖pv v a.val‖ := by
  have hu : ∀ w : Pl k, ‖pv w a.val‖ * ‖pv w (a⁻¹).val‖ = 1 := fun w => by
    rw [← norm_mul, ← map_mul, a.mul_inv, map_one, norm_one]
  have hpos : ∀ w : Pl k, 0 < ‖pv w a.val‖ := fun w =>
    lt_of_le_of_ne (norm_nonneg _) (left_ne_zero_of_mul_eq_one (hu w)).symm
  have hN1 : mixedEmbedding.norm (pinf a.val) * mixedEmbedding.norm (pinf (a⁻¹).val) = 1 := by
    rw [← map_mul, ← map_mul, a.mul_inv, map_one, map_one]
  have hN : 0 < mixedEmbedding.norm (pinf a.val) :=
    lt_of_le_of_ne (mixedEmbedding.norm_nonneg _) (left_ne_zero_of_mul_eq_one hN1).symm
  refine ⟨?_, hN, hpos v⟩
  have hfin : {w : Pl k | ¬ (‖pv w a.val‖ ≤ 1 ∧ ‖pv w (a⁻¹).val‖ ≤ 1)}.Finite :=
    Filter.eventually_cofinite.1 ((hb.ae a.val).and (hb.ae (a⁻¹).val))
  have hsub : Function.mulSupport (fun w : Pl k => ‖pv w a.val‖) ⊆ ↑(insert v hfin.toFinset) := by
    intro w hw
    by_contra hn
    apply hw
    have hw' : w ∉ hfin.toFinset := fun h => hn (Finset.mem_insert_of_mem h)
    rw [Set.Finite.mem_toFinset] at hw'
    have hw2 : ‖pv w (a⁻¹).val‖ ≤ 1 := by
      by_contra h
      exact hw' fun h' => h h'.2
    have := hu w
    have h0 := norm_nonneg (pv w (a⁻¹).val)
    show ‖pv w a.val‖ = 1
    nlinarith [ha w, hw2, hpos w]
  have hP : ∏ w ∈ (insert v hfin.toFinset).erase v, ‖pv w a.val‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun w _ => ha w
  have hP0 : 0 < ∏ w ∈ (insert v hfin.toFinset).erase v, ‖pv w a.val‖ := Finset.prod_pos fun w _ => hpos w
  simp only [RankinSelbergDefinitions.ln]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
    ← Finset.mul_prod_erase _ (fun w => ‖pv w a.val‖) (Finset.mem_insert_self v _), ← Real.log_mul hN.ne' (hpos v).ne']
  exact Real.log_le_log (mul_pos hN (mul_pos (hpos v) hP0))
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hP) hN.le)

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → AdelesLocallyCompact → St_bas → St_box → AllIdeleLogNormProperties → St_cpt := by
  intro hq hadl hbas hbox hln k _ _ C c
  have := hadl k
  have hb := hbas k
  have hl := hln k
  have hq2 := (hq k).1
  haveI := (hq k).2.1
  obtain ⟨v0⟩ := (inferInstance : Nonempty (Pl k))
  have hβ : 0 < min 1 (Real.exp c / BallNormBound k C) := lt_min one_pos (div_pos (Real.exp_pos c) (zero_lt_PB C))
  have hδ : 0 < min 1 (Real.exp (c - Real.log (BallNormBound k C))) := lt_min one_pos (Real.exp_pos _)
  have hT : {v : Pl k | q v ≤ (min 1 (Real.exp (c - Real.log (BallNormBound k C))))⁻¹}.Finite := fin_T _
  have hy : ∀ v : Pl k, ∃ y : v.adicCompletion k, y ≠ 0 ∧ (min 1 (Real.exp (c - Real.log (BallNormBound k C))))⁻¹ ≤ ‖y‖ :=
    fun v => exists_ne_zero_le_norm_adicCompletion hb v (hq2 v) _
  let f : ∀ v : Pl k, v.adicCompletion k := fun v =>
    if v ∈ {v : Pl k | q v ≤ (min 1 (Real.exp (c - Real.log (BallNormBound k C))))⁻¹} then (hy v).choose else 1
  have hf0 : ∀ v, f v ≠ 0 := fun v => by
    by_cases h : v ∈ {v : Pl k | q v ≤ (min 1 (Real.exp (c - Real.log (BallNormBound k C))))⁻¹}
    · simp only [f, if_pos h]; exact (hy v).choose_spec.1
    · simp only [f, if_neg h]; exact one_ne_zero
  have hev : ∀ᶠ v in cofinite, v ∉ {v : Pl k | q v ≤ (min 1 (Real.exp (c - Real.log (BallNormBound k C))))⁻¹} :=
    Filter.eventually_cofinite.2 (hT.subset fun v hv => by simpa using hv)
  have hf1 : ∀ v ∉ {v : Pl k | q v ≤ (min 1 (Real.exp (c - Real.log (BallNormBound k C))))⁻¹}, f v = 1 := fun v h => by
    simp only [f, if_neg h]
  obtain ⟨m, hm1, hm2⟩ := hb.ex 1 f (hev.mono fun v hv => by rw [hf1 v hv, norm_one])
  obtain ⟨m', hm'1, hm'2⟩ := hb.ex 1 (fun v => (f v)⁻¹) (hev.mono fun v hv => by rw [hf1 v hv, inv_one, norm_one])
  have hmm : m * m' = 1 := hb.ext _ _ (by rw [map_mul, hm1, hm'1, mul_one, map_one])
    (fun v => by rw [map_mul, hm2, hm'2, map_one, mul_inv_cancel₀ (hf0 v)])
  have hK' : IsCompact ((fun x => m * x) '' box (min 1 (Real.exp c / BallNormBound k C))⁻¹) :=
    (hbox k _).image (continuous_const_mul m)
  have hK : IsCompact {a : (Ad k)ˣ | a.val ∈ box C ∧ (a⁻¹).val ∈ (fun x => m * x) '' box (min 1 (Real.exp c / BallNormBound k C))⁻¹} := by
    have := (Units.isClosedEmbedding_embedProduct (α := Ad k)).isCompact_preimage
      ((hbox k C).prod (hK'.image MulOpposite.continuous_op))
    convert this using 1
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Units.embedProduct_apply, Set.mem_prod, Set.mem_image,
      MulOpposite.op_inj, exists_eq_right]
  refine hK.of_isClosed_subset ((((hbox k C).isClosed.preimage Units.continuous_val)).inter
    (isClosed_le continuous_const hl.cont)) ?_
  rintro a ⟨ha, hc⟩
  refine ⟨ha, ?_⟩
  have hall := fun v => logNorm_integral_idele_le_add hb a ha.2 v
  have hNpos := (hall v0).2.1
  have hNle : mixedEmbedding.norm (pinf a.val) ≤ BallNormBound k C := mixedEmbedding_norm_le_ballNormBound C _ ha.1
  have hlogN : Real.log (mixedEmbedding.norm (pinf a.val)) ≤ Real.log (BallNormBound k C) := Real.log_le_log hNpos hNle
  have hN : Real.exp c ≤ mixedEmbedding.norm (pinf a.val) := by
    have h1 := Real.log_nonpos (norm_nonneg _) (ha.2 v0)
    have h2 : c ≤ Real.log (mixedEmbedding.norm (pinf a.val)) := by linarith [(hall v0).1]
    exact (Real.exp_le_exp.2 h2).trans_eq (Real.exp_log hNpos)
  have hav : ∀ v, min 1 (Real.exp (c - Real.log (BallNormBound k C))) ≤ ‖pv v a.val‖ := fun v => by
    refine (min_le_right _ _).trans ?_
    have h2 : c - Real.log (BallNormBound k C) ≤ Real.log ‖pv v a.val‖ := by linarith [(hall v).1]
    exact (Real.exp_le_exp.2 h2).trans_eq (Real.exp_log (hall v).2.2)
  refine ⟨m' * (a⁻¹).val, ⟨?_, ?_⟩, ?_⟩
  · rw [map_mul, hm'1, one_mul]
    exact inf_inv C c _ _ (by rw [← map_mul, a.mul_inv, map_one]) ha.1 hN
  · intro v
    have hu : ‖pv v a.val‖ * ‖pv v (a⁻¹).val‖ = 1 := by
      rw [← norm_mul, ← map_mul, a.mul_inv, map_one, norm_one]
    rw [map_mul, hm'2, norm_mul, norm_inv, eq_inv_of_mul_eq_one_right hu]
    have hapos := (hall v).2.2
    by_cases hvT : v ∈ {v : Pl k | q v ≤ (min 1 (Real.exp (c - Real.log (BallNormBound k C))))⁻¹}
    · have hfv : f v = (hy v).choose := by simp only [f, if_pos hvT]
      have norms_le_uniformBound := (hy v).choose_spec.2
      rw [← hfv] at norms_le_uniformBound
      have e1 : ‖f v‖⁻¹ ≤ min 1 (Real.exp (c - Real.log (BallNormBound k C))) := by
        have := inv_anti₀ (inv_pos.2 hδ) norms_le_uniformBound
        rwa [inv_inv] at this
      have e2 : ‖pv v a.val‖⁻¹ ≤ (min 1 (Real.exp (c - Real.log (BallNormBound k C))))⁻¹ := inv_anti₀ hδ (hav v)
      calc ‖f v‖⁻¹ * ‖pv v a.val‖⁻¹ ≤ min 1 (Real.exp (c - Real.log (BallNormBound k C))) *
            (min 1 (Real.exp (c - Real.log (BallNormBound k C))))⁻¹ := mul_le_mul e1 e2 (inv_nonneg.2 hapos.le) hδ.le
        _ = 1 := mul_inv_cancel₀ hδ.ne'
    · rw [hf1 v hvT, norm_one, inv_one, one_mul]
      have hlt : (min 1 (Real.exp (c - Real.log (BallNormBound k C))))⁻¹ < q v := by simpa using hvT
      have h1 : 1 / q v < ‖pv v a.val‖ := by
        rw [one_div]; exact (inv_lt_of_inv_lt₀ hδ hlt).trans_le (hav v)
      have hne : pv v a.val ≠ 0 := norm_pos_iff.1 hapos
      rw [fin_one hb v (hq2 v) _ hne (ha.2 v) h1, inv_one]
  · show m * (m' * (a⁻¹).val) = (a⁻¹).val
    rw [← mul_assoc, hmm, one_mul]

end GeneralLinearForms.Proofs₂.IdeleCompactness
