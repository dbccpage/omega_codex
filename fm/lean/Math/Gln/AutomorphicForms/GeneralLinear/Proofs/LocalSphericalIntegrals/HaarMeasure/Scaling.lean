import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.HaarMeasure.Preservation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalMeasureScaling
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions

variable {k : Type} [Field k] [NumberField k] (hB : AdeleComponentProperties k) (v : Pl k)

abbrev LocalResidueField₃ : Type := IsLocalRing.ResidueField (v.adicCompletionIntegers k)
variable {v} in
def rp (ξ : LocalResidueField₃ v) : kv v := ((GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.rep v ξ : v.adicCompletionIntegers k) : kv v)

include hB

theorem lt_one_iff (y : kv v) : ‖y‖ < 1 ↔ Valued.v y < 1 := by
  have := ((hB.nrm v 1).2.2 y).1
  rw [norm_one, map_one] at this
  rw [← not_le, ← not_le, this]

theorem cover (hq : 1 < q v) : {x : kv v | ‖x‖ ≤ 1} = ⋃ ξ : LocalResidueField₃ v, (fun x => -rp ξ + x) ⁻¹' {y | ‖y‖ ≤ (q v)⁻¹} := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists v
  ext x
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hxO : x ∈ v.adicCompletionIntegers k := ((hB.nrm v x).1).1 hx
    set xo : v.adicCompletionIntegers k := ⟨x, hxO⟩
    refine ⟨IsLocalRing.residue _ xo, ?_⟩
    rw [neg_add_eq_sub, ← GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.norm_unif hB v hq ϖ hϖ]
    refine GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.le_unif hB v ϖ hϖ _ ?_
    have h := (GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.res_zero v (xo - GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.rep v (IsLocalRing.residue _ xo))).1
      (by rw [map_sub, GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.res_rep, sub_self])
    simpa [xo, rp] using h
  · rintro ⟨ξ, h⟩
    have e : x = (-rp ξ + x) + rp ξ := by ring
    rw [e]
    refine (((hB.nrm v _).2.2 _).2).trans (max_le (h.trans (inv_le_one_of_one_le₀ hq.le)) ?_)
    exact ((hB.nrm v _).1).2 (GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.rep v ξ).2

theorem disj (hq : 1 < q v) : Pairwise (Function.onFun Disjoint fun ξ : LocalResidueField₃ v => (fun x => -rp ξ + x) ⁻¹' {y : kv v | ‖y‖ ≤ (q v)⁻¹}) := by
  intro ξ ξ' hne
  refine Set.disjoint_left.2 fun x h1 h2 => hne ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at h1 h2
  have e : rp ξ - rp ξ' = (-rp ξ' + x) + -(-rp ξ + x) := by ring
  have h3 : ‖rp ξ - rp ξ'‖ < 1 := by
    rw [e]
    refine lt_of_le_of_lt (((hB.nrm v _).2.2 _).2) (max_lt (lt_of_le_of_lt h2 (inv_lt_one_of_one_lt₀ hq)) ?_)
    rw [norm_neg]; exact lt_of_le_of_lt h1 (inv_lt_one_of_one_lt₀ hq)
  have h4 := (GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.res_zero v (GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.rep v ξ - GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.rep v ξ')).2
    (by simpa [rp] using (lt_one_iff hB v _).1 h3)
  rw [map_sub, GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.res_rep, GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.res_rep, sub_eq_zero] at h4
  exact h4

theorem mu_D (hq : 1 < q v) (μ : Measure (kv v)) [μ.IsAddLeftInvariant] :
    μ {x | ‖x‖ ≤ 1} = ENNReal.ofReal (q v) * μ {y | ‖y‖ ≤ (q v)⁻¹} := by
  have : Fintype (LocalResidueField₃ v) := Fintype.ofFinite _
  have hm : MeasurableSet {y : kv v | ‖y‖ ≤ (q v)⁻¹} := (isClosed_le continuous_norm continuous_const).measurableSet
  rw [cover hB v hq, measure_iUnion (disj hB v hq) (fun ξ => (measurable_const_add _) hm), tsum_fintype]
  simp_rw [measure_preimage_add]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← GeneralLinearForms.Proofs₂.CompletedIntegersResidueField.card_res v, ENNReal.ofReal_natCast,
    Nat.card_eq_fintype_card]

omit hB in
theorem smul_O (c : (kv v)ˣ) : c • {x : kv v | ‖x‖ ≤ 1} = {y | ‖y‖ ≤ ‖c.val‖} := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Units.smul_def, smul_eq_mul, norm_mul,
    Units.val_inv_eq_inv_val, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 c.ne_zero), mul_one]

variable [LocallyCompactSpace (kv v)]

theorem chi_unit (c : (kv v)ˣ) (hc : ‖c.val‖ = 1) : distribHaarChar (kv v) c = 1 := by
  have h0 : (Measure.addHaar : Measure (kv v)) {x | ‖x‖ ≤ 1} ≠ 0 := ((O_open hB v).measure_pos _ ⟨0, by simp⟩).ne'
  have h1 : (Measure.addHaar : Measure (kv v)) {x | ‖x‖ ≤ 1} ≠ ∞ := (O_cpt hB v).measure_lt_top.ne
  exact distribHaarChar_eq_of_measure_smul_eq_mul h0 h1 (by rw [smul_O, hc]; simp)

theorem chi_unif (hq : 1 < q v) (c : (kv v)ˣ) (hc : Unif v c) : distribHaarChar (kv v) c = (Real.toNNReal (q v))⁻¹ := by
  have h0 : (Measure.addHaar : Measure (kv v)) {x | ‖x‖ ≤ 1} ≠ 0 := ((O_open hB v).measure_pos _ ⟨0, by simp⟩).ne'
  have h1 : (Measure.addHaar : Measure (kv v)) {x | ‖x‖ ≤ 1} ≠ ∞ := (O_cpt hB v).measure_lt_top.ne
  have hq0 : Real.toNNReal (q v) ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; linarith
  refine distribHaarChar_eq_of_measure_smul_eq_mul h0 h1 ?_
  rw [smul_O, GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.norm_unif hB v hq c hc, mu_D hB v hq, ENNReal.coe_inv hq0, ← mul_assoc]
  rw [show ENNReal.ofReal (q v) = ((Real.toNNReal (q v) : ℝ≥0) : ℝ≥0∞) from rfl,
    ENNReal.inv_mul_cancel (by exact_mod_cast hq0) ENNReal.coe_ne_top, one_mul]

theorem chi (hq : 1 < q v) (c : (kv v)ˣ) : (distribHaarChar (kv v) c : ℝ) = ‖c.val‖ := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists v
  have q0 : 0 < q v := by linarith
  have e : c = (c * ϖ ^ (-od c.val)) * ϖ ^ (od c.val) := by
    rw [mul_assoc, ← _root_.zpow_add, neg_add_cancel, zpow_zero, mul_one]
  have hu : ‖(c * ϖ ^ (-od c.val)).val‖ = 1 := by
    rw [Units.val_mul, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.norm_unif hB v hq ϖ hϖ,
      norm_eq_zpow_neg_order₃ hB v c, _root_.inv_zpow', neg_neg, ← zpow_add₀ q0.ne', neg_add_cancel, zpow_zero]
  conv_lhs => rw [e]
  rw [map_mul, chi_unit hB v _ hu, one_mul, map_zpow, chi_unif hB v hq ϖ hϖ, norm_eq_zpow_neg_order₃ hB v c, NNReal.coe_zpow,
    NNReal.coe_inv, Real.coe_toNNReal _ q0.le, _root_.inv_zpow']

theorem scal (hq : 1 < q v) (μ : Measure (kv v)) [μ.IsAddHaarMeasure] [μ.Regular] (c : (kv v)ˣ) :
    μ.map (c.val * ·) = ENNReal.ofReal ‖c.val‖⁻¹ • μ := by
  ext s hs
  rw [Measure.map_apply (by fun_prop : Continuous fun x : kv v => c.val * x).measurable hs, Measure.smul_apply, smul_eq_mul]
  have e : (c.val * ·) ⁻¹' s = c⁻¹ • s := by
    ext x; rw [Set.mem_inv_smul_set_iff]; rfl
  rw [e, ← distribHaarChar_mul, map_inv]
  congr 1
  rw [← chi hB v hq c, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]

end GeneralLinearForms.Proofs₂.SphericalMeasureScaling
