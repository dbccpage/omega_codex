import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.RightHalfPlane.LocalFactor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

open GeneralLinearForms.Proofs₂.AsaiPeriod GeneralLinearForms.Proofs₂.ArchimedeanEntryBound GeneralLinearForms.Proofs₂.FinitePlaceFactorisation

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem residueCard_cpow_shift (hq0 : 0 < q v) (s w : ℂ) (hw : w = s + (n - 1) / 2) : qs v w * ((√(q v) : ℝ) : ℂ) ^ ((n : ℤ) - 1) = qs v s := by
  have hsq : ((√(q v) : ℝ) : ℂ) = exp (((Real.log (q v) : ℝ) : ℂ) / 2) := by
    conv_lhs => rw [← Real.exp_log hq0, ← Real.exp_half]
    push_cast; rfl
  have h0 : (q v : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  unfold qs
  rw [Complex.cpow_def_of_ne_zero h0, Complex.cpow_def_of_ne_zero h0, hsq, ← Complex.exp_int_mul, ← Complex.exp_add,
    ← Complex.ofReal_log hq0.le, hw]
  congr 1; push_cast; ring

theorem eul_tw (A : Multiset ℂ) (e Z : ℂ) : eulerFactorPolynomial (A.map (· * e)) Z = eulerFactorPolynomial A (e * Z) := by
  unfold eulerFactorPolynomial; rw [Multiset.map_map]; congr 1
  exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp]; ring

theorem eul_fac (hq : NumberFieldPlaces.St_q1) (hmuv : LocalSphericalIntegrals.LocalHaarMeasureProperties) (htam : MatrixZetaIntegrals.TamagawaUnramifiedZeta) {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) {e : ℂ} (hch : IsUnramifiedWithValueAt χ v e)
    {ϖ : (kv v)ˣ} {ω : GL (Fin n) (kv v) → ℂ} {A : Multiset ℂ} (hϖ : Unif v ϖ) (hZ : Zon ϖ A ω) (h1 : A.card = n) (h2 : A.prod ≠ 0)
    (h3 : ∀ z ∈ A, ‖z‖ ≤ q v) (s w : ℂ) (hs : 1 < s.re) (hw : w = s + (n - 1) / 2) :
    HasSum (fun x : GL (Fin n) (kv v) ⧸ KO v n =>
      if Inv x.out then ω x.out * (e * qs v w) ^ od (GeneralLinearGroup.det x.out).val else 0) (eulerFactorPolynomial (A.map (· * e)) (qs v s))⁻¹ := by
  have hq1 : 1 < q v := lt_of_lt_of_le one_lt_two ((hq k).1 v)
  have hq0 : 0 < q v := by linarith
  have he : ‖e‖ = 1 := by
    have := character_localIdele_eq_zpow_order hmuv hch ϖ
    rw [(((hmuv k v).2.2.2.1 ϖ).2.2.2.1 hϖ), zpow_one] at this
    rw [← this]; exact hχ.abs _
  have key : e * qs v w * ((√(q v) : ℝ) : ℂ) ^ ((n : ℤ) - 1) = e * qs v s := by rw [mul_assoc, residueCard_cpow_shift hq0 s w hw]
  have := htam k v n ϖ A ω (e * qs v w) hϖ h1 h2 hZ (fun z hz => by
    rw [key, norm_mul, norm_mul, he, one_mul]
    have h4 : ‖qs v s‖ < (q v)⁻¹ := by
      unfold qs
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, ← Real.rpow_neg_one]
      exact Real.rpow_lt_rpow_of_exponent_lt hq1 (by simpa using hs)
    calc ‖z‖ * ‖qs v s‖ ≤ q v * ‖qs v s‖ := mul_le_mul_of_nonneg_right (h3 z hz) (norm_nonneg _)
      _ < q v * (q v)⁻¹ := mul_lt_mul_of_pos_left h4 hq0
      _ = 1 := mul_inv_cancel₀ hq0.ne')
  rw [key] at this
  rw [eul_tw]; exact this

theorem isClosed_coe_maximalCompact (hc : AdelicGLComponentProperties k n) (v : Pl k) : IsClosed (KO v n : Set (GL (Fin n) (kv v))) := by
  have e : (KO v n : Set (GL (Fin n) (kv v))) = ⋂ a, ⋂ b, ({y | ‖y.val a b‖ ≤ 1} ∩ {y | ‖(y⁻¹).val a b‖ ≤ 1}) := by
    ext y
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe]
    exact hc.ko v y
  rw [e]
  refine isClosed_iInter fun a => isClosed_iInter fun b => IsClosed.inter ?_ ?_
  · exact isClosed_le (continuous_norm.comp (Units.continuous_val.matrix_elem a b)) continuous_const
  · exact isClosed_le (continuous_norm.comp (Units.continuous_coe_inv.matrix_elem a b)) continuous_const

theorem isClosed_KS (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) : IsClosed (IntegralAwayFrom S : Set (G k n)) := by
  have e : (IntegralAwayFrom S : Set (G k n)) = ⋂ v, ⋂ (_ : v ∉ S), gv v ⁻¹' (KO v n : Set (GL (Fin n) (kv v))) := by
    ext y; simp [IntegralAwayFrom]
  rw [e]
  exact isClosed_iInter fun v => isClosed_iInter fun _ => (isClosed_coe_maximalCompact hc v).preimage (hc.cont.2.2 v)

theorem near_eq (N : (Ad k)ˣ) : {y : G k n | Near Set.univ (1 / 2) N y} = {y | ‖(glInfiniteComponent y).val - 1‖ ≤ 1 / 2} ∩ CongruenceUnits₂ N := by
  ext y
  simp only [Near, IsTrivialOff, CongruenceUnits₂, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ, not_true_eq_false, false_imp_iff, implies_true, true_and]

theorem measurableSet_UN_of_measurableSet_Near (hc : AdelicGLComponentProperties k n) {N : (Ad k)ˣ} (h : MeasurableSet {y : G k n | Near Set.univ (1 / 2) N y}) :
    MeasurableSet (CongruenceUnits₂ N : Set (G k n)) := by
  have e : (CongruenceUnits₂ N : Set (G k n)) = fp ⁻¹' {y : G k n | Near Set.univ (1 / 2) N y} := by
    ext y
    rw [near_eq, Set.mem_preimage, Set.mem_inter_iff, finitePart_mem_congruenceUnits_iff hc, Set.mem_ofPred_eq, ginf_fp_eq_one₂ hc]
    simp
  rw [e]
  have : Continuous (fp : G k n → G k n) := ((hc.cont.2.1.comp hc.cont.1).inv).mul continuous_id
  exact this.measurable h

theorem near_fin [AdeleTopologyProperties k] (hc : AdelicGLComponentProperties k n) (ho : ReductionTheory.OmApi k n) (N : (Ad k)ˣ) :
    (Measure.haar : Measure (G k n)) {y : G k n | Near Set.univ (1 / 2) N y} < ⊤ := by
  refine lt_of_le_of_lt (measure_mono ?_) (ho.cpt 2).measure_lt_top
  intro y hy a b
  have ko := fun w => (hc.ko w _).1 (hy.2.2 w).1
  exact ⟨⟨(bd _ hy.1 a b).1, fun w => (ko w a b).1⟩, ⟨(bd _ hy.1 a b).2, fun w => (ko w a b).2⟩⟩

theorem jE_mul_mem_UN_iff (hc : AdelicGLComponentProperties k n) (N : (Ad k)ˣ) (x : GL (Fin n) (EE k)) (y : G k n) : jE x * y ∈ CongruenceUnits₂ N ↔ y ∈ CongruenceUnits₂ N := by
  unfold CongruenceUnits₂
  have : ∀ v, gv v (jE x * y) = gv v y := fun v => by rw [map_mul, (hc.jE x).2 v, one_mul]
  simp only [Set.mem_ofPred_eq, this]

end GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall
