import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.InvariantIntegral.RightInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.TriangularInvariantIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.BorelIntegrationFormula GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}
  {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)}

def BoundedEntriesSet (C : ℝ) : Set (GL (Fin n) K) := ⋂ a : Fin n, ⋂ b : Fin n, ({x | ‖x.val a b‖ ≤ C} ∩ {x | ‖(x⁻¹).val a b‖ ≤ C})

theorem mem_boundedEntriesSet_iff (C : ℝ) (x : GL (Fin n) K) : x ∈ BoundedEntriesSet C ↔ HasEntriesBoundedBy C x := by
  simp only [BoundedEntriesSet, Set.mem_iInter, Set.mem_inter_iff]
  exact Iff.rfl

theorem measurableSet_boundedEntriesSet (C : ℝ) : MeasurableSet (BoundedEntriesSet C : Set (GL (Fin n) K)) := by
  refine IsClosed.measurableSet (isClosed_iInter fun a => isClosed_iInter fun b => IsClosed.inter ?_ ?_)
  · exact isClosed_le (continuous_norm.comp (Units.continuous_val.matrix_elem a b)) continuous_const
  · exact isClosed_le (continuous_norm.comp ((Units.continuous_val.comp continuous_inv).matrix_elem a b)) continuous_const

def ph (ν : Measure (GL (Fin n) K)) (S : Set (GL (Fin n) K)) (x : GL (Fin n) K) : ℝ≥0∞ := ν {κ | x * κ ∈ S}

theorem measurable_ph (ν : Measure (GL (Fin n) K)) [SFinite ν] {S : Set (GL (Fin n) K)} (hS : MeasurableSet S) :
    Measurable (ph ν S) :=
  measurable_measure_prodMk_left (ν := ν) (s := (fun x : GL (Fin n) K × GL (Fin n) K => x.1 * x.2) ⁻¹' S)
    (measurable_mul hS)

theorem ph_mul_right_of_mem_Kp {ν : Measure (GL (Fin n) K)} (hν : IsHaarProbabilityOn (Kp n) ν) {S : Set (GL (Fin n) K)} (hS : MeasurableSet S)
    (x : GL (Fin n) K) (κ : GL (Fin n) K) (hκ : κ ∈ Kp n) : ph ν S (x * κ) = ph ν S x := by
  have h1 : MeasurableSet {κ' | x * κ' ∈ S} := measurable_const_mul x hS
  have h2 := Measure.map_apply (μ := ν) (measurable_const_mul κ) h1
  rw [(hν.inv κ hκ).1] at h2
  unfold ph
  rw [h2]
  congr 1
  ext κ'
  simp [mul_assoc]

theorem bn_of_le_of_bn {C D : ℝ} (h : C ≤ D) {x : GL (Fin n) K} (hx : HasEntriesBoundedBy C x) : HasEntriesBoundedBy D x :=
  fun a b => ⟨(hx a b).1.trans h, (hx a b).2.trans h⟩

theorem pos (hL : Lc μ Kp Ts) {ν : Measure (GL (Fin n) K)} (hν : IsHaarProbabilityOn (Kp n) ν) :
    ∃ N : ℕ, Q μ (ph ν (BoundedEntriesSet (N : ℝ))) 1 ≠ 0 := by
  have := hL.haar
  have := hν.prob
  by_contra! h
  have h1 : ∀ᵐ b ∂(Measure.pi fun _ : Tri n => μ), ∀ N : ℕ, W b * ph ν (BoundedEntriesSet (N : ℝ)) (bb b * 1) = 0 :=
    ae_all_iff.2 fun N => (lintegral_eq_zero_iff (meas_W.mul ((measurable_ph ν (measurableSet_boundedEntriesSet _)).comp (measurable_bb.mul_const 1)))).1 (h N)
  obtain ⟨b, hb, hN⟩ := ((ae_diag hL).and h1).exists
  obtain ⟨N, hN'⟩ := exists_nat_ge (GodementJacquet.sz (bb b))
  have h2 : ph ν (BoundedEntriesSet (N : ℝ)) (bb b * 1) = 0 := (mul_eq_zero.1 (hN N)).resolve_left (W_ne b hb)
  have h3 : ∀ᵐ κ ∂ν, κ ∉ {κ | bb b * 1 * κ ∈ BoundedEntriesSet (N : ℝ)} := measure_eq_zero_iff_ae_notMem.1 h2
  obtain ⟨κ, hκ, hκ'⟩ := (hν.ae.and h3).exists
  refine hκ' ((mem_boundedEntriesSet_iff _ _).2 ?_)
  rw [mul_one]
  have := BorelZetaIntegralFormula.bn_sz_mul_mul_left (bb b) κ 1 zero_le_one ((hL.cpt n).2 κ hκ).1
  rw [mul_one] at this
  exact bn_of_le_of_bn hN' this

theorem fin' (hL : Lc μ Kp Ts) {ν : Measure (GL (Fin n) K)} (hν : IsHaarProbabilityOn (Kp n) ν) (C : ℝ) (hC : 0 ≤ C) :
    Q μ (ph ν (BoundedEntriesSet C)) 1 ≠ ⊤ := by
  have := hL.haar
  have := hν.prob
  have hC' : 0 ≤ ((n : ℝ) + 1) * C * 1 := by positivity
  have hb : ∀ᵐ b ∂(Measure.pi fun _ : Tri n => μ), W b * ph ν (BoundedEntriesSet C) (bb b * 1) ≤
      (Metric.closedBall (0 : Tri n → K) (((n : ℝ) + 1) * C * 1)).indicator
        (fun _ => ENNReal.ofReal (∏ i : Fin n, (((n : ℝ) + 1) * C * 1) ^ (i.val + 1))) b := by
    refine (ae_diag hL).mono fun b hb => ?_
    by_cases hB : HasEntriesBoundedBy (((n : ℝ) + 1) * C * 1) (bb b)
    · have hm : b ∈ Metric.closedBall (0 : Tri n → K) (((n : ℝ) + 1) * C * 1) := by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hC']
        intro q
        have := (hB q.1.1 q.1.2).1
        rw [bb_val_eq_tri b hb] at this
        simpa [tri, of_apply, dif_pos q.2] using this
      rw [Set.indicator_of_mem hm]
      refine (mul_le_mul' le_rfl prob_le_one).trans ?_
      rw [mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
      rw [← inv_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have hu : IsUpperTriangularMatrix₂ (bb b).val := by rw [bb_val_eq_tri b hb]; exact isUpperTriangularMatrix_triangular b
      have h1 := inv_diag (bb b) hu i
      have h2 : (bb b).val i i = b (dgT i) := by rw [bb_val_eq_tri b hb]; exact BorelZetaIntegralFormula.tri_diag b i
      rw [h2] at h1
      have h3 : ‖b (dgT i)‖⁻¹ = ‖(bb b).inv i i‖ := by
        rw [eq_comm]; exact eq_inv_of_mul_eq_one_left (by rw [← norm_mul, h1, norm_one])
      rw [h3]
      exact (hB i i).2
    · have h0 : ph ν (BoundedEntriesSet C) (bb b * 1) = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 (hν.ae.mono fun κ hκ hm => hB ?_)
        have h1 : HasEntriesBoundedBy C (bb b * κ) := by
          have := (mem_boundedEntriesSet_iff _ _).1 hm
          rwa [mul_one] at this
        have h2 := ZetaParabolicFormula.bn_mul_succ_mul (bb b * κ) κ⁻¹ hC zero_le_one h1 ((hL.cpt n).2 κ⁻¹ ((Kp n).inv_mem hκ)).1
        rwa [mul_inv_cancel_right] at h2
      rw [h0, mul_zero]
      exact zero_le
  refine (lt_of_le_of_lt (lintegral_mono_ae hb) ?_).ne
  rw [lintegral_indicator_const measurableSet_closedBall]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ _).measure_lt_top

end GeneralLinearForms.GodementJacquet.TriangularInvariantIntegral
