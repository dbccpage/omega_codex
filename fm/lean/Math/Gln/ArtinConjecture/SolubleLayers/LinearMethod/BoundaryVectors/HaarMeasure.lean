import Mathlib
noncomputable section
open MeasureTheory Metric Set IsUltrametricDist
namespace ArtinSoluble.L.Vec.MatrixStationaryPhase
variable {p : ℕ} [hp : Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

theorem digit (M : ℕ) {x : ℚ_[p]} (h : ‖x‖ ≤ 1) : ∃! k : Fin (p ^ M), ‖x - (k : ℕ)‖ ≤ ‖(p : ℚ_[p]) ^ M‖ := by
  obtain ⟨x, rfl⟩ : ∃ y : ℤ_[p], ↑y = x := ⟨⟨x, h⟩, rfl⟩
  have (k : ℕ) : ‖(x : ℚ_[p]) - k‖ ≤ ‖(p : ℚ_[p]) ^ M‖ ↔ x.toZModPow M = k := by
    rw [Padic.norm_p_pow]
    refine (PadicInt.norm_le_pow_iff_mem_span_pow (x - (k : ℤ_[p])) M).trans ?_
    simp [← PadicInt.ker_toZModPow, sub_eq_zero]
  simp only [this]
  exact ⟨⟨_, (x.toZModPow M).val_lt⟩, by simp, fun k e => Fin.ext (by simp [e, Nat.mod_eq_of_lt])⟩

theorem norm_le_one_of_near_digit {M k : ℕ} {x : ℚ_[p]} (h : ‖x - k‖ ≤ ‖(p : ℚ_[p]) ^ M‖) : ‖x‖ ≤ 1 := by
  rw [← Nat.cast_pow] at h
  simpa using (norm_add_le_max _ _).trans (max_le (h.trans (norm_natCast_le_one _ _)) (norm_natCast_le_one ℚ_[p] k))

theorem exists_line [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] :
    ∃ ν : Measure ℚ_[p], ν.IsAddHaarMeasure ∧ ∀ x a : ℚ_[p], a ≠ 0 → ν.real (closedBall x ‖a‖) = ‖a‖ := by
  obtain ⟨ν, _, h⟩ : ∃ ν : Measure ℚ_[p], ν.IsAddHaarMeasure ∧ ν (closedBall 0 1) = 1 :=
    ⟨.addHaarMeasure ⟨⟨_, isCompact_closedBall 0 1⟩, 0, ball_subset_interior_closedBall (by simp)⟩, inferInstance, Measure.addHaarMeasure_self⟩
  replace h : ν.real (closedBall 0 1) = 1 := by simp [Measure.real, h]
  have p0 := hp.out.ne_zero
  have st (M : ℕ) (a : ℚ_[p]) (a0 : a ≠ 0) : ν.real (closedBall 0 ‖a‖) = p ^ M * ν.real (closedBall 0 ‖p ^ M * a‖) := by
    have m (x k c : ℚ_[p]) : x ∈ closedBall (k * a) ‖c * a‖ ↔ ‖x / a - k‖ ≤ ‖c‖ := by
      rw [mem_closedBall_iff_norm, show x - k * a = (x / a - k) * a by field_simp]; simp [a0]
    have : closedBall 0 ‖a‖ = ⋃ k : Fin (p ^ M), closedBall ((k : ℕ) * a) ‖p ^ M * a‖ := Set.ext fun x => by
      have := m x 0 1
      rw [zero_mul, one_mul, sub_zero, norm_one] at this
      simp only [mem_iUnion, m, this]
      exact ⟨fun h => (digit M h).exists, fun ⟨_, h⟩ => norm_le_one_of_near_digit h⟩
    rw [this, measureReal_iUnion_fintype (fun i j c => disjoint_left.2 fun x u v => c (by rw [m] at u v; exact (digit M (norm_le_one_of_near_digit u)).unique u v))
      (fun _ => measurableSet_closedBall) fun _ => measure_closedBall_lt_top.ne]
    simp only [Measure.addHaar_real_closedBall_center ν (_ * a)]; simp
  refine ⟨ν, ‹_›, fun x a a0 => ?_⟩
  rw [Measure.addHaar_real_closedBall_center, Padic.norm_eq_zpow_neg_valuation a0]
  obtain ⟨n, e | e⟩ := a.valuation.eq_nat_or_neg
  · have := st n 1 one_ne_zero
    rw [norm_one, h] at this
    simpa [e] using eq_inv_of_mul_eq_one_right this.symm
  · simpa [e, p0, h] using st n (p ^ n)⁻¹ (by simp [p0])

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V] [MeasurableSpace V] [BorelSpace V]

theorem change_of (μ : Measure V) [μ.IsAddHaarMeasure] (F : V →ₗ[ℚ_[p]] V) (i : Function.Injective F) {S : Set V} {r : ℝ}
    (h0 : μ.real S ≠ 0) (h : μ.real S = r * μ.real (F ⁻¹' S)) (f : V → ℂ) : ∫ x, f x ∂μ = r * ∫ x, f (F x) ∂μ := by
  have := FiniteDimensional.proper ℚ_[p] V
  let E := (LinearEquiv.ofInjectiveEndo F i).toContinuousLinearEquiv
  have m : MeasurableEmbedding F := E.toHomeomorph.measurableEmbedding
  obtain ⟨c, e⟩ : ∃ c : NNReal, μ.map F = c • μ := ⟨_, (μ.map E).isAddLeftInvariant_eq_smul μ⟩
  have : r * c = 1 := mul_right_cancel₀ h0 (by
    rw [one_mul, mul_assoc]; refine Eq.trans ?_ h.symm
    simp [Measure.real, ← m.map_apply, e])
  rw [← m.integral_map, e, integral_smul_nnreal_measure, NNReal.smul_def, ← Complex.real_smul, smul_smul, this, one_smul]

def lat (b : Module.Basis I ℚ_[p] V) : OpenAddSubgroup V :=
  (closedBall_openAddSubgroup (I → ℚ_[p]) one_pos).comap b.equivFun.toAddMonoidHom b.equivFunL.continuous

omit [MeasurableSpace V] [BorelSpace V] in
theorem mem_lat {b : Module.Basis I ℚ_[p] V} {x} : x ∈ lat b ↔ ∀ i, ‖b.equivFun x i‖ ≤ 1 :=
  (mem_closedBall_zero_iff (a := b.equivFun x)).trans (pi_norm_le_iff_of_nonneg zero_le_one)

structure IsStd (b : Module.Basis I ℚ_[p] V) (μ : Measure V) : Prop where
  change : ∀ F : V →ₗ[ℚ_[p]] V, F.det ≠ 0 → ∀ f : V → ℂ, ∫ x, f x ∂μ = ‖F.det‖ * ∫ x, f (F x) ∂μ
  sum : ∀ (M : ℕ) (f : V → ℂ), (∀ x, ∀ y ∈ lat b, f (x + (p : ℚ_[p]) ^ M • y) = f x) →
    ∫ x in lat b, f x ∂μ = (∑ k : I → Fin (p ^ M), f (∑ i, (k i : ℕ) • b i)) / (p ^ M) ^ Fintype.card I

theorem exists_std (b : Module.Basis I ℚ_[p] V) : ∃ μ : Measure V, μ.IsAddHaarMeasure ∧ IsStd b μ := by
  borelize ℚ_[p]
  obtain ⟨μ, _, box⟩ : ∃ μ : Measure (I → ℚ_[p]), μ.IsAddHaarMeasure ∧ ∀ c a : I → ℚ_[p], (∀ i, a i ≠ 0) →
      μ.real {x | ∀ i, ‖x i - c i‖ ≤ ‖a i‖} = ∏ i, ‖a i‖ := by
    obtain ⟨ν, _, h⟩ := exists_line (p := p)
    refine ⟨.pi fun _ => ν, inferInstance, fun c a a0 => ?_⟩
    rw [show {x : I → ℚ_[p] | ∀ i, ‖x i - c i‖ ≤ ‖a i‖} = univ.pi fun i => closedBall (c i) ‖a i‖ by ext; simp [dist_eq_norm],
      Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => h _ _ (a0 i)
  have ne (a) (a0 : ∀ i, a i ≠ 0) := (box 0 a a0).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => norm_ne_zero_iff.2 (a0 i))
  have inj {A : Matrix I I ℚ_[p]} (h : A.det ≠ 0) : Function.Injective A.mulVecLin :=
    Matrix.mulVec_injective_iff_isUnit.2 (A.isUnit_iff_isUnit_det.2 h.isUnit)
  have ch (A : Matrix I I ℚ_[p]) (h : A.det ≠ 0) : ∀ f : _ → ℂ, ∫ x, f x ∂μ = ‖A.det‖ * ∫ x, f (A.mulVecLin x) ∂μ := by
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero (fun A => ∀ f : _ → ℂ, ∫ x, f x ∂μ = ‖A.det‖ * ∫ x, f (A.mulVecLin x) ∂μ) A h
      (fun a h => ?_) (fun t => ?_) fun A B _ _ a b f => by rw [a, b]; simp [mul_assoc]
    · have a0 : ∀ i, a i ≠ 0 := by simpa [Finset.prod_eq_zero_iff] using h
      refine change_of μ _ (inj h) (ne a a0) ?_
      have := box 0 1 (by simp)
      simp at this
      rw [box 0 a a0]; simp [Matrix.mulVec_diagonal, a0, this]
    · obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[p] ‖t.c‖
      have c0 : c ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hc)
      have st (e : ℚ_[p]) (he : ‖e‖ ≤ ‖c‖) (x : I → ℚ_[p]) (h : ∀ i, ‖x i‖ ≤ ‖if i = t.i then c else 1‖) (i) :
          ‖(Matrix.transvection t.i t.j e).mulVec x i‖ ≤ ‖if i = t.i then c else 1‖ := by
        rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
        refine (norm_add_le_max _ _).trans (max_le (h i) ?_)
        by_cases k : i = t.i
        · simpa [k, t.hij.symm] using norm_mul_le_of_le he (h t.j)
        · simp [k]
      refine change_of μ _ (inj (by simp)) (ne (fun i => if i = t.i then c else 1) fun i => by split_ifs <;> simp [c0]) ?_
      simp only [t.det, norm_one, one_mul, Pi.zero_apply, sub_zero]
      refine congrArg _ (Set.ext fun x => ⟨st _ hc.le x, fun h => ?_⟩)
      simpa [Matrix.TransvectionStruct.toMatrix, Matrix.transvection_mul_transvection_same _ _ t.hij] using st (-t.c) (by simpa using hc.le) _ h
  have m : MeasurableEmbedding b.equivFun.symm := b.equivFunL.symm.toHomeomorph.measurableEmbedding
  refine ⟨μ.map b.equivFun.symm, b.equivFunL.symm.isAddHaarMeasure_map μ, fun F h f => ?_, fun M f h => ?_⟩
  · rw [m.integral_map, m.integral_map, ch (F.toMatrix b b) (by simpa), LinearMap.det_toMatrix]
    refine congrArg _ (congrArg _ (funext (b.equivFun.surjective.forall.2 fun x => congrArg f ?_)))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]; exact F.toMatrix_mulVec_repr b b x
  have p0 : (p : ℚ_[p]) ^ M ≠ 0 := by simp [hp.out.ne_zero]
  let S (k : I → Fin (p ^ M)) := {x : I → ℚ_[p] | ∀ i, ‖x i - (k i : ℕ)‖ ≤ ‖(p : ℚ_[p]) ^ M‖}
  have mS (k) : MeasurableSet (S k) := by
    simp only [S, setOf_forall]; exact .iInter fun i => (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have vS (k) : μ.real (S k) = _ := box _ _ fun _ => p0
  have eS (k) : EqOn (fun x => f (b.equivFun.symm x)) (fun _ => f (∑ i, (k i : ℕ) • b i)) (S k) := fun x hx => by
    refine Eq.trans (congrArg f ?_) (h _ (b.equivFun.symm fun i => (x i - (k i : ℕ)) / p ^ M) (mem_lat.2 fun i => ?_))
    · simp [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ p0, sub_smul, Nat.cast_smul_eq_nsmul]
    · rw [LinearEquiv.apply_symm_apply, norm_div]; exact div_le_one_of_le₀ (hx i) (norm_nonneg _)
  have : b.equivFun.symm ⁻¹' lat b = ⋃ k, S k := Set.ext fun x => by
    rw [mem_preimage, SetLike.mem_coe, mem_lat, LinearEquiv.apply_symm_apply, mem_iUnion]
    exact ⟨fun h => ⟨_, fun i => (digit M (h i)).exists.choose_spec⟩, fun ⟨_, h⟩ i => norm_le_one_of_near_digit (h i)⟩
  rw [m.setIntegral_map, this, integral_iUnion_fintype mS
    (fun k l c => disjoint_left.2 fun x u v => c (funext fun i => (digit M (norm_le_one_of_near_digit (u i))).unique (u i) (v i)))
    (fun k => (integrableOn_const fun c => by simpa [Measure.real, c, hp.out.ne_zero] using (vS k).symm).congr_fun (eS k).symm (mS k)), Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by rw [setIntegral_congr_fun (mS k) (eS k)]; simp [vS, div_eq_inv_mul]

end ArtinSoluble.L.Vec.MatrixStationaryPhase
