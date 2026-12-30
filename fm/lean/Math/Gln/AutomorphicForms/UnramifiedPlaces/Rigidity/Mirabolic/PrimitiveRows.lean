import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart01

open NumberField IsDedekindDomain Filter Topology RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.MirabolicUnfolding
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top

theorem lastRow_eq_last₃ {R : Type} [CommRing R] {r : ℕ} (g : GL (Fin (r + 1)) R) : lastRow₄ g = g.val (Fin.last r) := by
  unfold lastRow₄ lastEntry
  rw [Finset.sum_eq_single (Fin.last r)]
  · simp
  · intro b _ hb
    have : b.val + 1 ≠ r + 1 := fun e => hb (Fin.ext (by simpa using e))
    exact if_neg this
  · simp

theorem row_of_unit {R : Type} [CommRing R] {r : ℕ} (x : Fin (r + 1) → R) (j : Fin (r + 1)) (h : IsUnit (x j)) :
    ∃ g : GL (Fin (r + 1)) R, g.val (Fin.last r) = x := by
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) R := updateRow 1 j x
  have hB : B.det = x j := by
    have := Matrix.cramer_transpose_apply (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) x j
    rw [transpose_one, cramer_one] at this
    exact this.symm
  have hu : IsUnit (B.submatrix (Equiv.swap j (Fin.last r)) id) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_permute, hB]
    refine IsUnit.mul ?_ h
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap j (Fin.last r))) with e | e <;> simp [e]
  refine ⟨hu.unit, funext fun b => ?_⟩
  rw [hu.unit_spec]
  simp [B]

theorem unit_inf (x : EE ℚ) (h : x ≠ 0) : IsUnit x := by
  have re : ∀ w : InfinitePlace ℚ, w.IsReal := fun w => Subsingleton.elim Rat.infinitePlace w ▸ Rat.isReal_infinitePlace
  rw [Prod.isUnit_iff, Pi.isUnit_iff, Pi.isUnit_iff]
  refine ⟨fun w => isUnit_iff_ne_zero.2 fun e => h (Prod.ext (funext fun w' => ?_) (funext fun w' => ?_)), fun w => ?_⟩
  · rw [show w' = w from Subtype.ext (Subsingleton.elim _ _)]; exact e
  · exact absurd w'.2 (InfinitePlace.not_isComplex_iff_isReal.2 (re _))
  · exact absurd w.2 (InfinitePlace.not_isComplex_iff_isReal.2 (re _))

theorem norm_step (v : Pl ℚ) (y : v.adicCompletion ℚ) (h : ‖y‖ < 1) : q v * ‖y‖ ≤ 1 := by
  have q2 : (1 : ℝ) < q v := lt_of_lt_of_le one_lt_two ((numberFieldPlaces_residueCard_holds ℚ).1 v)
  by_cases e : y = 0
  · simp [e]
  have e1 : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 e
  have e2 := (((adelic_analysis_basis_statement ℚ).nrm v y).2.1 (-WithZero.log (Valued.v y))).1 (by rw [neg_neg, WithZero.exp_log e1])
  rw [neg_neg] at e2
  rw [e2] at h ⊢
  have j0 : WithZero.log (Valued.v y) < 0 := (zpow_lt_one_iff_right₀ q2).1 h
  rw [← zpow_one_add₀ (by linarith)]
  exact zpow_le_one_of_nonpos₀ q2.le (by omega)

theorem row_of_prim {r : ℕ} (y : Fin (r + 1) → Ad ℚ) (hi : ∀ i, IsIntegralAdele₂ (y i)) (h1 : {v : Pl ℚ | ∀ i, ‖pv v (y i)‖ < 1}.Finite)
    (h2 : ∀ v : Pl ℚ, ∃ i, pv v (y i) ≠ 0) (h3 : ∃ i, pinf (y i) ≠ 0) : ∃ g : G ℚ (r + 1), g.val (Fin.last r) = y := by
  have B := adelic_analysis_basis_statement ℚ
  obtain ⟨i, h3⟩ := h3
  obtain ⟨e, he⟩ := row_of_unit (fun i => pinf (y i)) i (unit_inf _ h3)
  have loc : ∀ v : Pl ℚ, ∃ f : GL (Fin (r + 1)) (v.adicCompletion ℚ), f.val (Fin.last r) = (fun i => pv v (y i)) ∧
      ((¬ ∀ i, ‖pv v (y i)‖ < 1) → f ∈ KO v (r + 1)) := by
    intro v
    by_cases h : ∀ i, ‖pv v (y i)‖ < 1
    · obtain ⟨j, hj⟩ := h2 v
      obtain ⟨f, hf⟩ := row_of_unit (fun i => pv v (y i)) j (isUnit_iff_ne_zero.2 hj)
      exact ⟨f, hf, fun h' => absurd h h'⟩
    · obtain ⟨j, hj⟩ := not_forall.1 h
      have n1 : ‖pv v (y j)‖ = 1 := le_antisymm (hi j v) (not_lt.1 hj)
      have n0 : pv v (y j) ≠ 0 := fun e => by simp [e] at n1
      obtain ⟨f, hf⟩ := row_of_unit (R := v.adicCompletionIntegers ℚ) (fun i => ⟨pv v (y i), (B.nrm v _).1.1 (hi i v)⟩) j
        (IsUnit.of_mul_eq_one ⟨(pv v (y j))⁻¹, (B.nrm v _).1.1 (by rw [norm_inv, n1, inv_one])⟩ (Subtype.ext (mul_inv_cancel₀ n0)))
      refine ⟨GeneralLinearGroup.map (v.adicCompletionIntegers ℚ).subtype f, funext fun i => ?_, fun _ => ⟨f, rfl⟩⟩
      exact congrArg Subtype.val (congrFun hf i)
  choose f hf hK using loc
  obtain ⟨g, g1, g2⟩ := (adelicAnalysis_aux_three_holds ℚ (r + 1)).ex e f (by
    rw [eventually_cofinite]
    exact h1.subset fun v hv => by by_contra h; exact hv (hK v h))
  refine ⟨g, funext fun i => B.ext _ _ ?_ fun v => ?_⟩
  · have := congrFun he i
    rw [← g1] at this; exact this
  · have := congrFun (hf v) i
    rw [← g2] at this; exact this

variable [AdeleTopologyProperties ℚ]

theorem cantelli {ι : Type} [Countable ι] (n : ℕ) (a : ι → (Ad ℚ)ˣ) (h : Summable fun j => Real.exp (-ln (a j)) ^ n) (b : (Ad ℚ)ˣ) (R : ℝ) :
    ∀ᵐ x ∂muP ℚ (Fin n), {j | ∀ i, (a j).val * (b.val * x i) ∈ box R}.Finite := by
  have := (adelicAnalysis_measure_holds ℚ).1
  have hK := adelic_analysis_box_statement ℚ R
  have e : ∀ j, muP ℚ (Fin n) {x | ∀ i, (a j).val * (b.val * x i) ∈ box R} =
      ENNReal.ofReal (Real.exp (-ln (a j)) ^ n) * (ENNReal.ofReal (Real.exp (-ln b)) * muA ℚ (box R)) ^ n := by
    intro j
    have e1 : {x : Fin n → Ad ℚ | ∀ i, (a j).val * (b.val * x i) ∈ box R} = Set.univ.pi fun _ => ((a j * b).val * ·) ⁻¹' box R := by
      ext x
      simp only [Set.mem_univ_pi, Set.mem_preimage, Units.val_mul, mul_assoc]
      rfl
    have e2 : muA ℚ (((a j * b).val * ·) ⁻¹' box R) = ENNReal.ofReal (Real.exp (-ln (a j * b))) * muA ℚ (box R) :=
      (Measure.map_apply (μ := muA ℚ) (measurable_const_mul (a j * b).val) hK.isClosed.measurableSet).symm.trans
        (congrArg (fun m : Measure (Ad ℚ) => m (box R)) (adelic_analysis_aux_three ℚ (a j * b)))
    rw [e1, muP, Measure.pi_pi, e2, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      (adelic_analysis_logarithm_statement ℚ).mul, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (Real.exp_pos _).le, ← mul_pow,
      mul_assoc]
  have f : muA ℚ (box R) < ⊤ := hK.measure_lt_top
  have t : ∑' j, muP ℚ (Fin n) {x | ∀ i, (a j).val * (b.val * x i) ∈ box R} ≠ ⊤ := by
    rw [tsum_congr e, ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top h.tsum_ofReal_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.ne))
  exact (ae_finite_setOfPred_mem t).mono fun x hx => hx

theorem cantelli_pow (n : ℕ) (hn : n ≠ 0) (a : (Ad ℚ)ˣ) (h : 0 < ln a) (b : (Ad ℚ)ˣ) (R : ℝ) :
    ∀ᵐ x ∂muP ℚ (Fin n), ∃ j : ℕ, ¬ ∀ i, a.val ^ j * (b.val * x i) ∈ box R := by
  have L := adelic_analysis_logarithm_statement ℚ
  have lp : ∀ j : ℕ, ln (a ^ j) = j * ln a := fun j => by
    induction j with
    | zero => have := L.mul 1 1; simp only [mul_one] at this; simp only [pow_zero, Nat.cast_zero, zero_mul]; linarith
    | succ j ih => rw [pow_succ, L.mul, ih]; push_cast; ring
  have s : Summable fun j : ℕ => Real.exp (-ln (a ^ j)) ^ n := by
    have n0 : (0 : ℝ) < n := by positivity
    refine (Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos (mul_pos n0 h))).congr fun j => ?_
    rw [lp, ← Real.exp_nat_mul]; congr 1; ring
  filter_upwards [cantelli n (fun j : ℕ => a ^ j) s b R] with x hx
  by_contra hc
  refine Set.infinite_univ (hx.subset fun j _ => ?_)
  simpa using not_not.1 (not_exists.1 hc j)

theorem ae_row (r : ℕ) (hr : 1 ≤ r) : ∀ᵐ x ∂muP ℚ (Fin (r + 1)), ∃ g : G ℚ (r + 1), lastRow₄ g = x := by
  have B := adelic_analysis_basis_statement ℚ
  have L := adelic_analysis_logarithm_statement ℚ
  have q2 : ∀ v : Pl ℚ, (1 : ℝ) < q v := fun v => lt_of_lt_of_le one_lt_two ((numberFieldPlaces_residueCard_holds ℚ).1 v)
  obtain ⟨t, ht⟩ := ideles_with_given_orders ℚ
  obtain ⟨a, a1, a2, a3⟩ : ∃ a : Pl ℚ → (Ad ℚ)ˣ, (∀ v, pinf (a v).val = 1) ∧ (∀ v, ‖pv v (a v).val‖ = q v) ∧
      ∀ v w, w ≠ v → ‖pv w (a v).val‖ = 1 :=
    ⟨fun v => t (Finsupp.single v (-1)), fun v => (ht _).1, fun v => by simp [(ht _).2 v],
      fun v w h => by simp [(ht _).2 w, Finsupp.single_eq_of_ne h]⟩
  have la : ∀ v, ln (a v) = Real.log (q v) := fun v => by
    rw [L.fin (a v) {v} (a1 v) fun w hw => a3 v w (by simpa using hw), Finset.sum_singleton, a2]
  have s0 := number_field_places_second_quadratic_statement ℚ ((r + 1 : ℕ) : ℝ) (by exact_mod_cast Nat.lt_succ_of_le hr)
  have s : Summable fun v => Real.exp (-ln (a v)) ^ (r + 1) := s0.congr fun v => by
    rw [la, Real.exp_neg, Real.exp_log (by linarith [q2 v]), Real.rpow_neg (by linarith [q2 v]), Real.rpow_natCast, inv_pow]
  have : Countable (Pl ℚ) := by
    rw [← Set.countable_univ_iff]
    exact s.countable_support.mono fun v _ => (pow_pos (Real.exp_pos _) _).ne'
  let b : ℕ → (Ad ℚ)ˣ := fun N => Units.map (algebraMap ℚ (Ad ℚ)).toMonoidHom (Units.mk0 ((N + 1 : ℕ) : ℚ) (by positivity))
  have hb : ∀ N, (b N).val = ((N + 1 : ℕ) : Ad ℚ) := fun N => map_natCast (algebraMap ℚ (Ad ℚ)) _
  filter_upwards [ae_all_iff.2 fun N : ℕ => ae_all_iff.2 fun R : ℕ => cantelli (r + 1) a s (b N) R,
    ae_all_iff.2 fun N : ℕ => ae_all_iff.2 fun R : ℕ => ae_all_iff.2 fun v =>
      cantelli_pow (r + 1) r.succ_ne_zero (a v) (by rw [la]; exact Real.log_pos (q2 v)) (b N) R,
    ae_all_iff.2 fun N : ℕ => ae_all_iff.2 fun R : ℕ =>
      cantelli_pow (r + 1) r.succ_ne_zero (zr ℚ 1) (by rw [(L.zr 1).1]; exact one_pos) (b N) R] with x h1 h2 h3
  choose M M0 hM using fun i => B.den (x i)
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => M0 i)
  have nat : ∀ (m : ℕ) (v : Pl ℚ), ‖pv v (m : Ad ℚ)‖ ≤ 1 := fun m v => by
    rw [map_natCast]; exact (B.nrm v _).1.2 (natCast_mem _ m)
  have hi : ∀ i, IsIntegralAdele₂ ((b N).val * x i) := fun i v => by
    rw [hb, ← Nat.succ_eq_add_one, ← hN, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Nat.cast_mul, mul_assoc, map_mul, norm_mul]
    exact mul_le_one₀ (nat _ v) (norm_nonneg _) (hM i v)
  obtain ⟨R, hR⟩ := exists_nat_ge (∑ i, ‖pinf ((b N).val * x i)‖)
  have hR' : ∀ i, ‖pinf ((b N).val * x i)‖ ≤ R := fun i =>
    (Finset.single_le_sum (f := fun i => ‖pinf ((b N).val * x i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans hR
  obtain ⟨g, hg⟩ := row_of_prim (fun i => (b N).val * x i) hi ((h1 N R).subset fun v hv i => ⟨by
      rw [map_mul, a1, one_mul]; exact hR' i, fun w => by
      rw [map_mul, norm_mul]
      by_cases e : w = v
      · subst e; rw [a2]; exact norm_step w _ (hv i)
      · rw [a3 v w e, one_mul]; exact hi i w⟩)
    (fun v => by
      by_contra hc
      obtain ⟨j, hj⟩ := h2 N R v
      refine hj fun i => ⟨by rw [map_mul, map_pow, a1, one_pow, one_mul]; exact hR' i, fun w => ?_⟩
      rw [map_mul, map_pow, norm_mul, norm_pow]
      by_cases e : w = v
      · subst e; rw [not_not.1 (not_exists.1 hc i)]; simp
      · rw [a3 v w e, one_pow, one_mul]; exact hi i w)
    (by
      by_contra hc
      obtain ⟨j, hj⟩ := h3 N R
      refine hj fun i => ⟨by rw [map_mul, not_not.1 (not_exists.1 hc i)]; simp, fun w => ?_⟩
      rw [map_mul, map_pow, (L.zr 1).2.2 w, one_pow, one_mul]; exact hi i w)
  refine ⟨Units.map (Matrix.scalar (Fin (r + 1))).toMonoidHom (b N)⁻¹ * g, ?_⟩
  rw [lastRow_eq_last₃]
  funext i
  show (Matrix.scalar (Fin (r + 1)) ((b N)⁻¹).val * g.val) (Fin.last r) i = x i
  rw [Matrix.scalar_apply, diagonal_mul, hg]
  simp only [← mul_assoc, Units.inv_mul, one_mul]

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.MirabolicUnfolding
