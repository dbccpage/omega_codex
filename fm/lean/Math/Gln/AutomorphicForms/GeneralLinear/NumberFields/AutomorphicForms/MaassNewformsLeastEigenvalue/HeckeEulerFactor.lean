import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.CharacterParity

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Least.SphericalCharacterParity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalHecke GeneralLinearForms.Main.Top GeneralLinearForms.Newforms
open GeneralLinearForms.MainTheorems₃.MaassForms₂ (int_le)
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction (restrictToDetValuation eulerPolynomial₃ qe)
open GeneralLinearForms.LocalLevelBound (Row IR)
open GeneralLinearForms.SpinorDefinitions (kv od)
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral (norm_matrix_le_iff_entries)
open GeneralLinearForms.Proofs₂.HermiteNormalFormExistence (HasIntegralEntries₆)
variable {n m N k p : ℕ} {v : Pl ℚ}

section
variable {A : Type} [CommRing A] {C : Fin n → Fin n → ℕ}
variable (A C) in
def AntiTransposeUnit : GL (Fin n) A := wl n * transposeInverse₃ (natMatrixToGL A C)⁻¹ * wl n
theorem antiTransposeUnit_val (h : C ∈ HermiteNormalForms n k) (u : IsUnit (k : A)) (a b) : (AntiTransposeUnit A C).val a b = C b.rev a.rev := by
  rw [AntiTransposeUnit, Units.val_mul, Units.val_mul, show (transposeInverse₃ (natMatrixToGL A C)⁻¹).val = _ from congrArg transpose ((s_ClassicalHecke_hermiteFormMatrixEntries n k C h).2 A u)]
  simp [wl, cst, mul_apply, one_apply, Fin.rev_eq_iff (j := b)]
theorem det_antiTransposeUnit (h : C ∈ HermiteNormalForms n k) (u : IsUnit (k : A)) : (AntiTransposeUnit A C).val.det = k := by
  rw [show (AntiTransposeUnit A C).val = (cst A C)ᵀ.submatrix Fin.revPerm Fin.revPerm from Matrix.ext (antiTransposeUnit_val h u), det_submatrix_equiv_self, det_transpose, ((s_ClassicalHecke_hermiteFormTriangularDet n k C h).1 A).2]
theorem map_antiTransposeUnit (f : ℚ →+* A) (h : C ∈ HermiteNormalForms n k) (hk : k ≠ 0) : GeneralLinearGroup.map f (AntiTransposeUnit ℚ C) = AntiTransposeUnit A C :=
  have u : IsUnit (k : ℚ) := (Nat.cast_ne_zero.2 hk).isUnit
  Units.ext (Matrix.ext fun a b => by rw [antiTransposeUnit_val h (by simpa using u.map f)]; exact (congrArg f (antiTransposeUnit_val h u a b)).trans (map_natCast ..))
theorem antiTransposeUnit_mul_last_row {C : Fin (m + 1) → Fin (m + 1) → ℕ} (h : C ∈ HermiteNormalForms (m + 1) k) (u : IsUnit (k : A)) (κ : GL (Fin (m + 1)) A) (b) :
    (AntiTransposeUnit A C * κ).val (Fin.last m) b = C 0 0 * κ.val (Fin.last m) b := by
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single (Fin.last m) (fun c _ e => ?_) (by simp), antiTransposeUnit_val h u, Fin.rev_last]
  rw [antiTransposeUnit_val h u, ((Finset.mem_filter.1 h).2.2 _ _).1 (Fin.rev_lt_rev.2 (Fin.lt_last_iff_ne_last.2 e)), Nat.cast_zero, zero_mul]
end

theorem unit_nat (hk : k ≠ 0) : IsUnit (k : kv v) := by simpa using (Nat.cast_ne_zero.2 hk).isUnit.map (algebraMap ℚ (kv v))
theorem antiTransposeUnit_integral {C : Fin n → Fin n → ℕ} (h : C ∈ HermiteNormalForms n k) (hk : k ≠ 0) : HasIntegralEntries₆ (AntiTransposeUnit (kv v) C).val := fun a b => by
  simpa [antiTransposeUnit_val h (unit_nat hk)] using int_le v (C b.rev a.rev)
theorem integral_of_mem_KO₂ {x} (h : x ∈ KO v n) : HasIntegralEntries₆ x.val := fun a b => (((adelicAnalysis_aux_three_holds ℚ n).ko v x).1 h a b).1
theorem integralMatrix_mul₈ {x y : GL (Fin n) (kv v)} (h : HasIntegralEntries₆ x.val) (h' : HasIntegralEntries₆ y.val) : MatrixZetaIntegrals.Inv (x * y) := h.mul h'
theorem mem_maximalCompact_of_integral_of_norm_det {x : GL (Fin n) (kv v)} (h : HasIntegralEntries₆ x.val) (d : ‖x.val.det‖ = 1) : x ∈ KO v n := Ops.mem_integralGL_of_norm_le_one₂ ((norm_matrix_le_iff_entries _ _ zero_le_one).2 h) d
theorem longWeyl_mem_maximalCompact : wl n ∈ KO v n := ⟨wl n, ((converseParameterLists_wl_holds _ n).2.2.2.2.2 _ _).1⟩
theorem nrm_p (hq : q v = p) : ‖(p : kv v)‖ = (p : ℝ)⁻¹ := by
  obtain ⟨π, e, k⟩ := (s_ClassicalHecke_St_q3 v p (q_prime hq) hq).1
  rw [← e, (((adelic_analysis_basis_statement ℚ).nrm v _).2.1 1).1 k, hq, _root_.zpow_neg_one]
theorem order_det_eq_iff (hq : q v = p) (y : GL (Fin n) (kv v)) (i : ℕ) : od y.val.det = i ↔ ‖y.val.det‖ = ‖((p ^ i : ℕ) : kv v)‖ := by
  rw [Ops.norm_eq_zpow_neg_order₂ (Ops.det_val_ne_zero y), Nat.cast_pow, norm_pow, nrm_p hq, ← hq, ← zpow_natCast, _root_.inv_zpow', zpow_right_inj₀ (one_pos.trans (Ops.q1 v)) (Ops.q1 v).ne', neg_inj]

theorem one_of (hp : p.Prime) {c i : ℕ} (h : c ∣ p ^ i) (d : ¬ p ∣ c) : c = 1 := (((hp.coprime_iff_not_dvd.2 d).pow_left i).symm.eq_one_of_dvd h)

theorem cut (hq : q v = p) (i : ℕ) (y : GL (Fin (m + 1)) (kv v)) (hy : od y.val.det = i) :
    IR v N y.val = ∑ C ∈ HermiteNormalForms (m + 1) (p ^ i) with (C 0 0).Coprime N, IR v N ((AntiTransposeUnit _ C)⁻¹ * y).val := by
  have hp := q_prime hq
  have p0 := pow_ne_zero i hp.ne_zero
  have u := unit_nat (v := v) p0
  have w := (converseParameterLists_wl_holds (kv v) (m + 1)).2.2.1
  have I : ∀ x : GL (Fin (m + 1)) (kv v), IR v N x.val = if HasIntegralEntries₆ x.val ∧ Row v N x.val then 1 else 0 := fun x => if_congr (and_congr_left' (norm_matrix_le_iff_entries _ _ zero_le_one)) rfl rfl
  simp only [I, Finset.sum_filter]
  by_cases h : HasIntegralEntries₆ y.val
  · obtain ⟨C, hC, κ, hκ, e⟩ := s_ClassicalHecke_St_bijS _ p i v (wl _ * y) hp hq (integralMatrix_mul₈ (integral_of_mem_KO₂ longWeyl_mem_maximalCompact) h)
      ((order_det_eq_iff hq _ i).2 (by rw [Units.val_mul, det_mul, norm_mul, (Ops.order_det_and_norm_det_of_mem_integralGL longWeyl_mem_maximalCompact).2, one_mul, (order_det_eq_iff hq y i).1 hy]))
    obtain ⟨κ, hκ, rfl⟩ : ∃ κ ∈ KO v (m + 1), y = AntiTransposeUnit _ C * κ := ⟨_, mul_mem longWeyl_mem_maximalCompact hκ, by rw [AntiTransposeUnit, mul_assoc, ← mul_assoc (wl _) (wl _), w, one_mul, mul_assoc, ← e, ← mul_assoc, w, one_mul]⟩
    rw [Finset.sum_eq_single_of_mem C hC fun D hD n => ?_, inv_mul_cancel_left, ← ite_and]
    · refine if_congr ?_ rfl rfl
      have d := (((s_ClassicalHecke_hermiteFormTriangularDet _ _ C hC).2 p0).2 0).2
      simp only [h, integral_of_mem_KO₂ hκ, true_and]
      by_cases hN : p ∣ N
      · have N1 : ‖(N : kv v)‖ < 1 := lt_of_le_of_ne (by simpa using int_le v N) fun x => (nrm_nat hq).1 x hN
        simp only [Row, antiTransposeUnit_mul_last_row hC u]
        refine ⟨fun r => ?_, fun r => by simpa [one_of hp d (hp.coprime_iff_not_dvd.1 (r.1.symm.coprime_dvd_left hN))] using r.2⟩
        have : C 0 0 = 1 := one_of hp d ((nrm_nat hq).1 (le_antisymm (by simpa using int_le v (C 0 0)) (not_lt.1 fun l => ?_)))
        · simpa [this] using r
        have := Rows.ultrametric_norm_sub_le_max₁₄ (C 0 0 * κ.val (Fin.last m) (Fin.last m)) (C 0 0 * κ.val (Fin.last m) (Fin.last m) - 1)
        rw [sub_sub_cancel, norm_one, norm_mul] at this
        exact this.not_gt (max_lt ((mul_le_of_le_one_right (norm_nonneg _) (integral_of_mem_KO₂ hκ _ _)).trans_lt l) (lt_of_le_of_lt (by simpa using r (Fin.last m)) N1))
      · have r : ∀ x : GL (Fin (m + 1)) (kv v), HasIntegralEntries₆ x.val → Row v N x.val := fun x hx b =>
          (Rows.ultrametric_norm_sub_le_max₁₄ _ _).trans (by rw [(nrm_nat hq).2 hN]; exact max_le (hx _ _) (by split_ifs <;> simp))
        exact iff_of_true (r _ h) ⟨((hp.coprime_iff_not_dvd.2 hN).pow_left i).coprime_dvd_left d, r _ (integral_of_mem_KO₂ hκ)⟩
    · refine ite_eq_right_iff.2 fun _ => ite_eq_right fun x => n (s_ClassicalHecke_St_bijI _ p i v D C hp hq hD hC _
        (mul_mem (mul_mem (mul_mem longWeyl_mem_maximalCompact (mem_maximalCompact_of_integral_of_norm_det (x := (AntiTransposeUnit _ D)⁻¹ * (AntiTransposeUnit _ C * κ)) x.1 ?_)) (inv_mem hκ)) (inv_mem longWeyl_mem_maximalCompact)) (by simp [AntiTransposeUnit, mul_assoc]))
      rw [Units.val_mul, det_mul, norm_mul, (order_det_eq_iff hq _ i).1 hy, ← det_antiTransposeUnit hD u, ← norm_mul, ← det_mul, Units.inv_mul, det_one, norm_one]
  · rw [ite_eq_right fun x => h x.1, Finset.sum_eq_zero fun D hD => ite_eq_right_iff.2 fun _ => ite_eq_right fun x => h ?_]
    rw [← mul_inv_cancel_left (AntiTransposeUnit _ D) y]
    exact integralMatrix_mul₈ (antiTransposeUnit_integral hD p0) x.1

variable [AdeleTopologyProperties ℚ] {F : CuspEigenformOfRank ℚ m} {Φ : G ℚ (m + 1) → ℂ}
theorem T_sum {L : Loc F v} (O : L.Ops) (hΦ : F.V Φ) (r) {ι : Type} (s : Finset ι) {Ψ : ι → Mx (m + 1) (kv v) → ℂ} (h : ∀ i, Ψ i ∈ TsF (kv v) (m + 1)) :
    ∑ i ∈ s, Ψ i ∈ TsF (kv v) (m + 1) ∧ L.T (∑ i ∈ s, Ψ i) r Φ = ∑ i ∈ s, L.T (Ψ i) r Φ := by
  induction s using Finset.induction with
  | empty => exact ⟨⟨.const 0, .zero⟩, funext fun g => by simp [Loc.T, LocalZetaFunction.LocalMatrixIntegral, restrictToDetValuation]⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih.2]
    exact ⟨⟨(h i).1.add ih.1.1, (h i).2.add ih.1.2⟩, by simpa using (O.lin _ (h i) _ ih.1 Φ Φ r 1 hΦ hΦ).2.1⟩

variable (N p v) in
def AdelicHeckeOperator (i : ℕ) (Φ : G ℚ (m + 1) → ℂ) : G ℚ (m + 1) → ℂ := ((√p : ℝ) : ℂ)⁻¹ ^ (i * m) • ∑ C ∈ HermiteNormalForms (m + 1) (p ^ i) with (C 0 0).Coprime N, R v (AntiTransposeUnit _ C) Φ

theorem T_eq (hN : N ≠ 0) (hq : q v = p) (L : Loc F v) (hΦ : F.V Φ) (f : Fix v (N.factorization p) Φ) (i : ℕ) :
    L.T (L.LevelIndicator₂ (N.factorization p)) i Φ = (L.vol (N.factorization p) * ((√p : ℝ) : ℂ)⁻¹ ^ ((m + 2) * i)) • AdelicHeckeOperator N p v i Φ := by
  have O := s_ops s_base _ _ F v L
  have u := unit_nat (v := v) (pow_ne_zero i (q_prime hq).ne_zero)
  have e : L.LevelIndicator₂ (N.factorization p) = IR v N := funext fun x => if_congr (by simp only [Row, nrm_level hN hq L.unif]) rfl rfl
  have := (T_sum O hΦ i {C ∈ HermiteNormalForms (m + 1) (p ^ i) | (C 0 0).Coprime N} fun C => (O.moveY _ (O.ft (N.factorization p)).1 Φ hΦ 1 one_ne_zero (AntiTransposeUnit _ C)).1.1).2
  rw [AdelicHeckeOperator, smul_smul, Finset.smul_sum]
  refine (Eq.trans (congrArg (LocalZetaFunction.LocalMatrixIntegral _ _ · _) (funext fun x => if_ctx_congr .rfl (fun h => ?_) fun _ => rfl)) this).trans (Finset.sum_congr rfl fun C hC => ?_)
  · rw [Finset.sum_apply, e]
    exact cut hq i (.mkOfDetNeZero (of x) fun z => by simpa [z] using h.symm) (by simp [od, h])
  · have d := det_antiTransposeUnit (Finset.mem_filter.1 hC).1 u
    rw [(O.move _ Φ _ _).1, (order_det_eq_iff hq _ i).2 (congrArg _ d), sub_self, (inv_smul_eq_iff₀ (Ops.vol_ne_zero₂ _)).1 ((O.proj _ Φ).2 f), d, Nat.cast_pow, norm_pow, nrm_p hq]
    nth_rw 1 [← Real.mul_self_sqrt p.cast_nonneg]
    funext g
    simp only [R, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring

theorem adelicHeckeOperator_eq_smul (hN : N ≠ 0) (hq : q v = p) {β w} (P : AtPlace F v (N.factorization p) β w) (hΦ : F.V Φ) (f : Fix v (N.factorization p) Φ) {c} (s : IsInverseEulerSeries c β) (i : ℕ) :
    AdelicHeckeOperator N p v i Φ = c i • Φ := by
  obtain ⟨L⟩ := (s_space ℚ m F).1 v
  have o := s_ops s_base
  have O := o _ _ F v L
  obtain ⟨e, e2, he⟩ := NewformLocalEquation.sgn v F.eigen
  obtain ⟨rfl, a, -⟩ := (Glue.equation L e2 he _ _ _).1 ((P.equation _ _ _).2 ⟨rfl, rfl, rfl⟩)
  have D := (s_deg s_base o (s_simple s_base o) (newformFunctionalEquationForAll s_base o) _ _ F v L _).1 Φ hΦ f
  have p0 : (0 : ℝ) < p := hq ▸ one_pos.trans (Ops.q1 v)
  have Q : ∀ j : ℕ, qe v (m + 1) 0 (-j) = ((√p : ℝ) : ℂ)⁻¹ ^ ((m + 2) * j) := fun j => by
    rw [← Real.exp_log (Real.sqrt_pos.2 p0), Real.log_sqrt p0.le, Complex.ofReal_exp, ← Complex.exp_neg, ← Complex.exp_nat_mul, qe, hq]
    exact congrArg _ (by push_cast; ring)
  funext g
  have E : ((eulerPolynomial₃ L.β : Polynomial ℂ) : PowerSeries ℂ) * PowerSeries.mk (AdelicHeckeOperator N p v · Φ g) = PowerSeries.C (Φ g) := PowerSeries.ext fun r => by
    have : LocalZetaFunction.TA v L.μ L.β (L.LevelIndicator₂ (N.factorization p)) r Φ g = L.vol (N.factorization p) * ((√p : ℝ) : ℂ)⁻¹ ^ ((m + 2) * r) *
        ∑ j ∈ Finset.range (r + 1), (eulerPolynomial₃ L.β).coeff j * AdelicHeckeOperator N p v (r - j) Φ g := by
      rw [Ops.TA_eq_sum_eulP_coeff, Finset.sum_apply, Finset.mul_sum, Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_add_right _ r)) fun j _ h => by
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt ((Proofs₂.PoleOrderIdentity.natDegree_eulerPolynomial_le L.β).trans_lt (by simpa using h))],
        ← Finset.sum_subset (Finset.range_subset_range.2 (show r + 1 ≤ _ by omega)) fun j _ h => by simp [Ops.operator_eq_zero_of_neg _ (r - j) Φ (by simp at h; omega)]]
      refine Finset.sum_congr rfl fun j h => ?_
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 h)
      rw [Nat.add_sub_cancel_left, Nat.cast_add, add_sub_cancel_left, T_eq hN hq L hΦ f, Q]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Polynomial.coeff_coe, PowerSeries.coeff_mk, PowerSeries.coeff_C]
    refine mul_left_cancel₀ (mul_ne_zero (Ops.vol_ne_zero₂ _) (pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 p0).ne')))) (this.symm.trans ?_)
    split_ifs with z
    · simp [z, (O.poly _ Φ hΦ).2.1, (O.proj _ Φ).2 f]
    · simp [D r (by omega)]
  have S : PowerSeries.mk c * ((eulerPolynomial₃ L.β : Polynomial ℂ) : PowerSeries ℂ) = 1 := by
    rw [← s, eulerPolynomial₃, ← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    simp [Function.comp_def]
  have := congrArg (PowerSeries.coeff i <| PowerSeries.mk c * ·) E
  simpa [← mul_assoc, S] using this

end GeneralLinearForms.Least.SphericalCharacterParity
