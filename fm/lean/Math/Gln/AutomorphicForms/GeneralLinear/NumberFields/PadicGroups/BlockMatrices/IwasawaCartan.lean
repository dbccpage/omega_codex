import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.ParabolicSubgroups

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties transposeInverse₃ up)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n k : ℕ} {g u y : GLv v n} {ϖ : (kv v)ˣ} {e : Level v} {l : Fin n → ℤ}

theorem q_pos : 0 < q v := zero_lt_one.trans one_lt_q
theorem norm_unif_lt (h : Unif v ϖ) : ‖ϖ.val‖ < 1 := norm_unif h ▸ inv_lt_one_of_one_lt₀ one_lt_q
theorem norm_unif_zpow (h : Unif v ϖ) (j : ℤ) : ‖(ϖ ^ j).val‖ = q v ^ (-j) := by rw [Units.val_zpow_eq_zpow_val, _root_.norm_zpow, norm_unif h, _root_.inv_zpow']
theorem norm_le_unif (h : Unif v ϖ) {x x' : kv v} (hx : ‖x‖ < ‖x'‖) : ‖x‖ ≤ ‖ϖ.val‖ * ‖x'‖ := by
  by_cases x0 : x = 0
  · rw [x0, norm_zero]; positivity
  obtain ⟨i, hi⟩ := Pairs.norm_zpow (Units.mk0 x x0)
  obtain ⟨j, hj⟩ := Pairs.norm_zpow (Units.mk0 x' (norm_pos_iff.1 ((norm_nonneg _).trans_lt hx)))
  rw [Units.val_mk0] at hi hj
  rw [hi, hj, zpow_lt_zpow_iff_right₀ one_lt_q] at hx
  rw [hi, hj, norm_unif h, mul_comm, ← zpow_sub_one₀ q_pos.ne']
  exact zpow_le_zpow_right₀ one_lt_q.le (by omega)
theorem exists_unif (v : Pl K) : ∃ ϖ, Unif v ϖ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v
open GeneralLinearForms.Proofs₂.CompletedIntegersResidueField in
theorem exists_residues (v : Pl K) : ∃ S : Finset (kv v), (S.card : ℝ) = q v ∧ (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ x, ‖x‖ ≤ 1 → ∃! s, s ∈ S ∧ ‖x - s‖ < 1 := by
  have := Fintype.ofFinite (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
  have N (x : kv v) := ((Main.Top.adelic_analysis_basis_statement K).nrm v x).1
  refine ⟨Finset.univ.image (Subtype.val ∘ rep v), ?_, ?_, fun x hx => ?_⟩
  · rw [Finset.card_image_of_injective _ (Subtype.val_injective.comp (rep_inj v)), ← card_res, Nat.card_eq_fintype_card, Finset.card_univ]
  · simpa using fun ξ => (N _).2 (rep v ξ).2
  · have key (ξ) : ‖x - (rep v ξ).1‖ < 1 ↔ IsLocalRing.residue _ ⟨x, (N x).1 hx⟩ = ξ := by
      rw [← sub_eq_zero, ← res_rep v ξ, ← map_sub, res_zero, res_rep, Valued.toNormedField.norm_lt_one_iff]; rfl
    refine ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (key _).2 rfl⟩, fun s hs => ?_⟩
    obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 hs.1
    rw [(key ξ).1 hs.2]
theorem exists_ball_reps (h : Unif v ϖ) (ι : Type) [Fintype ι] {t : kv v} (ht : t ≠ 0) : ∃ S : Finset (ι → kv v), (S.card : ℝ) = q v ^ Fintype.card ι ∧ (∀ s ∈ S, ‖s‖ ≤ ‖t‖) ∧
    ∀ x, ‖x‖ ≤ ‖t‖ → ∃! s, s ∈ S ∧ ‖x - s‖ ≤ ‖ϖ.val‖ * ‖t‖ := by
  obtain ⟨S, c, b, u⟩ := exists_residues v
  have t0 := norm_pos_iff.2 ht
  have key (x s : kv v) : ‖x - t * s‖ ≤ ‖ϖ.val‖ * ‖t‖ ↔ ‖x / t - s‖ < 1 := by
    rw [show x - t * s = (x / t - s) * t by field_simp, norm_mul, mul_le_mul_iff_left₀ t0]
    exact ⟨fun a => a.trans_lt (norm_unif_lt h), fun a => by simpa using norm_le_unif h (x' := 1) (by simpa using a)⟩
  refine ⟨Fintype.piFinset fun _ => S.image (t * ·), ?_, fun s hs => (pi_norm_le_iff_of_nonneg t0.le).2 fun i => ?_, fun x hx => ?_⟩
  · simp [Finset.card_image_of_injective _ (mul_right_injective₀ ht), c]
  · obtain ⟨r, hr, e⟩ := Finset.mem_image.1 (Fintype.mem_piFinset.1 hs i)
    rw [← e, norm_mul]; exact mul_le_of_le_one_right t0.le (b r hr)
  · choose r hr hr' using fun i => u (x i / t) (by rw [norm_div, div_le_one t0]; exact (norm_le_pi_norm x i).trans hx)
    refine ⟨fun i => t * r i, ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ (hr i).1, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (key _ _).2 (hr i).2⟩,
      fun s hs => funext fun i => ?_⟩
    obtain ⟨r', a, e⟩ := Finset.mem_image.1 (Fintype.mem_piFinset.1 hs.1 i)
    rw [← e, hr' i r' ⟨a, (key _ _).1 (e ▸ (norm_le_pi_norm (x - s) i).trans hs.2)⟩]
theorem absPow_ne_zero (s : ℂ) (z : (kv v)ˣ) : absPow s z ≠ 0 := exp_ne_zero _
theorem absPow_one (s : ℂ) : absPow s (1 : (kv v)ˣ) = 1 := by simp [absPow]
theorem absPow_mul (s : ℂ) (z z' : (kv v)ˣ) : absPow s (z * z') = absPow s z * absPow s z' := by simp [absPow, Real.log_mul, mul_add, Complex.exp_add]
def absHom (s : ℂ) : (kv v)ˣ →* ℂ := ⟨⟨absPow s, absPow_one s⟩, absPow_mul s⟩
theorem absPow_inv (s : ℂ) (z : (kv v)ˣ) : absPow s z⁻¹ = (absPow s z)⁻¹ := map_inv (absHom s) z
theorem absPow_pow (s : ℂ) (z : (kv v)ˣ) (j : ℕ) : absPow s (z ^ j) = absPow s z ^ j := map_pow (absHom s) z j
theorem absPow_zero (z : (kv v)ˣ) : absPow 0 z = 1 := by simp [absPow]
theorem absPow_add (s s' : ℂ) (z : (kv v)ˣ) : absPow (s + s') z = absPow s z * absPow s' z := by simp [absPow, add_mul, Complex.exp_add]
theorem absPow_neg (s : ℂ) (z : (kv v)ˣ) : absPow (-s) z = (absPow s z)⁻¹ := by simp [absPow, Complex.exp_neg]
theorem absPow_eq_cpow (s : ℂ) (z : (kv v)ˣ) : absPow s z = (‖z.val‖ : ℂ) ^ s := by rw [cpow_def_of_ne_zero (by simp), absPow, ofReal_log (norm_nonneg _), mul_comm]
theorem absPow_ofReal (x : ℝ) (z : (kv v)ˣ) : absPow x z = ((‖z.val‖ ^ x : ℝ) : ℂ) := by rw [absPow_eq_cpow, ofReal_cpow (norm_nonneg _)]
theorem norm_absPow (s : ℂ) (z : (kv v)ˣ) : ‖absPow s z‖ = ‖z.val‖ ^ s.re := by rw [absPow_eq_cpow, norm_cpow_eq_rpow_re_of_pos (by simp)]
theorem absPow_unit (s : ℂ) {z : (kv v)ˣ} (h : ‖z.val‖ = 1) : absPow s z = 1 := by simp [absPow, h]
theorem absPow_det_of_mem_maximalCompact (s : ℂ) (h : g ∈ KO v n) : absPow s (GeneralLinearGroup.det g) = 1 := absPow_unit s (mem_integralGL_iff_norm_det_eq_one.1 h).2
theorem absPow_unif (h : Unif v ϖ) (s : ℂ) : absPow s ϖ = (q v : ℂ) ^ (-s) := by rw [cpow_def_of_ne_zero Cell.q0, absPow, norm_unif h, Real.log_inv, ← ofReal_log q_pos.le]; congr 1; push_cast; ring
theorem continuous_absPow (z : (kv v)ˣ) : Continuous fun s => absPow s z := by unfold absPow; fun_prop
theorem order_one : order v 1 = 0 := by simp [order]
theorem order_mul {c c' : ℂ} (h : c ≠ 0) (h' : c' ≠ 0) : order v (c * c') = order v c + order v c' := by rw [order, norm_mul, Real.logb_mul (by simpa) (by simpa), neg_add]; rfl
theorem order_pow (c : ℂ) (j : ℕ) : order v (c ^ j) = j * order v c := by simp [order, Real.logb_pow]
theorem order_inv (c : ℂ) : order v c⁻¹ = -order v c := by simp [order]
theorem order_absPow (h : Unif v ϖ) (s : ℂ) : order v (absPow s ϖ) = s.re := by
  rw [order, norm_absPow, norm_unif h, Real.inv_rpow q_pos.le, Real.logb_inv, neg_neg, Real.logb_rpow q_pos one_lt_q.ne']
theorem norm_eq_order {c : ℂ} (h : c ≠ 0) : ‖c‖ = q v ^ (-order v c) := by rw [order, neg_neg, Real.rpow_logb q_pos one_lt_q.ne' (by simpa)]
theorem le_order {c : ℂ} (h : c ≠ 0) {x : ℝ} : x ≤ order v c ↔ ‖c‖ ≤ q v ^ (-x) := by rw [norm_eq_order (v := v) h, Real.rpow_le_rpow_left_iff one_lt_q, neg_le_neg_iff]
theorem lt_order {c : ℂ} (h : c ≠ 0) {x : ℝ} : x < order v c ↔ ‖c‖ < q v ^ (-x) := by rw [norm_eq_order (v := v) h, Real.rpow_lt_rpow_left_iff one_lt_q, neg_lt_neg_iff]
theorem half_ne_zero : half v n k ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 q_pos))
theorem half_zero : half v n 0 = 1 := by simp [half]
theorem half_of_le (h : n ≤ k) : half v n k = 1 := by simp [half, h]
theorem half_sq : half v n k ^ 2 = (q v : ℂ) ^ (k * (n - k)) := by rw [half, ← pow_mul, mul_comm, pow_mul, ← ofReal_pow, Real.sq_sqrt q_pos.le]
theorem norm_half (h : k ≤ n) : ‖half v n k‖ = q v ^ ((k : ℝ) * (n - k) / 2) := by
  rw [half, norm_pow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul q_pos.le]
  congr 1; push_cast [h]; ring

theorem diagonalUnit_conj_apply (t : Fin n → (kv v)ˣ) (g : GLv v n) (a b : Fin n) : (dg t * g * (dg t)⁻¹).val a b = (t a / t b).val * g.val a b := by
  simp only [diagonal_units_inv₂, Units.val_mul, div_eq_mul_inv]; simp only [dg, mul_diagonal, diagonal_mul, Pi.inv_apply]; ring
theorem diagonal_mem_triangular (t : Fin n → (kv v)ˣ) (f : Fin n → ℤ) : dg t ∈ triangular f := blockTriangular_diagonal _
theorem diagonal_mem_diagBlocks (t : Fin n → (kv v)ˣ) (k : ℕ) : dg t ∈ diagBlocks k := mem_diagBlocks.2 ⟨diagonal_mem_triangular t _, diagonal_mem_triangular t _⟩
theorem dia_eq_diagonal_ite₂ (k : ℕ) (z : (kv v)ˣ) : (blockScalarDiagonal k z : GLv v n) = dg fun a => if a.val < k then z else 1 := Units.ext (congrArg diagonal (funext fun a => by beta_reduce; split_ifs <;> rfl))
theorem partialScalar_mul (k : ℕ) (z z' : (kv v)ˣ) : (blockScalarDiagonal k (z * z') : GLv v n) = blockScalarDiagonal k z * blockScalarDiagonal k z' := by simp only [dia_eq_diagonal_ite₂, diag_mul_diag₂]; congr 1; ext a; simp only [Pi.mul_apply]; split_ifs <;> simp
theorem partialScalar_one (k : ℕ) : (blockScalarDiagonal k 1 : GLv v n) = 1 := by simpa using partialScalar_mul (n := n) k (1 : (kv v)ˣ) 1
theorem partialScalar_inv (k : ℕ) (z : (kv v)ˣ) : (blockScalarDiagonal k z⁻¹ : GLv v n) = (blockScalarDiagonal k z)⁻¹ := map_inv (MonoidHom.mk' _ (partialScalar_mul k)) z
theorem partialScalar_pow (k : ℕ) (z : (kv v)ˣ) (j : ℕ) : (blockScalarDiagonal k (z ^ j) : GLv v n) = blockScalarDiagonal k z ^ j := map_pow (MonoidHom.mk' _ (partialScalar_mul k)) z j
theorem partialScalar_zpow (k : ℕ) (z : (kv v)ˣ) (j : ℤ) : (blockScalarDiagonal k (z ^ j) : GLv v n) = blockScalarDiagonal k z ^ j := map_zpow (MonoidHom.mk' _ (partialScalar_mul k)) z j
theorem partialScalar_zero (z : (kv v)ˣ) : (blockScalarDiagonal 0 z : GLv v n) = 1 := Units.ext (by simp [blockScalarDiagonal])
theorem dia_eq_dia_of_le (h : n ≤ k) (z : (kv v)ˣ) : (blockScalarDiagonal k z : GLv v n) = blockScalarDiagonal n z := by simp [dia_eq_diagonal_ite₂, fun a : Fin n => a.2.trans_le h]
theorem det_partialScalar (h : k ≤ n) (z : (kv v)ˣ) : GeneralLinearGroup.det (blockScalarDiagonal k z : GLv v n) = z ^ k := Units.ext (by simp [blockScalarDiagonal, Finset.prod_ite, Fin.card_filter_val_lt, h])
theorem dia_mem_diagBlocks_all (k k' : ℕ) (z : (kv v)ˣ) : (blockScalarDiagonal k z : GLv v n) ∈ diagBlocks k' := dia_eq_diagonal_ite₂ (n := n) k z ▸ diagonal_mem_diagBlocks _ k'
theorem partialScalar_mem_maximalCompact (k : ℕ) {z : (kv v)ˣ} (h : ‖z.val‖ = 1) : (blockScalarDiagonal k z : GLv v n) ∈ KO v n := dia_eq_diagonal_ite₂ (n := n) k z ▸ Cell.diagonal_mem_KO fun a => by split_ifs <;> simp [h]
theorem transposeInv_partialScalar (k : ℕ) (z : (kv v)ˣ) : transposeInverse₃ (blockScalarDiagonal k z : GLv v n) = (blockScalarDiagonal k z)⁻¹ := by rw [dia_eq_diagonal_ite₂, transposeInv_diag, diagonal_units_inv₂]
theorem dia_mul_comm_of_mem_diagBlocks (h : y ∈ diagBlocks k) (z : (kv v)ˣ) : blockScalarDiagonal k z * y = y * blockScalarDiagonal k z := mul_inv_eq_iff_eq_mul.1 (Units.ext (Matrix.ext fun a b => by
  rw [dia_eq_diagonal_ite₂, diagonalUnit_conj_apply]
  split_ifs with c d d
  · simp
  · simp [(h a b c (by omega)).1]
  · simp [(h b a d (by omega)).2]
  · simp))
theorem partialScalar_conj_unipotentBlock (z : (kv v)ˣ) (x : Blk n k → kv v) : (blockScalarDiagonal k z * uni x * (blockScalarDiagonal k z)⁻¹ : GLv v n) = uni (z.val • x) := Units.ext (Matrix.ext fun a b => by
  rw [dia_eq_diagonal_ite₂, diagonalUnit_conj_apply, uni_apply, uni_apply]
  by_cases c : a.val < k ∧ k ≤ b.val
  · simp [c, c.2.not_gt]
  · rw [dite_eq_right c, dite_eq_right c]; by_cases d : a = b <;> simp [d])
theorem diagPow_add (ϖ : (kv v)ˣ) (l l' : Fin n → ℤ) : diagPow ϖ (l + l') = diagPow ϖ l * diagPow ϖ l' := by simp only [diagPow, diag_mul_diag₂, Pi.add_apply, _root_.zpow_add]; rfl
theorem diagPow_zero (ϖ : (kv v)ˣ) : diagPow ϖ (0 : Fin n → ℤ) = 1 := by simpa using diagPow_add ϖ (0 : Fin n → ℤ) 0
theorem diagPow_neg (ϖ : (kv v)ˣ) (l : Fin n → ℤ) : diagPow ϖ (-l) = (diagPow ϖ l)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← diagPow_add, neg_add_cancel, diagPow_zero])
theorem det_diagPow (ϖ : (kv v)ˣ) (l : Fin n → ℤ) : GeneralLinearGroup.det (diagPow ϖ l) = ϖ ^ ∑ i, l i := by
  have (s : Finset (Fin n)) : ϖ ^ ∑ i ∈ s, l i = ∏ i ∈ s, ϖ ^ l i := s.induction_on (by simp) fun a s ha ih => by simp [ha, ih, _root_.zpow_add]
  rw [this]; exact Units.ext (by simp [diagPow, dg])
variable (n) in
def step (k : ℕ) (j : ℤ) : Fin n → ℤ := fun a => if a.val < k then j else 0
theorem diagPow_step (ϖ : (kv v)ˣ) (k : ℕ) (j : ℤ) : diagPow ϖ (step n k j) = blockScalarDiagonal k ϖ ^ j := by rw [← partialScalar_zpow, dia_eq_diagonal_ite₂, diagPow]; congr 1; ext a; rw [step]; split_ifs <;> simp
theorem step_self (j : ℤ) : step n n j = fun _ => j := funext fun a => ite_eq_left a.2
theorem antitone_step {j : ℤ} (h : 0 ≤ j) : Antitone (step n k j) := fun a b c => by simp only [step]; split_ifs <;> omega
theorem sum_step (h : k ≤ n) (j : ℤ) : ∑ a, step n k j a = k * j := by simp [step, Finset.sum_ite, Fin.card_filter_val_lt, h]
theorem twoRho_step (h : k ≤ n) (j : ℤ) : twoRhoPairing (step n k j) = j * (k * (n - k)) := by
  induction k with
  | zero => simp [twoRhoPairing, step]
  | succ k ih =>
    have : step n (k + 1) j = step n k j + Pi.single ⟨k, h⟩ j := by
      ext a; simp only [step, Pi.add_apply, Pi.single_apply, Fin.ext_iff]; split_ifs <;> omega
    rw [this, Cell.twoRho_add₄, ih (by omega)]
    simp [twoRhoPairing, Pi.single_apply]; ring
theorem twoRho_add₃ (l l' : Fin n → ℤ) : twoRhoPairing (l + l') = twoRhoPairing l + twoRhoPairing l' := Cell.twoRho_add₄ l l'
theorem twoRho_const (j : ℤ) : twoRhoPairing (fun _ : Fin n => j) = 0 := by simp [← step_self, twoRho_step]
theorem exists_steps {l : Fin (n + 1) → ℤ} (h : Antitone l) : ∃ d : Fin n → ℕ, (∀ i, (d i : ℤ) = l i.castSucc - l i.succ) ∧ ∑ i, (d i : ℤ) = l 0 - l (Fin.last n) ∧
    l = (fun _ => l (Fin.last n)) + ∑ i, step (n + 1) (i.val + 1) (d i) := by
  have e (i : Fin n) : ((l i.castSucc - l i.succ).toNat : ℤ) = l i.castSucc - l i.succ := Int.toNat_of_nonneg (sub_nonneg.2 (h i.castSucc_le_succ))
  have key (a : Fin (n + 1)) : l a = l (Fin.last n) + ∑ i : Fin n, step (n + 1) (i.val + 1) (l i.castSucc - l i.succ) a := by
    induction a using Fin.reverseInduction with
    | last => simp [step, fun i : Fin n => i.2.not_ge, Nat.lt_succ_iff]
    | cast a ih =>
      have (i : Fin n) (j : ℤ) : step (n + 1) (i.val + 1) j a.castSucc = step (n + 1) (i.val + 1) j a.succ + if i = a then j else 0 := by
        simp only [step, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
      simp only [this, Finset.sum_add_distrib, ← add_assoc, ← ih]; simp
  refine ⟨_, e, ?_, funext fun a => ?_⟩
  · simpa [e, step, eq_sub_iff_add_eq'] using (key 0).symm
  · simpa only [e, Pi.add_apply, Finset.sum_apply] using key a
theorem antitone_induction {P : (Fin n → ℤ) → Prop} (base : ∀ j, P fun _ => j) (succ : ∀ l k, 0 < k → k < n → Antitone l → P l → P (step n k 1 + l)) (l) (h : Antitone l) : P l := by
  rcases n with _ | n
  · exact Subsingleton.elim l (fun _ => 0) ▸ base 0
  obtain ⟨d, -, -, e⟩ := exists_steps h
  have one (k) (a : 0 < k) (b : k < n + 1) (j : ℕ) (l) (H : Antitone l ∧ P l) : Antitone (step (n + 1) k j + l) ∧ P (step (n + 1) k j + l) := by
    refine ⟨(antitone_step (by simp)).add H.1, ?_⟩
    induction j with
    | zero => convert H.2; ext; simp [step]
    | succ j ih =>
      convert succ _ k a b ((antitone_step (by simp)).add H.1) ih using 1
      ext; simp only [step, Pi.add_apply]; split_ifs <;> omega
  rw [e]
  refine (Finset.univ.induction_on (motive := fun s => Antitone ((fun _ => l (Fin.last n)) + ∑ i ∈ s, step (n + 1) (i.val + 1) (d i)) ∧ P (_ + ∑ i ∈ s, step (n + 1) (i.val + 1) (d i))) ?_ fun i s hi H => ?_).2
  · simpa using ⟨antitone_const, base _⟩
  · rw [Finset.sum_insert hi, add_left_comm]; exact one _ (by omega) (by omega) _ _ H
theorem twoRho_nonneg (h : Antitone l) : 0 ≤ twoRhoPairing l := antitone_induction (P := fun l => 0 ≤ twoRhoPairing l) (fun j => (twoRho_const j).ge) (fun l k _ b _ H => by
  rw [twoRho_add₃, twoRho_step b.le]; exact add_nonneg (mul_nonneg zero_le_one (mul_nonneg (by omega) (by omega))) H) l h

theorem grp_conj_diagPow (hϖ : ‖ϖ.val‖ ≤ 1) (h : g ∈ e.grp n) (h' : ∀ a b, l a < l b → g.val a b = 0) : diagPow ϖ l * g * (diagPow ϖ l)⁻¹ ∈ e.grp n := Level.mem_grp.2 fun a b => by
  have : ((diagPow ϖ l * g * (diagPow ϖ l)⁻¹).val - 1) a b = (ϖ ^ (l a - l b)).val * (g.val - 1) a b := by
    rw [Matrix.sub_apply, diagPow, diagonalUnit_conj_apply, _root_.zpow_sub, Matrix.sub_apply, one_apply, div_eq_mul_inv]
    split_ifs with c <;> simp [c]
  rw [this]
  rcases lt_or_ge (l a) (l b) with c | c
  · rw [Matrix.sub_apply, h' a b c, one_apply_ne fun e => c.ne (congrArg l e)]; simp
  · rw [norm_mul, Units.val_zpow_eq_zpow_val, _root_.norm_zpow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (zpow_le_one₀ (by simp) hϖ (sub_nonneg.2 c))).trans (h.2 a b)
theorem grp_upperTri_conj (hϖ : ‖ϖ.val‖ ≤ 1) (hl : Antitone l) (h : g ∈ e.grp n) (h' : g ∈ upperTri) : diagPow ϖ l * g * (diagPow ϖ l)⁻¹ ∈ e.grp n := grp_conj_diagPow hϖ h fun a b c => mem_upperTri.1 h' a b (lt_of_not_ge fun d => c.not_ge (hl d))
theorem grp_lowerTri_conj (hϖ : ‖ϖ.val‖ ≤ 1) (hl : Antitone l) (h : g ∈ e.grp n) (h' : g ∈ lowerTri) : (diagPow ϖ l)⁻¹ * g * diagPow ϖ l ∈ e.grp n := by
  simpa only [diagPow_neg, inv_inv] using grp_conj_diagPow (l := -l) hϖ h fun a b c => mem_lowerTri.1 h' a b (lt_of_not_ge fun d => (neg_lt_neg_iff.1 c).not_ge (hl d))
theorem grp_parab_conj (hϖ : ‖ϖ.val‖ ≤ 1) (j : ℕ) (h : g ∈ e.grp n) (h' : g ∈ parab k) : blockScalarDiagonal k ϖ ^ j * g * (blockScalarDiagonal k ϖ ^ j)⁻¹ ∈ e.grp n := by
  rw [← zpow_natCast, ← diagPow_step]
  refine grp_conj_diagPow hϖ h fun a b c => mem_parab.1 h' a b ?_ ?_ <;> simp only [step] at c <;> split_ifs at c <;> omega
theorem grp_parabBar_conj (hϖ : ‖ϖ.val‖ ≤ 1) (j : ℕ) (h : g ∈ e.grp n) (h' : g ∈ parabBar k) : (blockScalarDiagonal k ϖ ^ j)⁻¹ * g * blockScalarDiagonal k ϖ ^ j ∈ e.grp n := transposeInv_mem_grp_iff.1 (by
  simpa only [transposeInv_mul, ← partialScalar_pow, transposeInv_inv, transposeInv_partialScalar, inv_inv] using grp_parab_conj hϖ j (transposeInv_mem_grp_iff.2 h) (transposeInv_mem_parab_iff.2 h'))
theorem contract_upper (hϖ : ‖ϖ.val‖ < 1) (e : Level v) {Ω : Set (GLv v n)} (h : IsCompact Ω) (h' : Ω ⊆ upper k) : ∀ᶠ j : ℕ in atTop, ∀ u ∈ Ω, blockScalarDiagonal k ϖ ^ j * u * (blockScalarDiagonal k ϖ ^ j)⁻¹ ∈ e.grp n := by
  obtain ⟨C, hC⟩ := h.exists_bound_of_continuousOn (f := fun (g : GLv v n) (p : Blk n k) => g.val p.1.1 p.1.2) (continuous_pi fun p => continuous_entry _ _).continuousOn
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hϖ).mul_const C
  rw [zero_mul] at this
  filter_upwards [this.eventually_le_const (norm_pos_iff.2 e.2.1)] with j hj u hu
  obtain ⟨z, rfl⟩ := h' hu
  have hz := hC _ hu
  simp only [uni_apply, fun p : Blk n k => p.2, and_self, dite_true] at hz
  rw [← partialScalar_pow, partialScalar_conj_unipotentBlock, uni_mem_grp, norm_smul, Units.val_pow_eq_pow_val, norm_pow]
  exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans hj
theorem contract_lower (hϖ : ‖ϖ.val‖ < 1) (e : Level v) {Ω : Set (GLv v n)} (h : IsCompact Ω) (h' : Ω ⊆ lower k) : ∀ᶠ j : ℕ in atTop, ∀ u ∈ Ω, (blockScalarDiagonal k ϖ ^ j)⁻¹ * u * blockScalarDiagonal k ϖ ^ j ∈ e.grp n := by
  filter_upwards [contract_upper (k := k) hϖ e (h.image continuous_transposeInv) (by rintro _ ⟨u, a, rfl⟩; exact transposeInv_mem_upper_iff.2 (h' a))] with j hj u hu
  exact transposeInv_mem_grp_iff.1 (by simpa only [transposeInv_mul, ← partialScalar_pow, transposeInv_inv, transposeInv_partialScalar, inv_inv] using hj _ ⟨u, hu, rfl⟩)

theorem iwasawa (h : Unif v ϖ) (g : GLv v n) : ∃ u l, ∃ κ ∈ KO v n, Uni u ∧ g = u * diagPow ϖ l * κ := have ⟨l, ⟨u, κ, a, b, c⟩, _⟩ := Main.Top.everyPlace_iwa_holds K v n ϖ h g; ⟨u, l, κ, b, a, c⟩
theorem iwasawa_upperTri (g : GLv v n) : ∃ p ∈ upperTri, ∃ κ ∈ KO v n, g = p * κ := by
  obtain ⟨ϖ, h⟩ := exists_unif v
  obtain ⟨u, l, κ, a, b, c⟩ := iwasawa h g
  exact ⟨_, mul_mem (upperTri_of_uni b) (diagonal_mem_triangular _ _), κ, a, c⟩
theorem iwasawa_parab (k : ℕ) (g : GLv v n) : ∃ p ∈ parab k, ∃ κ ∈ KO v n, g = p * κ := (iwasawa_upperTri g).imp fun _ h => ⟨parab_of_upperTri k h.1, h.2⟩
theorem iwasawa_parab' (k : ℕ) (g : GLv v n) : ∃ κ ∈ KO v n, ∃ p ∈ parab k, g = κ * p := have ⟨p, a, κ, b, c⟩ := iwasawa_parab k g⁻¹; ⟨κ⁻¹, inv_mem b, p⁻¹, inv_mem a, by rw [← _root_.mul_inv_rev, ← c, inv_inv]⟩
theorem iwasawa_parabBar (k : ℕ) (g : GLv v n) : ∃ p ∈ parabBar k, ∃ κ ∈ KO v n, g = p * κ := have ⟨p, a, κ, b, c⟩ := iwasawa_parab k (transposeInverse₃ g); ⟨transposeInverse₃ p, transposeInv_mem_parabBar_iff.2 a, transposeInverse₃ κ, transposeInv_mem_KO b, by rw [← transposeInv_mul, ← c, transposeInv_transposeInv₃]⟩
theorem iwasawa_parabBar' (k : ℕ) (g : GLv v n) : ∃ κ ∈ KO v n, ∃ p ∈ parabBar k, g = κ * p := have ⟨κ, b, p, a, c⟩ := iwasawa_parab' k (transposeInverse₃ g); ⟨transposeInverse₃ κ, transposeInv_mem_KO b, transposeInverse₃ p, transposeInv_mem_parabBar_iff.2 a, by rw [← transposeInv_mul, ← c, transposeInv_transposeInv₃]⟩
theorem cartan (h : Unif v ϖ) (g : GLv v n) : ∃ l, Antitone l ∧ ∃ κ ∈ KO v n, ∃ κ' ∈ KO v n, g = κ * diagPow ϖ l * κ' := Main.Top.s_LocalSphericalIntegrals_cartanDecompositionLocal K v n ϖ h g

end GeneralLinearForms.LocalBijection
