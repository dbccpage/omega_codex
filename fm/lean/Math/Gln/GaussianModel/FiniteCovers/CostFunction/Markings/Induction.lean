import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.WordDoubling
import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.InductionStep
import Gln.GaussianModel.FiniteCovers.CostFunction.WordLengthInduction

noncomputable section
namespace FiniteCoverTheory.Cost.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Plane.Band Entropy Filter Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (G : Gauss P.c.C) [Fact (G.sites ⊆ P.sitesᶜ)] (T : Target P) (a : ℕ)

def Ladder (t n : ℕ) (c ε : ℝ) : Prop := ∀ (I : Type) [Fintype I] [Nonempty I],
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (M : Model G Ω) (l : Lens Ω (I → DigitLevel a n)) (Y : _), M.Uses Y ∧ T.FunctionalBoundedBy c Y ∧ Size (t ^ 2) Y ∧ NearlyFixedByThinTranslations T M l Y ∧
    ∀ k ≤ n, ∀ ζ, Stepwise ζ → (∀ z, T.B.ψ z ≠ 0 → Rounds a k n (T.χ z) (ζ z)) →
      d2 Y (T.B.cells fun z => (√(Fintype.card I * t))⁻¹ • M.flag fun x => marks t (ζ z) (l.get x)) ≤ ε

variable {a} in
theorem Rounds.forms {k k' n χ ζ ζ'} (r : Rounds a k n χ ζ) (r' : Rounds a k' n χ ζ') (l : k ≤ n ∧ k' ≤ n ∧ 0 < n) (x : DigitLevel a n) :
    Below (-n) (Marks.form ζ (value x) - Marks.form ζ' (value x)) := ((r'.form (below_value x)).sub (r.form (below_value x))).congr (by ring)

variable [P.HasInfinity]

theorem base : ∀ᶠ t : ℕ in atTop, ∀ δ ≥ (0 : ℝ), 24 ≤ δ ^ 2 * t → Ladder G T a t t (t ^ 2) δ := by
  classical
  obtain ⟨A, rounds⟩ := exists_rounds T a
  obtain ⟨K, pK, gate⟩ := T.functionalBoundedBy_gate_smul
  filter_upwards [eventually_ge_atTop (A * 2 + dim a + 6), tendsto_natCast_atTop_atTop.eventually_ge_atTop (1503 * K)] with t big large δ p long I _ _
  obtain ⟨ζ, fine, r⟩ := rounds 2 t two_pos
  replace r (z) (p : T.B.ψ z ≠ 0) := r t (by omega) z (mem_target p).1 ((mem_target p).2.trans (by simp))
  have t₂ : (2 : ℝ) ≤ t := mod_cast (by omega : 2 ≤ t)
  obtain ⟨M⟩ : Nonempty (Model G (I → DigitLevel a t)) := inferInstance
  set c := (√(Fintype.card I * t))⁻¹
  have uniform (ζ ζ' : ℂ) : ∃ γ : Equiv.Perm (I → DigitLevel a t), ∀ v, marks t ζ' (γ v) = marks t ζ v := by
    have card (ζ u) : Fintype.card (I → DigitLevel a t) = Fintype.card (I → ZMod (2 ^ t)) * Fintype.card {v : I → DigitLevel a t // marks t ζ v = u} := by
      rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (marks (I := I) (a := a) (n := t) t ζ)), Fintype.card_sigma]
      refine Finset.sum_const_nat fun w _ => Fintype.card_congr ((Equiv.addRight fun i =>
        Vec.of (Pi.single origin (2 ^ (200 * t - t) * (u i - w i).val))).subtypeEquiv fun v => ?_)
      have e (i) := word_origin (t := t) (by omega) ζ (v i) 0 (u i - w i)
      simp only [add_zero] at e
      simp only [funext_iff, marks, Equiv.coe_addRight, Pi.add_apply, e, ← eq_sub_iff_add_eq, sub_sub_cancel]
    exact ⟨_, Equiv.ofFiberEquiv_map fun u => Fintype.equivOfCardEq (Nat.eq_of_mul_eq_mul_left Fintype.card_pos ((card ζ u).symm.trans (card ζ' u)))⟩
  choose γ spec using fun ζ => uniform ζ 1
  let g := M.gates (P := P) ⟨_, fine.1.comp fun ζ => (γ ζ).symm⟩
  have w := M.constW_flag (marks t 1) c
  have cells {ζ : Z → ℂ} (h : Stepwise ζ) := toW (cellIn_flag h M c (marks t))
  have eq : (g • T.B.cells fun _ => c • M.flag (marks t 1)) = T.B.cells fun z => c • M.flag (marks t (ζ z)) := by
    rw [gate_smul_cells _ (toW (.const w))]; congr 1; ext1 z
    rw [aut_smul, show g.1 z = M.gate _ from rfl, M.gate_smul_flag_eq_flag_comp_symm]; simp only [Equiv.symm_symm, spec]
  have size : Size 3 (T.B.cells fun _ => c • M.flag (marks t 1)) := .const (((Size.of_gaussian (M.law_flag (marks t 1))).smul (t := c) (by positivity)).mono (by
    grw [coe_toNNReal _ (ent_nonneg _), ent_pi' fun _ => ent_word_le _, mul_left_comm, inv_mul_le_one, mul_one])) fun t => (w t).2
  refine ⟨_, inferInstance, inferInstance, M, .id, T.B.cells fun z => c • M.flag (marks t (ζ z)), by rw [← eq]; exact (Model.Uses.flag _ c).gate _, ?_,
    by rw [← eq]; exact (size.gate g).mono (by nlinarith), ?_,
    fun k l ζ' step r' => d2_cells (cells fine.1) (cells step) p fun z o =>
      d2_gap M (gap_word_le fun _ _ => (r z o).forms (r' z o) (by omega) _) p (by linear_combination (Fintype.card I : ℝ) * long)⟩
  · rw [← eq]
    exact (gate 0 3 (501 * t) 1 g _ (.const w) size.norm_le (by simp) (by linarith)
      ((fine.mono (by simp) (by norm_cast; omega)).comp fun ζ => M.gate (γ ζ).symm) one_pos (by simp)).mono (by nlinarith)
  rintro S _ _ N rfl q step thin
  grw [moves_le_d2, gate_smul_cells _ (cells fine.1)]
  refine d2_cells ((cells fine.1).gate _) (cells fine.1) (by positivity) fun z o => (d2_words (J := Unit) (t := t) (c := c) N .id (fun _ => sized_form t (ζ z))
    (dim_pos a) (15 * t) (by omega) (by positivity) (unit_le (by linarith)) (fun i => (rare (thin z o i)).imp fun s => mt fun h => ?_)
      (congrArg _ (Model.flag_congr _ (by simp [funext_iff, marks])))).trans two_le_two
  exact ⟨h.1.mono, fun _ => ((r z o).symm.thin h).2.close.congr rfl⟩

theorem double : ∃ B, ∀ {t n y j : ℕ} {ε c η : ℝ}, Long B t n y j ε → c ≤ n ^ 2 → Ladder G T a t t c η →
    Ladder G T a (2 * t) n (c + (dim a + 5) * ε) (η + (dim a + 5) * ε) := by
  classical
  obtain ⟨A, ready⟩ := exists_ready G a T
  obtain ⟨C, step⟩ := step G T a
  obtain ⟨B, hB⟩ : ∃ B, B = A + C + dim a + 8 + ⌈3 * √(dim a) + 6 * √(400 * dim a)⌉₊ := ⟨_, rfl⟩
  refine ⟨B, fun {t n y j ε c η} h lc lower I _ _ => ?_⟩
  have chain := h.chain (by omega); have pε := h.mem.1; have half := h.mem.2
  obtain ⟨k, ζ, sζ, r, long, ready⟩ := ready (h.mono (by omega))
  obtain ⟨sc, step⟩ := step (n₀ := t) ((Nat.mul_le_mul_right n (by omega)).trans chain.2.2.2.2) h.digits
    ((Nat.mul_le_mul_right _ (by omega)).trans chain.2.1) h.level
  obtain ⟨Ω, _, _, M₀, l, Y₀, uses, cheap, size, firm, near⟩ := lower (I × Bool)
  obtain ⟨M, rfl⟩ := M₀.exists_extend (Lens.trans .fst .fst : Lens ((Ω × (I → DigitLevel a n)) × (I → Frac a (2 * t))) Ω)
  let R := (doubled n l).lens (Lens.fst (B := I → Frac a (2 * t)))
  obtain ⟨Y₁, r₁, near₁⟩ := ready M R
  set u := (√(Fintype.card I * (2 * t : ℕ)))⁻¹ with hu
  have tp : 0 < t := by omega
  have t₁ : dim a + 8 + (3 * √(dim a) + 6 * √(400 * dim a)) ≤ t := by
    have : (B : ℝ) ≤ t := mod_cast (by omega)
    rw [hB] at this; push_cast at this; linarith [Nat.le_ceil (3 * √(dim a) + 6 * √(400 * dim a))]
  have d₀ := (dim a).cast_nonneg (α := ℝ); have d₁ := sqrt_nonneg (dim a); have d₂ := sqrt_nonneg (400 * dim a)
  have t₂ : (8 * t : ℝ) ≤ t ^ 2 := by rw [sq]; gcongr; linarith
  have t₃ : (2 * t : ℝ) ^ 2 ≤ n ^ 2 := mod_cast Nat.pow_le_pow_left h.level 2
  have y₁ : (2 * n ^ 2 : ℝ) ≤ y := mod_cast (Nat.mul_le_mul_right _ (by omega)).trans h.scale
  have y₂ : (y : ℝ) ≤ y ^ 20 := le_self_pow₀ (by linarith) (by simp)
  have dε : dim a * ε ≤ dim a := mul_le_of_le_one_right d₀ (by linarith)
  have tε : (t : ℝ)⁻¹ ≤ ε := (inv_le_iff_one_le_mul₀ (by positivity)).2 (by simpa using (Nat.one_le_cast.2 (by omega)).trans (h.le (i := 1) (by simp)))
  have yε : (y : ℝ)⁻¹ ≤ ε := (inv_anti₀ (by positivity) (by linarith)).trans tε
  have six := le_loss a k; have k₀ := k.cast_nonneg (α := ℝ)
  have kt : k ≤ t := Nat.cast_le (α := ℝ).1 (by linarith [mul_le_of_le_one_left t.cast_nonneg (pow_le_one₀ (n := 2) pε.le (by linarith))])
  have unit {v d : ℝ} (l : v ≤ Fintype.card I * (2 * t : ℕ) * d) : u * √v ≤ √d := by grw [l, sqrt_mul (by positivity), inv_mul_cancel_left₀ (by positivity)]
  have r₀ : Ready T M R (y ^ 20) c (t ^ 2) Y₀ := .of_stable_chain sc uses cheap size firm ⟨by linarith, by linarith⟩ (by linarith) (fun _ _ _ => rfl) Prod.fst
    (bif ·.2 then t else 0) (fun j => by cases j.2 <;> simp) fun _ => rfl
  let v (x : (Ω × (I → DigitLevel a n)) × (I → Frac a (2 * t))) := (doubled n l).link (frac t ∘ x.2) x.1
  have w := M.constW_neg v u
  have keeps {γ : Equiv.Perm _} (c : ∀ q, Commute γ ((doubled n l).link q)) (x x') : v (Lens.fst.perm γ x) = v (Lens.fst.perm γ x') ↔ v x = v x' := by
    have e (x) : v (Lens.fst.perm γ x) = γ (v x) := (DFunLike.congr_fun (c _) x.1).symm
    rw [e, e, γ.injective.eq_iff]
  have r₂ : Ready T M R (y ^ 20) 0 t (T.B.cells fun _ => u • M.neg v) := by
    refine .of_steady sc (.neg _ _) (.const w) (.const (((Size.of_gaussian (M.law_neg v)).smul (t := u) (by positivity)).mono ?_) fun t => (w t).2)
      ⟨by linarith, by linarith⟩
      (fun _ _ => .const v u le_rfl (.inr ⟨rfl, fun q => keeps (γ := adds .snd q) fun _ =>
        (commute_char ..).mul_right ((doubled n l).commute ..).symm.inv_right⟩))
      (.const v u (by positivity) (.inr ⟨rfl, fun q => keeps (γ := (doubled n l).low q) fun _ =>
        ((doubled n l).commute ..).mul_right (commute_char ..).inv_right⟩)) (by linarith)
    refine (unit (d := dim a) ?_).trans' (le_refl _) |> fun e : u * √(given id v).toNNReal ≤ _ => by linarith
    rw [coe_toNNReal _ (given_nonneg ..)]
    exact (given_le_of_carry Prod.snd fun x x' e f => Prod.ext (by simpa [v, f] using e) f).trans ((ent_box_le _).trans_eq (by ring))
  obtain ⟨Ω', _, _, M', l', Y, rfl, uses, cheap, size, firm, X, hull, close⟩ :=
    step ((r₀.add sc r₁ (by refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)).add sc r₂ (by refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)) (by linarith) (by linarith)
  let m : Lens Ω' ((I × Bool → DigitLevel a t) × (I → DigitLevel a n)) := l'.trans (.trans .fst (l.prod .id))
  rw [show l'.trans R.top = m.trans .snd by apply lens_ext <;> simp [m, R, Pair.lens, doubled]] at firm
  refine ⟨Ω', inferInstance, inferInstance, M', _, remove u (M'.restrict m) Y, uses_remove m uses, (bounded_remove_register _ cheap).mono (by linarith),
    (size_remove _ (by positivity) size).mono ?_, firm.remove, fun k' lk ζ' sζ' r' => ?_⟩
  · have := unit (v := logb 2 (Nat.card (I × Bool → DigitLevel a t))) (d := 400 * dim a) (by
      simp only [Nat.card_eq_fintype_card, Fintype.card_fun, card_coord, ZMod.card, Nat.cast_pow, logb_pow]; simp [modulus, logb_pow]; linarith)
    rw [Nat.cast_mul, Nat.cast_two]; linarith
  have c₀ := cellIn_flag sζ (M'.restrict l') u fun ζ x => marks t ζ (l.get x.1.1)
  have c₁ := cellIn_flag sζ (M'.restrict l') u fun ζ x i => box (2 * t) ζ (R.top.get x i)
  have c₂ := cellIn_flag sζ (M'.restrict l') u fun ζ x => goal ζ (l.get x.1.1, x.1.2)
  have near := near k kt ζ sζ fun z o => (r z o).mono (by omega)
  rw [show (Fintype.card (I × Bool) * t : ℝ) = Fintype.card I * (2 * t : ℕ) by simp [mul_assoc]] at near
  have start := near_trans (Y := Y₀ + Y₁ + T.B.cells fun _ => u • (M'.restrict l').neg v) (η := η + dim a * ε)
    (by rw [cells_add (cellIn_add c₀ c₁) (.const w), cells_add c₀ c₁]; exact (d2_add_le ..).trans ((d2_add_add ..).trans (add_le_add near near₁)))
    (cellIn_add (cellIn_add c₀ c₁) (.const w)) c₂ (by positivity) fun z o => d2_link l _ (r z o).2 (by omega) pε.le long hu
  have forced := hull (d2 · (T.B.cells fun z => u • (M'.restrict l').flag fun x => goal (ζ z) (l.get x.1.1, x.1.2)) ≤ η + dim a * ε + 2 * ε + ε)
    (fun _ _ => d2_mid_le) fun S _ _ N e q small => (d2_triangle ..).trans (add_le_add ((d2_gate_smul ..).trans_le start) (by
      rw [gate_smul_cells _ (toW c₂)]
      exact d2_cells ((toW c₂).gate _) (toW c₂) pε.le fun z _ => (d2_goal (ζ := ζ z) l N small (by omega) (by rw [e])).trans
        (by grw [zpow_neg, ← le_two_pow, tε])))
  refine (near_trans ((d2_remove u (M'.restrict m) c₂ Y).trans ((d2_triangle ..).trans (add_le_add close forced))) (cellIn_removed _ _ c₂)
    (cellIn_flag sζ' M' u fun ζ x => marks (2 * t) ζ ((m.trans .snd).get x)) pε.le fun z o =>
      d2_removed_goal (M'.restrict m) ((r z o).forms (r' z o) (by omega)) h.level pε.le (by linarith) hu).trans (by linarith)

theorem climbs : ∃ A, Climbs (Ladder G T a) 1 A := by
  obtain ⟨B, double⟩ := double G T a
  have mono {t n c c' ε ε'} (h : Ladder G T a t n c ε) (l : c ≤ c') (k : ε ≤ ε') : Ladder G T a t n c' ε' := fun I _ _ =>
    have ⟨Ω, i, j, M, m, Y, u, c, s, f, d⟩ := h I
    ⟨Ω, i, j, M, m, Y, u, c.mono l, s, f, fun _ a _ b c => (d _ a _ b c).trans k⟩
  have split {δ x t : ℝ} (h : δ ∈ Ioc 0 (1 / 2)) {A : ℕ} (i C : ℕ) (l : i + C ≤ A) (p : 0 ≤ x) (k : δ⁻¹ ^ A * x ≤ t) : C * x ≤ δ ^ i * t := by
    have := h.1; have two := two_le_inv h
    grw [← k, ← pow_le_pow_right₀ (by linarith) l, pow_add, mul_assoc, inv_pow, mul_inv_cancel_left₀ (by positivity), ← two, le_two_pow, zpow_natCast]
  refine ⟨(dim a + 6) * 100 * 2 + 20 * B + 24, one_pos, mono, ?_, ?_⟩
  · filter_upwards [base G T a] with t h δ m l
    rw [one_mul]; exact h δ m.1.le (by simpa using split m 2 24 (by omega) zero_le_one ((mul_one _).trans_le l))
  filter_upwards [eventually_gt_atTop B] with t big δ m n level long c hc η _ h
  rw [one_mul] at h
  have := m.1
  have small : (dim a + 5) * δ ^ (dim a + 6) ≤ δ := by
    simpa using split (x := δ ^ (dim a + 6)) (t := 1) (A := dim a + 6) m 1 (dim a + 5) (by omega) (by positivity) (by rw [inv_pow]; exact inv_mul_le_one)
  refine mono (double (y := n ^ 3) (j := (Nat.log 2 n + 1) * 3) (ε := δ ^ (dim a + 6)) ⟨⟨by positivity,
    (pow_le_of_le_one m.1.le (by linarith [m.2]) (by simp)).trans m.2⟩, by omega, (Nat.mul_le_mul_right _ (by omega)).trans (pow_succ' n 2).ge,
    pow_mul 2 .. ▸ Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self one_lt_two n) (by simp), ?_⟩ hc.2 h) (by linarith) (by linarith)
  rw [← pow_mul, ← pow_mul, ← mul_assoc]
  refine le_trans ?_ (split m _ (20 * B) (by omega) (log_natCast_nonneg n) long)
  have u : log (2 ^ Nat.log 2 n) ≤ log n := log_le_log (by positivity) (mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have v : (1 : ℝ) ≤ Nat.log 2 n := mod_cast Nat.log_pos one_lt_two (by omega)
  rw [Real.log_pow] at u
  push_cast; linear_combination (B : ℝ) * (by nlinarith only [u, v, log_two_gt_d9] : (Nat.log 2 n + 1) * 3 + 1 ≤ 20 * log n)

end FiniteCoverTheory.Cost.Marks
