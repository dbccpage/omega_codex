import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.InductionStep

noncomputable section
namespace FiniteCoverTheory.Cost.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Function Plane.Band Entropy

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (G : Gauss P.c.C) [Fact (G.sites ⊆ P.sitesᶜ)] (T : Target P)
  {U I : Type} (a : ℕ)

def unit (I : Type) [Fintype I] (t : ℕ) : ℝ := (√(Fintype.card I * t))⁻¹

theorem unit_nonneg [Fintype I] (t) : 0 ≤ unit I t := by unfold unit; positivity

theorem unit_mul_le [Fintype I] {t : ℕ} {v m : ℝ} (p : 0 ≤ m) (h : v ≤ Fintype.card I * (t * m ^ 2)) : unit I t * √v ≤ m :=
  inv_mul_le_of_le_mul₀ (by positivity) p (by grw [h, ← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq p])

theorem exists_shift : ∃ C : ℕ, ∀ n ≥ (2 : ℕ), ∀ {U I : Type} {u : U → I → ℕ}, (∀ s i, u s i < 2 ^ n) →
    ∃ d, Fine 2 (C * n) d ∧ ∀ z, T.B.ψ z ≠ 0 → IsShift (a := a) (T.χ z) (2 ^ n) u (d z) := (exists_rounds T a (-1)).imp fun C h n n2 U I u l => by
  obtain ⟨A, f, h⟩ := h n (by omega)
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast n2
  refine ⟨_, (f.comp fun A s i c => ⌊(2 ^ n) ^ 2 * (u s i * coord A c)⌋).mono n2 le_rfl, fun z m s i c => ?_⟩
  have h : ‖A z - monom (T.χ z)⁻¹‖ ≤ _ := zpow_neg_one (T.χ z) ▸ h z (mem_zone m (by linarith))
  have l : (u s i : ℝ) ≤ 2 ^ n := by exact_mod_cast (l s i).le
  push_cast
  grw [abs_sub_le _ ((2 ^ n) ^ 2 * (u s i * coord (A z) c)), abs_sub_comm, Int.self_sub_floor, Int.abs_fract, Int.fract_lt_one, ← mul_sub, ← mul_sub, abs_mul,
    abs_mul, abs_sq, Nat.abs_cast, coord_sub_le, h, l]
  field_simp; norm_num

variable {a} in
theorem given_exact_le {E S : ℕ} [NeZero E] [Fintype U] [Nonempty U] [Fintype I] [DecidableEq I] {d : U → I → Coord a → ℤ} (h : ∀ s i c, |d s i c| ≤ S) (l : S ≤ E ^ 3) :
    given (fun (s : U × DigitLevelRegister I a E) i c => (s.2 i c).val - d s.1 i c) (goal d) ≤ Fintype.card I * (Fintype.card (Coord a) * (6 * √(S / (E ^ 3 : ℕ)))) := by
  refine given_pi_le_mul fun i => given_pi_le_mul fun c => ?_
  have rare (b : ℤ) (F : U × DigitLevelRegister I a E → Prop) (k : ∀ s, F s → ((s.2 i c).val : ℤ) ∈ Finset.Ico b (b + S)) : ent F ≤ 3 * √(S / (E ^ 3 : ℕ)) := by
    have := ((Lens.snd (A := U)).trans ((Lens.apply (A := fun _ : I => Vec a (E ^ 3)) i).trans (.apply c))).uniform.prob_comp_eq fun x => (x.val : ℤ) ∈ Finset.Ico b (b + S)
    grw [entropy_le_sqrt_prob, (prob_mono₇ k).trans this.le, prob_eq_card, ZMod.card]; gcongr
    refine (Nat.card_le_card_of_injective (fun x => (⟨_, x.2⟩ : Finset.Ico b (b + S))) fun x y e =>
      Subtype.ext (ZMod.val_injective _ (Int.ofNat_inj.1 congr($e.1)))).trans (by rw [Nat.card_eq_finsetCard]; simp)
  refine (given_le_of_carry (fun s => ((s.2 i c).val - d s.1 i c < 0, (E ^ 3 : ℕ) ≤ (s.2 i c).val - d s.1 i c)) fun s s' e f => ?_).trans ?_
  · refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (m := (E ^ 3 : ℕ)) ?_ ?_)
    · rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simpa [goal] using congr($e i c).symm
    have := abs_le.1 (h s.1 i c); have := abs_le.1 (h s'.1 i c); have := (s.2 i c).val_lt; have := (s'.2 i c).val_lt
    simp only [Prod.mk.injEq, eq_iff_iff] at f; rw [abs_lt]; omega
  grw [ent_pair_le, rare 0, rare ((E ^ 3 : ℕ) - S)]
  · linarith
  all_goals intro s k; have := abs_le.1 (h s.1 i c); have := (s.2 i c).val_lt; rw [Finset.mem_Ico]; omega

def HasLadder (t n : ℕ) (c ε : ℝ) : Prop := ∀ (N) [NeZero N] ⦃U I : Type⦄ [Fintype U] [Nonempty U] [Fintype I] [Nonempty I] ⦃u : U → I → ℕ⦄,
  (∀ s i, u s i < 2 ^ t) → Real.logb 2 (Fintype.card U) ≤ Fintype.card I * t → ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (l : Lens Ω (U × DigitLevelRegister I a (2 ^ n))),
    ∀ M : Model G Ω, ∃ Y : T.B.BandFlag, Ladder N u M l (unit I t) c (n ^ 2) ε (2 ^ t)⁻¹ Y

variable {G a} in
theorem cellwiseNegFlag_goal {E : ℕ} (B : P.Band) (M : Model G (U × DigitLevelRegister I a E)) (ν) {d : Z → U → I → Coord a → ℤ} (h : Stepwise d) :
    cellwiseNegFlag B M ν (fun z => goal (d z)) = M.gates (records (S := DigitLevelRegister I a E) (h.comp fun d s i => Vec.of (d s i))) • B.cells fun _ => ν • M.neg Prod.snd := by
  have := gates_cellwiseNegFlag (B := B) (M := M) (c := ν) (records (S := DigitLevelRegister I a E) (h.comp fun d s i => Vec.of (d s i))) (.const Prod.snd)
  exact this.symm

variable {G} in
theorem size_words {X : Type} [Fintype U] [Nonempty U] [Fintype I] [Fintype X] [Nonempty X] (B : P.Band) (M : Model G (U × X)) {t : ℕ}
    (h : Real.logb 2 (Fintype.card U) ≤ Fintype.card I * t) : Size 3 (B.cells fun _ => unit I t • M.neg Prod.snd) :=
  (size_cells (M.constW_neg _ _) (M.law_neg _) (unit_nonneg t) (unit_mul_le zero_le_one (by
    rw [given_id, uniform_snd.ent_self, Fintype.card_prod, Nat.cast_mul, Real.logb_mul (by positivity) (by positivity)]; linarith))).mono (by simp)

theorem base [P.HasInfinity] : ∀ᶠ t : ℕ in atTop, ∀ δ ≥ 0, HasLadder G T a t (8 * t) (t ^ 2) δ := by
  classical
  obtain ⟨C, shift⟩ := exists_shift T a
  obtain ⟨K, Kp, gate⟩ := T.functionalBoundedBy_gate_smul
  filter_upwards [eventually_ge_atTop 3, tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (24 * K * (C + 1))).and
    ((eventually_ge_atTop (Real.exp (1 / 2) ^ (2 * a) + 1)).and (eventually_ge_atTop (24 * Fintype.card (Coord a) : ℝ))))]
    with t t3 ⟨tK, te, tD⟩ δ δ0 N _ U I _ _ _ _ u lt card
  have t1 : (3 : ℝ) ≤ t := by exact_mod_cast t3
  have tW : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast t.lt_two_pow_self.le
  have eE : ((2 ^ (8 * t) : ℕ) : ℝ) = (2 ^ t) ^ 8 := by push_cast; ring
  obtain ⟨d, f, shift⟩ := shift (8 * t) (by omega) fun s i => (lt s i).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  refine ⟨_, inferInstance, inferInstance, .id, fun M => ⟨cellwiseNegFlag T.B M (unit I t) fun z => goal (d z), ?_, ?_, ?_, ⟨d, f.1, shift, (d2_self _).trans_le δ0⟩,
    _, f.1.comp fun d s i c => (s.2 i c).val - d s.1 i c, (knows_cellwiseNegFlag (f.1.comp goal) (unit_nonneg t) fun z n =>
      given_exact_le (S := (2 ^ t) ^ 18) (fun s i c => ?_) (by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))).mono ?_,
    fun z n s s' e i => ?_⟩⟩
  · rw [cellwiseNegFlag_goal _ _ _ f.1]; exact (Model.Uses.neg _ _).gate _
  · rw [cellwiseNegFlag_goal _ _ _ f.1]
    have C0 := C.cast_nonneg (α := ℝ)
    exact (gate 0 3 ((C + 1) * (8 * t)) 1 _ _ (.const (M.constW_neg _ _)) (size_words _ M card).norm_le (by simp) (by nlinarith)
      ((f.comp fun d => M.gate (record fun s i => Vec.of (d s i))).mono le_rfl (by push_cast; linarith)) one_pos (by simp)).mono (by nlinarith)
  · rw [cellwiseNegFlag_goal _ _ _ f.1]; exact ((size_words _ M card).gate _).mono (by push_cast; nlinarith)
  · refine (Int.cast_le (R := ℝ)).1 ?_
    push_cast
    grw [sub_le_iff_le_add.1 ((abs_sub_abs_le_abs_sub _ _).trans (shift z n s i c)), eE, abs_mul, abs_mul, abs_sq, Nat.abs_cast, abs_coord_le,
      norm_monom_le (norm_chi_le (mem_zone n le_rfl)).2 (by simp), le_sub_iff_add_le.2 (te.trans tW), (by exact_mod_cast (lt s i).le : (u s i : ℝ) ≤ 2 ^ t)]
    all_goals generalize (2 : ℝ) ^ t = W at *; linarith [le_self_pow₀ (by linarith : 1 ≤ W) (by simp : 17 ≠ 0)]
  · rw [mul_left_comm, ← le_div_iff₀' two_pos]
    refine unit_mul_le (by positivity) (mul_le_mul_of_nonneg_left ?_ (by simp))
    rw [Nat.cast_pow _ 3, eE, Nat.cast_pow, Nat.cast_pow, Nat.cast_two]
    generalize (2 : ℝ) ^ t = W at *
    have : 0 < W := by linarith
    rw [show W ^ 18 / (W ^ 8) ^ 3 = (W⁻¹ ^ 3) ^ 2 by field_simp, Real.sqrt_sq (by positivity)]; field_simp; nlinarith
  · have m := mem_zone n le_rfl
    rw [vec_sub_vec (T.χ z) u, map_add, map_smul, err_monom_inv (chi_ne m.1), smul_zero, add_zero]
    grw [norm_err_le, (shift z n).offset_le fun c => congr($e i c), norm_monom_le (norm_chi_le m).1 (by simp), te, tW, eE]
    generalize (2 : ℝ) ^ t = W at *
    have : 0 < W := by linarith
    field_simp; linarith [le_self_pow₀ (by linarith : 1 ≤ W) (by simp : 7 ≠ 0)]

end FiniteCoverTheory.Cost.Tests
