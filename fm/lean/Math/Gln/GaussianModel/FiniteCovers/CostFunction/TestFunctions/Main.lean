import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.LevelRemoval
import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.Induction

noncomputable section
namespace FiniteCoverTheory.Cost.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Function Plane.Band Entropy

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (G : Gauss P.c.C) [Fact (G.sites ⊆ P.sitesᶜ)]

variable {G} in
theorem Forgets.blurred_pow {A : Type} {D N q K k : ℕ} [NeZero N] [Fintype A] [Nonempty A] {B : P.Band} {M : Model G (A × (Fin D → ZMod N))} {Y : B.BandFlag} {y : ℝ}
    (h : Forgets M (high q) Y (y ^ K)) (d : q ∣ N) (p : 0 < y) (l : 80 * D * (1 + Real.logb 2 N) ≤ y ^ 2) (m : (y ^ (8 * (K + k) + 2)) ^ 2 ≤ q) :
    Blurred M Y (y ^ k)⁻¹ := by
  convert h.blurred (η := (y ^ (K + k))⁻¹) d (by positivity) (by grw [l, ← Real.le_sqrt_of_sq_le m]; exact le_of_eq (by field_simp; ring)) using 1
  rw [pow_add]; field_simp

variable {G} in
theorem d2_smul_cellwiseNegFlag {Ω A α : Type} {B : P.Band} {M : Model G Ω} (e : Ω ≃ A) {v : Z → A → α} (h : Stepwise v) {Y : B.BandFlag} {σ ν ε : ℝ} (p : 0 ≤ σ) (q : 0 ≤ ν)
    (near : d2 Y (cellwiseNegFlag B M ν fun z s => v z (e s)) ≤ ε) : d2 (σ • Y) (cellwiseNegFlag B (M.restrict (.ofEquiv e)) (σ * ν) v) ≤ σ * ε := by
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left near p)
  rw [← d2_smul _ _ p, cellwiseNegFlag, cellwiseNegFlag, cells, cells, ← B.fibred.cellFlag_smul (cellIn_neg M ν (h.comp fun v s => v (e s)))]
  congr! 3 with z
  rw [GaussianFoundations.Flag.smul_smul _ p q, M.neg_restrict]
  exact congrArg _ (M.neg_congr (by simp [Lens.rest_eq_iff]))

variable {G} in
theorem push_cellwiseNegFlag {Ω U A α : Type} {D N : ℕ} (B : P.Band) (M : Model G Ω) (l : Lens Ω ((U × A) × (Fin D → ZMod N))) {v : Z → U × A → α} {f : Z → A → Fin D → ℤ}
    (h : Stepwise v) (k : Stepwise f) (ν : ℝ) : push (M.restrict (l.trans (.prod .snd .id))) k • cellwiseNegFlag B (M.restrict (l.trans .fst)) ν v =
      cellwiseNegFlag B (M.restrict l) ν fun z s => (v z s.1, fun j => s.2 j - f z s.1.2 j) := by
  rw [← restrict_restrict _ l, ← restrict_restrict _ l]; generalize M.restrict l = M
  have : cellwiseNegFlag B (M.restrict .fst) ν v = cellwiseNegFlag B M ν fun z s => (v z s.1, s.2) := by
    rw [cellwiseNegFlag, cellwiseNegFlag]; congr! 3 with z
    rw [M.neg_restrict]; exact M.neg_congr (by simp)
  rw [this, push, M.gates_restrict, gates_cellwiseNegFlag _ (h.comp fun v (s : (U × A) × (Fin D → ZMod N)) => (v s.1, s.2))]
  exact congrArg (cellwiseNegFlag B M ν) (funext₂ fun _ _ => rfl)

variable [Linear Z] (T : Target P) (a : ℕ)

theorem exists_push : ∃ C : ℕ, ∀ {A I : Type} [Fintype I] {D : ℕ} {ω : A → I → Arr a} {φ : I → Fin D → Z → ℝ} {B K : ℝ} (y : ℕ), (∀ i j, T.IsPolynomial a K (φ i j)) →
    (∀ s i, ‖ω s i‖ ≤ B) → 0 ≤ K → Fintype.card I * (B * (K * 2⁻¹ ^ y)) ≤ 1 →
      ∃ f : Z → A → Fin D → ℤ, Fine 2 (y + 2 + C) f ∧ ∀ z, T.B.ψ z ≠ 0 → ∀ s j, |f z s j - ∑ i, coord (ω s i) origin * φ i j z| ≤ 2 :=
  (exists_centres Z).imp fun C h A I _ D ω φ B K y poly size K0 small => by
    obtain ⟨c, f, h⟩ := h 2 y
    refine ⟨_, f.comp fun z s j => ⌊∑ i, coord (ω s i) origin * φ i j z⌋, fun z n s j => ?_⟩
    have m := (mem_zone n le_rfl).2
    have h := h z (by push_cast; linarith)
    have := ((Z.abs_pos_sub_le _ _).trans h).trans (pow_le_one₀ (by simp) (by norm_num))
    have : |∑ i, coord (ω s i) origin * (φ i j (c z) - φ i j z)| ≤ 1 :=
      (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (B * (K * 2⁻¹ ^ y)) fun i _ => by
        grw [abs_mul, (poly i j).lipschitz _ _ (by linarith [abs_sub_abs_le_abs_sub (Z.pos (c z)) (Z.pos z)]) (by linarith), h, abs_coord_le, size]).trans
          (by rwa [nsmul_eq_mul]))
    simp only [mul_sub, Finset.sum_sub_distrib, abs_le] at this ⊢
    constructor <;> linarith [Int.floor_le (∑ i, coord (ω s i) origin * φ i j (c z)), Int.lt_floor_add_one (∑ i, coord (ω s i) origin * φ i j (c z))]

theorem eventually_le_pow (K : ℝ) (i : ℕ) : ∀ᶠ C : ℕ in atTop, ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), K * (ε ^ 3)⁻¹ ^ i ≤ ε⁻¹ ^ C := by
  obtain ⟨j, h⟩ := pow_unbounded_of_one_lt K one_lt_two
  filter_upwards [eventually_ge_atTop (j + 3 * i)] with C l ε m
  have := m.1; have u := two_le_inv m
  grw [← pow_le_pow_right₀ (by linarith) l, pow_add, pow_mul, inv_pow ε 3, h]; gcongr

theorem mild_target {z} (n : T.B.ψ z ≠ 0) : Mild a (T.χ z) (50 * Real.exp (1 / 2) ^ (2 * a)) := have m := mem_zone n le_rfl
  ⟨chi_ne m.1, (norm_monom_le (norm_chi_le m).1 (by simp)).trans_eq (by ring), (norm_monom_le (norm_chi_le m).2 (by simp)).trans_eq (by ring)⟩

variable [P.HasInfinity]

set_option maxHeartbeats 500000 in
theorem exists_pushed (D : ℕ) : ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ {N t : ℕ} [NeZero N] {Ω U I : Type} [Finite Ω] [Nonempty Ω] [Fintype U] [Nonempty U] [Fintype I] [DecidableEq I] {u : U → I → ℕ}
    {M : Model G Ω} {l : Lens Ω ((U × DigitLevelRegister I a (2 ^ (16 * n))) × (Fin D → ZMod N))} {Y : T.B.BandFlag} {φ : I → Fin D → Z → ℝ} {c s ε η : ℝ}, η = (((16 * n : ℕ) : ℝ) ^ 9)⁻¹ →
    Ladder N u M (l.trans .fst) (unit I t) c s ε η Y → KnowsErrors N M Y (l.get · |>.1.2) DigitLevelRegister.vec (3 / (2 ^ (16 * n) : ℕ)) η →
    Blurred (M.restrict (l.trans (.prod .snd .id))) Y η → (∀ i j, T.IsPolynomial a (2 ^ n) (φ i j)) → Fintype.card I ≤ 2 ^ n →
    Real.logb 2 (Fintype.card U) ≤ Fintype.card I * t → ε ≤ 1 → ∃ (d : Z → U → I → Coord a → ℤ) (f : Z → DigitLevelRegister I a (2 ^ (16 * n)) → Fin D → ℤ) (Y : T.B.BandFlag),
      Stepwise d ∧ Stepwise f ∧ T.FunctionalBoundedBy (c + C * 4) Y ∧ ‖Y‖ ≤ 4 ∧
      d2 Y (cellwiseNegFlag T.B (M.restrict l) (unit I t) fun z s => (goal (d z) s.1, fun j => s.2 j - f z s.1.2 j)) ≤ ε ∧
      ∀ z, T.B.ψ z ≠ 0 → IsShift (T.χ z) (2 ^ (16 * n)) u (d z) ∧ ∀ s j, |f z s j - ∑ i, coord (s.vec i) origin * φ i j z| ≤ 2 := by
  obtain ⟨C, Cp, tr⟩ := transfer G T a
  obtain ⟨K, ex⟩ := exists_push T a
  refine ⟨C, Cp, ?_⟩
  filter_upwards [eventually_ge_atTop (K + D + 2), tendsto_natCast_atTop_atTop.eventually_ge_atTop (3 * C)] with n big nC N t _ Ω U I _ _ _ _ _ _ u M l Y φ c s ε η e h kn bl
    poly card cU ε1
  have big : (K + D + 2 : ℝ) ≤ n := by exact_mod_cast big
  have K0 := K.cast_nonneg (α := ℝ); have D0 := D.cast_nonneg (α := ℝ)
  have nW : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
  have card : (Fintype.card I : ℝ) ≤ 2 ^ n := by exact_mod_cast card
  have n1 : (1 : ℝ) ≤ n := by linarith
  obtain ⟨f, fine, hf⟩ := ex (19 * n) poly (DigitLevelRegister.norm_le (E := 2 ^ (16 * n))) (by positivity) (by
    grw [card]; simp only [inv_pow, Nat.cast_pow, Nat.cast_two, pow_mul']; field_simp; linarith)
  obtain ⟨d, sd, shift, near⟩ := h.near
  have nY : ‖Y‖ ≤ 4 := by
    have := (d2_triangle _ _ 0).trans (add_le_add near le_rfl)
    rw [cellwiseNegFlag_goal _ _ _ sd] at this
    simp only [d2_zero, norm_gate_smul] at this; linarith [(size_words T.B (M.restrict (l.trans .fst)) cU).norm_le]
  obtain ⟨S, _, _, M', Y', rfl, hull, nY, ch⟩ := tr (x := (33 * n : ℕ)) (l := l.trans (.prod .snd .id)) (fine.mono le_rfl (by push_cast; linarith)) h.uses h.stepFlagCondition nY kn bl
    poly hf DigitLevelRegister.norm_le (by simp) (by push_cast; linarith) (by rw [e]; push_cast; positivity)
    (by rw [e]; push_cast; field_simp; linarith [one_le_pow₀ n1 (n := 5)])
    (by grw [Real.rpow_natCast, card, (by linarith : (D : ℝ) ≤ 2 ^ n), ← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega))
    ⟨by linarith, by rw [Real.rpow_natCast]; exact pow_le_pow_right₀ one_le_two (by omega)⟩ (by positivity)
    (by simp only [Real.rpow_natCast, inv_pow, Nat.cast_pow, Nat.cast_two, pow_mul']; field_simp; linarith)
    (by grw [card]; simp only [Nat.cast_pow, Nat.cast_two, pow_mul']; field_simp; linarith [le_self_pow₀ (n1.trans nW) (by simp : 14 ≠ 0)])
  refine ⟨d, f, _, sd, fine.1, ch, by simpa using nY, ?_, fun z n => ⟨shift z n, hf z n⟩⟩
  have := hull (d2 · (cellwiseNegFlag T.B ((M'.restrict .fst).restrict (l.trans .fst)) (unit I t) fun z => goal (d z)) ≤ ε) (fun _ _ => d2_mid_le_of) fun k => by
    rwa [← d2_gate_smul (M'.gates (spills (l.trans (.prod .snd .id)) k)), spills_cellwiseNegFlag M' l k (sd.comp goal)] at near
  rwa [← d2_gate_smul (push ((M'.restrict .fst).restrict (l.trans (.prod .snd .id))) fine.1), push_cellwiseNegFlag T.B _ l (sd.comp goal) fine.1] at this

set_option maxHeartbeats 800000 in
theorem _root_.FiniteCoverTheory.Cost.Target.testsFit_holds : T.TestFunctionCompatibility G a := fun D => by
  classical
  obtain ⟨C₁, top⟩ := (climbs G T a).choose_spec.top
  obtain ⟨K, hK⟩ : ∃ K, K = (8 * (60 * 4 + 9) + 2) * 2 := ⟨_, rfl⟩
  obtain ⟨A, step⟩ := HasLadder.step G T a (D * (K + 1))
  obtain ⟨C₂, Cp, push⟩ := exists_pushed G T a D
  obtain ⟨n₀, big⟩ := eventually_atTop.1 ((eventually_forall_ge_atTop.2 step).and (push.and (eventually_ge_atTop D)))
  let B := 50 * Real.exp (1 / 2) ^ (2 * a)
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_le_pow (2 * n₀) 0, eventually_le_pow (10 * (K + 1)) 0, eventually_le_pow 10 A, eventually_le_pow (8 + 8 * C₂) C₁,
    eventually_le_pow (2 * ((Fintype.card (Coord a) + D) * Real.logb 2 (B + 2))) 2] with C h₁ h₂ h₃ h₄ h₅ ε m n t n2 l N _ ⟨n', ⟨tn', nn'⟩, eN⟩ I _ _ M φ card poly
  specialize h₁ ε m; specialize h₂ ε m; specialize h₃ ε m; specialize h₄ ε m; specialize h₅ ε m
  have εp := m.1
  have δε : ε ^ 3 ≤ ε / 4 := by grw [pow_succ, (by gcongr; exact m.2 : ε ^ 2 ≤ (1 / 2) ^ 2)]; linarith
  have δm : ε ^ 3 ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by positivity, by linarith [m.2]⟩
  have Rp : 0 < ε⁻¹ ^ C := by positivity
  generalize ε ^ 3 = δ at *; generalize ε⁻¹ ^ C = R at *
  have δp := δm.1
  have δ1 := one_le_pow₀ (one_le_two.trans (two_le_inv δm)) (n := C₁)
  have lg : 1 / 2 ≤ Real.log n := le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (by exact_mod_cast n2))
  have Rt : R ≤ 2 * t := by nlinarith
  have tp : (0 : ℝ) < t := by linarith
  have tn : (t : ℝ) ≤ n := by exact_mod_cast tn'.trans nn'
  obtain ⟨step, push, Dn⟩ := big n (by exact_mod_cast (by linarith : (n₀ : ℝ) ≤ n))
  have lg' : Real.log (16 * n : ℕ) ≤ 5 * Real.log n := by
    grw [Nat.cast_mul, Real.log_mul (by simp) (by simp; omega), show ((16 : ℕ) : ℝ) = (2 : ℕ) ^ 4 by norm_num, Real.log_pow, n2]; push_cast; linarith
  obtain ⟨t', t1, t2, lower⟩ := top δ δm (8 * n) t (by omega) (by grw [(by omega : 8 * n ≤ 16 * n), lg', ← l, ← mul_assoc]; gcongr; nlinarith) (by omega)
  have t3 : (t : ℝ) ≤ 2 * t' := by nlinarith [δm.2]
  have t3' : t ≤ 2 * t' := by exact_mod_cast t3
  obtain ⟨k, k1, k2⟩ : ∃ k, (16 * n) ^ K ≤ 2 ^ k ∧ 2 ^ k ≤ (16 * n) ^ (K + 1) := ⟨_, (Nat.lt_pow_succ_log_self one_lt_two _).le,
    Nat.mul_le_mul (Nat.pow_log_le_self _ (by positivity)) (by omega)⟩
  have k3 : (k : ℝ) ≤ (K + 1) * Real.logb 2 (16 * n : ℕ) := by
    have := Real.logb_le_logb_of_le one_lt_two (by positivity) ((Nat.cast_le (α := ℝ)).2 k2)
    rwa [Nat.cast_pow, Nat.cast_pow, Real.logb_pow, Real.logb_pow, Nat.cast_two, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_succ] at this
  have kt : k ≤ t := (Nat.cast_le (α := ℝ)).1 (by
    grw [k3, Real.logb, lg', ← (by linarith [Real.log_two_gt_d9] : 1 / 2 ≤ Real.log 2), ← l, ← h₂]; exact le_of_eq (by ring))
  have cU : Real.logb 2 (Fintype.card (I → Fin (2 ^ t))) ≤ Fintype.card I * (2 * t' : ℕ) := by grw [← t3']; simp [Real.logb_pow]
  obtain ⟨Ω, _, _, l, h⟩ := step (16 * n) (by omega) δ δm lower (by omega) (by omega) (by grw [lg']; nlinarith)
    (by push_cast; nlinarith) (((16 * n : ℕ) : ℝ) ^ 9)⁻¹ (by positivity) N (u := fun (s : I → Fin (2 ^ t)) i => s i) (high (D := D) (N := N) (2 ^ k))
    (fun s i => (s i).2.trans_le (Nat.pow_le_pow_right two_pos t3')) cU (by
      grw [given_high_le (by positivity), Nat.cast_mul, Nat.cast_succ K, mul_assoc, ← k3]; simp [Real.logb_pow])
  let e : ((I → Fin (2 ^ t)) × DigitLevelRegister I a (2 ^ (16 * n))) × (Fin D → ZMod N) ≃ ((Fin D → ZMod N) × (I → Fin (2 ^ t))) × DigitLevelRegister I a (2 ^ (16 * n)) :=
    ⟨fun s => ((s.2, s.1.1), s.1.2), fun s => ((s.1.2, s.2), s.1.1), fun _ => rfl, fun _ => rfl⟩
  obtain ⟨M, rfl⟩ := M.exists_extend ((l.trans (.ofEquiv e)).trans .fst)
  obtain ⟨Y, h, kn, fg⟩ := h M
  rw [← pow_mul ((16 * n : ℕ) : ℝ) 60 4] at fg
  obtain ⟨d, f, Y, sd, sf, ch, nY, near, h⟩ := push (φ := fun i j z => -φ i j z) rfl h kn (fg.blurred_pow (eN ▸ pow_dvd_pow 2 (kt.trans tn')) (by positivity)
    (by rw [eN, Nat.cast_pow, Real.logb_pow, Nat.cast_two, Real.logb_self_eq_one one_lt_two]; exact_mod_cast (by nlinarith : 80 * D * (1 + n' * 1) ≤ (16 * n) ^ 2))
    (by rw [← pow_mul, ← hK]; exact_mod_cast k1))
    (fun i j => ⟨by simpa using (poly i j).bound, by simpa only [neg_sub_neg, abs_sub_comm] using (poly i j).lipschitz, fun z p g q =>
      have ⟨A, h⟩ := (poly i j).coset z p g q; ⟨-A, by simp [h]⟩⟩) card cU (by linarith [δm.2])
  obtain ⟨σ, σ0, σ2, eσ⟩ : ∃ σ, 0 ≤ σ ∧ σ ≤ 2 ∧ unit I t = σ * unit I (2 * t') := ⟨_, mul_nonneg (unit_nonneg t) (Real.sqrt_nonneg _),
    unit_mul_le (I := I) (t := t) (v := Fintype.card I * (2 * t' : ℕ)) two_pos.le (by grw [t1]; push_cast; gcongr _ * ?_; linarith),
      (mul_inv_cancel_right₀ (Real.sqrt_pos.2 (mul_pos (by positivity) (by push_cast; linarith))).ne' _).symm⟩
  refine fits_of_pushed ((M.restrict l).restrict (.ofEquiv e)) (ν := unit I t) (B := B) (K := 2 ^ n) sd sf ((ch.smul σ0).mono (by grw [σ2]; nlinarith [δm.2]))
    (by grw [GaussianFoundations.Flag.norm_smul _ σ0, nY, σ2]; nlinarith) ?_ (unit_nonneg t) (fun s i => (s i).2.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    (fun z p => ⟨(h z p).1, mild_target T a p, fun i j => (poly i j).bound z (mem_zone p (by simp)).2, (h z p).2⟩) ?_ (unit_mul_le (by positivity) ?_)
  · rw [eσ]
    have st := sd.map₂ sf fun d f (s : ((Fin D → ZMod N) × (I → Fin (2 ^ t))) × DigitLevelRegister I a (2 ^ (16 * n))) => (goal d (s.1.2, s.2), fun j => s.1.1 j - f s.2 j)
    have := d2_smul_cellwiseNegFlag e st σ0 (unit_nonneg _) near
    exact this.trans (by grw [σ2]; linarith)
  · have : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ one_le_two (by omega)
    grw [card]; simp only [Nat.cast_pow, Nat.cast_two, pow_mul']; field_simp; grw [← this]; norm_num
  · have p : 0 ≤ Real.logb 2 (B + 2) := Real.logb_nonneg one_lt_two (by linarith [(by positivity : 0 ≤ B)])
    have : (Fintype.card (Coord a) + D) * Real.logb 2 (B + 2) ≤ t * (ε / 2) ^ 2 := by
      grw [← (by linarith : δ ≤ ε / 2), ← mul_inv_le_iff₀ (by positivity), ← inv_pow]; linarith
    grw [← this]; simp only [carry, Fintype.card_unit, Nat.cast_one, Fintype.card_fin]
    linarith [le_mul_of_one_le_left (mul_nonneg D.cast_nonneg p) (by exact_mod_cast Fintype.card_pos : (1 : ℝ) ≤ Fintype.card I)]

end FiniteCoverTheory.Cost.Tests
