import Gln.GaussianModel.FiniteCovers.CostFunction.Strip
import Gln.GaussianModel.FiniteCovers.CostFunction.Forcing
import Gln.GaussianModel.FiniteCovers.CostFunction.BaseFibreExchange.Main
import Mathlib.Analysis.Complex.ExponentialBounds
import Gln.GaussianModel.FiniteCovers.IsolatedValues.LowCostMarks

noncomputable section
namespace FiniteCoverTheory.Cost
open GaussianFoundations GaussianFoundations.Flag Set Matrix Entropy Isolation Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C} {F : Coef Z} {D n : ℕ}

theorem abs_form_le {c v : Fin D → ℝ} {A : Matrix (Fin D) (Fin D) ℝ} {K a : ℝ} (h : ∀ i j, |c i * v j| ≤ K) (k : ∀ i j, |A i j| ≤ a) :
    |c ⬝ᵥ A *ᵥ v| ≤ D ^ 2 * K * a := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_product']
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (K * a) fun p _ => ?_).trans_eq (by simp; ring))
  rw [mul_comm (A _ _), ← mul_assoc, abs_mul]; exact mul_le_mul (h ..) (k ..) (abs_nonneg _) ((abs_nonneg _).trans (h p.1 p.2))

theorem eventually_rounding (D : ℕ) (K : ℝ) : ∃ C : ℕ, ∀ n ≥ C, ∀ {c v : Fin D → ℝ} {A B : Matrix (Fin D) (Fin D) ℝ}, (∀ i j, |c i * v j| ≤ K * 32 ^ n) →
    (∀ i j, |A i j - B i j| ≤ (2 ^ (15 * n))⁻¹) → |c ⬝ᵥ A *ᵥ v - c ⬝ᵥ B *ᵥ v| ≤ 1 := by
  obtain ⟨C, big⟩ := pow_unbounded_of_one_lt (D ^ 2 * K) one_lt_two
  refine ⟨C, fun n l c v A B h k => ?_⟩
  rw [← dotProduct_sub, ← sub_mulVec]
  refine (abs_form_le h k).trans (mul_inv_le_one_of_le₀ ?_ (by positivity))
  grw [← mul_assoc, big.le.trans (pow_le_pow_right₀ one_le_two l), ← mul_pow, pow_mul]; gcongr; norm_num

theorem long_le {C k : ℕ} {Q : ℝ} (p : 0 < C) (h : 2 ≤ n) (q : 2 ≤ Q) {m : ℕ} (l : k + C ≤ m) : Q ^ k * log (C * n : ℕ) ≤ Q ^ m * log n := by
  have : C * n ≤ n ^ C := (mul_comm ..).trans_le (Nat.mul_le_pow (by omega) C)
  have a : log (C * n : ℕ) ≤ C * log n := by rw [← log_pow]; exact log_le_log (by positivity) (by exact_mod_cast this)
  have b : (C : ℝ) ≤ Q ^ C := (pow_le_pow_left₀ zero_le_two q C).trans' (by exact_mod_cast Nat.lt_two_pow_self.le)
  grw [a, b, ← mul_assoc, ← pow_add]; gcongr; linarith

theorem norm_mark_le (M : Model G (Box D n)) (k : ReadingData) (c) : ‖(√k.bits)⁻¹ • M.flag (k.var c)‖ ≤ 1 := by
  rw [GaussianFoundations.Flag.norm_smul _ (by positivity), M.norm_flag]; exact inv_mul_le_one_of_le₀ (sqrt_le_sqrt (k.ent_le _)) (by positivity)

theorem norm_test_le {u : Push} (M : Model G (Box D n × u.κ)) (v) : ‖(√u.bits)⁻¹ • M.neg (u.var v)‖ ≤ 1 := by
  rw [GaussianFoundations.Flag.norm_smul _ (by positivity), M.norm_neg, u.given_id]; exact inv_mul_le_one

namespace Target
variable [Linear Z] (T : Target P)

theorem isPolynomial (h : F.IsPolynomial P.ι) {K : ℝ} (p : 0 ≤ K) : ∃ C : ℕ, ∀ ⦃n m : ℕ⦄, 0 < n → C * n ≤ m → ∀ x, |Z.pos x| ≤ n → ∀ {c v : Fin F.D → ℝ},
    (∀ i j, |c i * v j| ≤ K * 8 ^ n) → T.IsPolynomial F.a (2 ^ m) fun z => c ⬝ᵥ F.M (x * z⁻¹) *ᵥ v := by
  obtain ⟨C, one, bound, lip⟩ := Linear.lipschitz_entries F.M F.continuous
  obtain ⟨k, big⟩ := pow_unbounded_of_one_lt (max (F.D ^ 2 * K * C * exp (C * 3)) (8 * exp C)) one_lt_two
  rw [max_lt_iff] at big
  refine ⟨2 * k, fun n m pos le x l c v small => ?_⟩
  have key : F.D ^ 2 * (K * 8 ^ n) * (C * exp (C * (n + 3))) ≤ 2 ^ m := calc
    _ = F.D ^ 2 * K * C * exp (C * 3) * (8 * exp C) ^ n := by rw [mul_add, exp_add, mul_comm C n, exp_nat_mul]; ring
    _ ≤ _ := by grw [big.1, big.2, ← pow_mul, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by nlinarith)
  have near {z} (b : |Z.pos z| ≤ 3) : |Z.pos (x * z⁻¹)| ≤ n + 3 := by rw [Z.pos_mul]; exact (abs_add_le ..).trans (add_le_add l (by simpa))
  refine ⟨fun z b => (abs_form_le small fun i j => (bound _ i j).trans (by grw [near b])).trans key, fun y z a b => ?_, fun z _ g _ => ?_⟩
  · rw [← dotProduct_sub, ← sub_mulVec]
    refine (abs_form_le small (lip _ _ _ (near a) (near b))).trans ?_
    grw [dist_mul_left, dist_inv_inv, ← mul_assoc, key]
  obtain ⟨A, e⟩ := h
  let c' := c ᵥ* F.M (x * g)
  let v' := F.M (g⁻¹ * z⁻¹) *ᵥ v
  refine ⟨fun k => if k.2 = k.1.rev then ∑ i, ∑ j, c' i * A k.1 i j * v' j else 0, fun u => ?_⟩
  rw [show c ⬝ᵥ F.M (x * (z * (g * P.ι u * g⁻¹))⁻¹) *ᵥ v = c' ⬝ᵥ F.M (P.ι u⁻¹) *ᵥ v' by simp [c', v', dotProduct_mulVec, mul_assoc]]
  simp only [Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, dotProduct, mulVec]
  push_cast
  simp only [e, Finset.sum_range, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [monom, Fin.val_rev, Nat.add_sub_add_right, Units.val_inv_eq_inv_val]; ring

theorem near_of_fits (A : ℕ) : ∃ C > 0, ∃ B : ℕ, ∀ Q : ℝ, 2 ≤ Q → ∀ m ≥ B, ∀ ℓ ∈ Icc Q⁻¹ (1 / 2), ∀ y, CellIn P.ConstW y → (∀ z, ‖y z‖ ≤ 1) →
    (Q⁻¹ ^ C ∈ Ioc 0 (1 / 2) → ∀ u, Z.pos u = 0 → ∃ 𝓕, T.Fits ((Q⁻¹ ^ C)⁻¹ ^ A) (Q⁻¹ ^ (C : ℕ)) 𝓕 ∧ ∀ z, Z.pos z ∈ Ioo 0 ℓ → y (z * u) ∈ 𝓕 z) →
      NearBoundedHeightFlag (Q ^ m) Q⁻¹ (P.onStrip T.w 1 0 ℓ y) := by
  obtain ⟨C, h⟩ := T.near_unit
  refine ⟨C + 1, by simp, (C + 1) * A * 2 + 3 * C, fun Q q m le ℓ l y c n k => ?_⟩
  have one : 1 ≤ Q := by linarith
  have e : Q⁻¹ ∈ Ioc 0 (1 / 2) := ⟨by positivity, by rw [one_div]; gcongr⟩
  have anti {a b : ℕ} (l : a ≤ b) := pow_le_pow_of_le_one e.1.le (inv_le_one_of_one_le₀ one) l
  obtain ⟨y', d, g⟩ := h _ e ℓ l ((Q⁻¹ ^ (C + 1))⁻¹ ^ A) (by simpa [← pow_mul] using one_le_pow₀ one) y (c.mono fun _ => And.right)
    (fun z => by simpa using (n z).trans one) fun u p => by
      obtain ⟨𝓕, ⟨Y, F, cF, ch, norm, near, fit⟩, mem⟩ := k ⟨by positivity, (anti (a := 1) (by simp)).trans (by simpa using e.2)⟩ u p
      exact ⟨Y, F, _, cF.mono fun _ => And.right, (c.mul_right u).mono fun _ h => ⟨P.rat_of_const h.1, h.2⟩, fun z t => P.c.tr_const (c.isIn _ t).1, ch, norm,
        near.trans (anti (by simp)), fun z a b => (fit z (targetProfileOn_ne_zero.2 ⟨a, by linarith [b.1], by linarith [b.2, l.2]⟩) _ (mem z b)).trans (anti (by simp))⟩
  exact ⟨y', d, fun t => ⟨(g t).1, (g t).2.trans (by simpa [← pow_mul, ← pow_add] using pow_le_pow_right₀ one le)⟩⟩

variable [Fact (G.sites ⊆ P.sitesᶜ)] (poly : F.IsPolynomial P.ι)
include poly

theorem unit_marks (fit : T.MarksFit G F.a) : ∃ C : ℕ, ∀ ⦃n : ℕ⦄ ⦃Q ξ ℓ : ℝ⦄ ⦃r : Z → Z⦄ (M : Model G (Box F.D n)) ⦃k : ReadingData⦄, 2 ≤ n → 2 ≤ Q →
    F.IsRounding n r → k.cap ∈ Ioc 0 (n : ℝ) → k.Tame n → k.IsLong n (Q ^ C) → C * (|ξ| + 1) ≤ n → ℓ ∈ Icc Q⁻¹ (1 / 2) →
      NearBoundedHeightFlag (Q ^ C) Q⁻¹ (P.onStrip T.w 1 0 ℓ fun z => (√k.bits)⁻¹ • M.flag (k.var (F.form (r (z * Z.real ξ))))) := by
  obtain ⟨A, fit⟩ := fit
  obtain ⟨C, -, B, near⟩ := T.near_of_fits A
  obtain ⟨C₁, poly⟩ := T.isPolynomial poly (norm_nonneg F.ev)
  obtain ⟨C₂, round⟩ := eventually_rounding F.D ‖F.ev‖
  obtain ⟨C₃, sized⟩ := F.exists_crosses
  obtain ⟨E, def_E⟩ : ∃ E, E = C₁ + 2 * F.D + 2 := ⟨_, rfl⟩
  obtain ⟨m, def_m⟩ : ∃ m, m = B + C * A + E + C₂ + C₃ + C₃ * F.a + F.a := ⟨_, rfl⟩
  refine ⟨m, fun n Q ξ ℓ r M k two q R cap tame long far l => near Q q m (by omega) ℓ l _
    ⟨(R.stepwise.mul_right _).comp fun z => (√k.bits)⁻¹ • M.flag (k.var (F.form z)), fun _ => M.constW_flag _ _⟩ (fun _ => norm_mark_le ..) fun e u pu => ?_⟩
  have far {j : ℕ} {x : ℝ} (a : j ≤ m) (b : x ≤ |ξ| + 1) : j * x ≤ n := by grw [b, a, far]
  have big : m ≤ n := by simpa using far (x := 1) le_rfl (by simp)
  obtain ⟨t, base, long, full⟩ := long.resolve_left cap.1.ne'
  have bits : k.bits = Fintype.card k.ι * t := by simp [ReadingData.bits, ReadingData.cap, base]; field_simp
  have pos : 0 < Fintype.card k.ι * t := by exact_mod_cast (div_pos cap.1 (log_pos one_lt_two)).trans_eq bits
  have le : Fintype.card k.ι * t ≤ E * n := .trans (b := 2 * n) (by exact_mod_cast (bits.ge.trans (Basics.div_log_le cap.1.le)).trans (mul_le_mul_of_nonneg_left cap.2 zero_le_two))
    (by gcongr; omega)
  obtain ⟨p₁, p₂⟩ := CanonicallyOrderedAdd.mul_pos.1 pos
  have := Fintype.card_pos_iff.1 p₁
  have small (s : Box F.D n) l i j : |F.ev i * (k.β l • s.vec) j| ≤ ‖F.ev‖ * 8 ^ n := by
    have a : |k.β l| ≤ 2 ^ n := (tame l).2.trans (by rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le one_le_two (by linarith [n.cast_nonneg (α := ℝ)]))
    have b : |s.vec j| ≤ 4 ^ n := by
      rw [Box.vec, abs_of_nonneg (by positivity)]
      exact (div_le_self (by positivity) (one_le_pow₀ one_le_two)).trans (by exact_mod_cast (s j).val_le)
    grw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul, a, b, ← mul_pow, ← norm_le_pi_norm F.ev i]; norm_num
  refine ⟨_, fit _ e (E * n) t (by nlinarith) (long.trans' (by simpa only [inv_pow, inv_inv, ← pow_mul] using long_le (by omega) two q (by omega)))
    (by nlinarith) _ k.ι M _ ?_ (Nat.lt_two_pow_self.le.trans' (by nlinarith))
      fun s l => poly (by omega) (Nat.mul_le_mul_right _ (by omega)) (u * Z.real ξ)⁻¹ (by simpa [pu] using far (j := 1) (x := |ξ|) (by omega) (by simp)) (small s l),
    fun z mem => ?_⟩
  · simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_fin]
    rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by nlinarith)
  have pz : |Z.pos (z * u * Z.real ξ)| ≤ |ξ| + 1 := by have := l.2; simp only [Z.pos_mul, pu, Z.pos_real]; grind
  have N := R.near (far (by omega) pz)
  have ent := full.le_ent (sized n (by omega) (θ := 1) (by exact_mod_cast far (j := C₃ * F.a) (by omega) pz)
    (by rw [mul_one]; exact_mod_cast far (j := C₃ * F.a) (by omega) pz) N ((mul_one (z * u * Z.real ξ)).symm ▸ N)).sized
  replace ent := ent.trans' (c := (1 - (Q⁻¹ ^ C) ^ A) * k.bits) <| by
    rw [ReadingData.bits, ← mul_div_assoc, sub_mul, one_mul, ← pow_mul, inv_pow, inv_mul_eq_div]
    have := cap.1; gcongr; exacts [by linarith, by omega]
  rw [bits] at ent ⊢
  obtain ⟨ι, B, _, β⟩ := k
  subst base
  refine ⟨fun s l => ⌊β l * (F.form (r (z * u * Z.real ξ)) ⬝ᵥ s.vec)⌋, fun s l => ?_, ent, rfl⟩
  have := round n (by omega) (fun i j => (small s l i j).trans (by gcongr; norm_num)) fun i j => (N i j).2
  rw [mulVec_smul _ _ s.vec, dotProduct_smul, dotProduct_mulVec _ _ s.vec, smul_eq_mul] at this
  rw [← _root_.mul_inv_rev, ← mul_assoc z, ← one_add_one_eq_two (R := ℝ)]
  exact (abs_sub_le ..).trans (add_le_add (by rw [abs_sub_comm]; exact Int.abs_fract.trans_le (Int.fract_lt_one _).le) this)

theorem nearBoundedHeightFlag_unit_strip (fit : T.TestFunctionCompatibility G F.a) : ∃ C : ℕ, ∀ ⦃n : ℕ⦄ ⦃Q ξ ℓ : ℝ⦄ ⦃r : Z → Z⦄ ⦃u : Push⦄ (M : Model G (Box F.D n × u.κ)), 2 ≤ n → 2 ≤ Q →
    F.IsRounding n r → 0 < u.entropy → u.IsLong n (Q ^ C) → C * (|ξ| + 1) ≤ n → ℓ ∈ Icc Q⁻¹ (1 / 2) →
      NearBoundedHeightFlag (Q ^ C) Q⁻¹ (P.onStrip T.w 1 0 ℓ fun z => (√u.bits)⁻¹ • M.neg (u.var (F.dir (r (z⁻¹ * Z.real (ξ + ℓ)))))) := by
  obtain ⟨A, fit⟩ := fit F.D
  obtain ⟨C, -, B, near⟩ := T.near_of_fits A
  obtain ⟨C₁, poly⟩ := T.isPolynomial poly (norm_nonneg F.v)
  obtain ⟨C₂, rounds⟩ := eventually_rounding F.D ‖F.v‖
  obtain ⟨m, def_m⟩ : ∃ m, m = B + C * A + (C₁ + 2) + C₂ + F.a := ⟨_, rfl⟩
  refine ⟨m, fun n Q ξ ℓ r k M two q R pos long far l => near Q q m (by omega) ℓ l _
    ⟨(R.stepwise.mul_right _).inv.comp fun z => (√k.bits)⁻¹ • M.neg (k.var (F.dir z)), fun _ => M.constW_neg _ _⟩ (fun _ => norm_test_le ..) fun e u pu => ?_⟩
  have far {j : ℕ} {x : ℝ} (a : j ≤ m) (b : x ≤ |ξ| + 1) : j * x ≤ n := by grw [b, a, far]
  have big : m ≤ n := by simpa using far (x := 1) le_rfl (by simp)
  have l₀ : 0 < ℓ := l.1.trans_lt' (by positivity)
  have l₁ := l.2
  obtain ⟨ι, _, t, s, rfl, long, le, card, bound⟩ := long
  have bits : (Push.long t s).bits = Fintype.card ι * t := by
    rw [Push.bits, Push.entropy, ← Nat.card_eq_fintype_card]; simp [Push.long, Nat.card_fun]; field_simp
  have pos : 0 < Fintype.card ι * t := by exact_mod_cast (div_pos pos (log_pos one_lt_two)).trans_eq bits
  have := Fintype.card_pos_iff.1 (Nat.pos_of_mul_pos_right pos)
  have small l (k i j : Fin F.D) : |(Pi.single k (2 ^ n * s l) : _ → ℝ) i * F.v j| ≤ ‖F.v‖ * 8 ^ n := by
    rw [Pi.single_apply]; split_ifs
    · grw [abs_mul, abs_mul, bound, abs_pow, ← mul_pow, ← norm_le_pi_norm F.v j, mul_comm]; norm_num
    · rw [zero_mul, abs_zero]; positivity
  refine ⟨_, fit _ e ((C₁ + 2) * n) t (by nlinarith) (long.trans' (by simpa only [inv_pow, inv_inv, ← pow_mul] using long_le (by omega) two q (by omega)))
    (4 ^ n) ⟨2 * n, ⟨by omega, by nlinarith⟩, by simp [pow_mul]⟩ ι M _ (Nat.lt_two_pow_self.le.trans' (by nlinarith))
      fun l j => poly (by omega) (Nat.mul_le_mul_right _ (by omega)) (Z.real (ξ + ℓ) * u⁻¹)
        (by simpa [pu] using far (j := 1) (x := |ξ + ℓ|) (by omega) (by grind)) (small l j),
    fun z mem => ⟨fun x j => _root_.round (2 ^ n * ((∑ l, (x l : ℕ) * s l) * F.dir (r ((z * u)⁻¹ * Z.real (ξ + ℓ))) j)), fun x j => ?_, by rw [bits]; rfl⟩⟩
  have pz : |Z.pos ((z * u)⁻¹ * Z.real (ξ + ℓ))| ≤ |ξ| + 1 := by simp only [Z.pos_mul, Z.pos_inv, pu, Z.pos_real]; grind
  have N := R.near (far (by omega) pz)
  have sum : |∑ l, (x l : ℕ) * s l| ≤ 16 ^ n := by
    have a l : ((x l : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast (x l).2.le.trans (Nat.pow_le_pow_right two_pos le)
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (2 ^ n * 4 ^ n) fun l _ => by grw [abs_mul, Nat.abs_cast, a, bound]).trans ?_)
    grw [nsmul_eq_mul, Finset.card_univ, card.trans Nat.lt_two_pow_self.le]; norm_num [← mul_pow]
  have := rounds n (by omega) (c := Pi.single j (2 ^ n * ∑ l, (x l : ℕ) * s l)) (v := F.v) (fun i k => by
    rw [Pi.single_apply]; split_ifs
    · grw [abs_mul, abs_mul, sum, abs_pow, ← mul_pow, ← norm_le_pi_norm F.v k, mul_comm]; norm_num
    · rw [zero_mul, abs_zero]; positivity) fun i j => (N i j).1
  rw [mul_assoc (Z.real _), ← _root_.mul_inv_rev, Z.real_comm]
  simp only [single_dotProduct] at this ⊢
  refine (abs_sub_le ..).trans ((add_le_add ((abs_sub_comm ..).trans_le (abs_sub_round _)) (this.trans_eq' ?_)).trans (by norm_num))
  congr 2
  · exact mul_assoc ..
  · rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem longBoundedAssumption_of_marksFit_of_testsFit (marks : T.MarksFit G F.a) (tests : T.TestFunctionCompatibility G F.a) : LongBoundedAssumption P G F := by
  have w : 0 < T.w := by have := T.le_w; omega
  obtain ⟨C, marks⟩ := T.unit_marks poly marks
  obtain ⟨D, tests⟩ := T.nearBoundedHeightFlag_unit_strip poly tests
  obtain ⟨A, thick⟩ := P.nearBoundedHeightFlag_thick w
  obtain ⟨B, turn⟩ := P.isTest_transpose w
  obtain ⟨E, def_E⟩ : ∃ E, E = A + B + 1 := ⟨_, rfl⟩
  obtain ⟨m, def_m⟩ : ∃ m, m = E * C + E * D + E + C + 2 * D + 3 := ⟨_, rfl⟩
  refine ⟨m, fun n Q r two q R => ?_⟩
  have one : 1 ≤ Q := by linarith
  have e : Q⁻¹ ∈ Ioc 0 (1 / 2) := ⟨by positivity, by rw [one_div]; gcongr⟩
  have mono {a b : ℕ} (l : a ≤ b) := pow_le_pow_right₀ one l
  have le : Q ≤ Q ^ E := le_self_pow₀ one (by omega)
  have anti {a : ℕ} (l : a ≤ E) : (Q ^ E)⁻¹ ≤ Q⁻¹ ^ a := by rw [inv_pow]; exact inv_anti₀ (by positivity) (mono l)
  have large {j : ℕ} {t : ℝ} (a : j + 3 ≤ m) (b : Q ^ m * log n ≤ t) : j * Q * 2 ≤ t := by
    have : (j : ℝ) ≤ Q ^ j := (pow_le_pow_left₀ zero_le_two q j).trans' (by exact_mod_cast Nat.lt_two_pow_self.le)
    have l : 1 / 2 ≤ log n := (log_le_log two_pos (by exact_mod_cast two)).trans' (by linarith [log_two_gt_d9])
    calc _ = j * Q * 2 ^ 2 * (1 / 2) := by ring
      _ ≤ Q ^ j * Q * Q ^ 2 * log n := by gcongr
      _ ≤ _ := by grw [← pow_succ, ← pow_add, mono a, b]
  refine ⟨fun M k cap tame long w h ξ ℓ b => ?_, fun u M ξ pos ⟨ι, _, t, s, eq, long, short, rest⟩ far w h ℓ width thin l => ?_⟩
  · obtain ⟨t, base, long, full⟩ := long.resolve_left cap.1.ne'
    have short : t ≤ (2 * n : ℝ) := by
      have : (1 : ℝ) ≤ Fintype.card k.ι := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun e => cap.1.ne' (by simp [ReadingData.cap, e]))
      have c := cap.2
      grw [ReadingData.cap, ← this, base] at c; push_cast at c; grw [log_pow, ← log_two_gt_d9.le] at c; linarith [t.cast_nonneg (α := ℝ)]
    obtain ⟨y, d, g⟩ := marks (Q := Q ^ E) (ξ := ξ) M two (q.trans le) R cap tame (.inr ⟨t, base, by grw [← pow_mul, mono (b := m) (by omega), long],
      fun x c a y => (full x c a y).trans (by have := cap.1; grw [← pow_mul, mono (a := E * C) (b := m) (by omega)])⟩)
      (by grw [add_one_le_exp, b.pos]; linarith [large (j := C) (by omega) long]) ⟨b.length.1.trans' (by gcongr), b.length.2⟩
    have p := e.1.trans_le b.thick.1
    obtain ⟨y, d, g⟩ := thick _ e ℓ b.length _ (one_le_pow₀ (one.trans le)) ξ _
      ⟨R.stepwise.comp fun z => (√k.bits)⁻¹ • M.flag (k.var (F.form z)), fun _ => M.constW_flag _ _⟩ (fun _ => (norm_mark_le ..).trans (by simpa))
      ⟨y, d.trans (anti (by omega)), g⟩ h p w (by linarith [b.width.1])
    refine ⟨y, d, fun t => ⟨(g t).1, (g t).2.trans ?_⟩⟩
    grw [b.thick.2, (exp_le_exp.2 (le_abs_self ξ)).trans b.pos, ← mono (a := E * C + A + 2) (b := m) (by omega), inv_inv]; exact le_of_eq (by ring)
  · have a : 2 * D * |ξ| ≤ n := far.trans' (by gcongr; exact_mod_cast (by omega : 2 * D ≤ m))
    obtain ⟨y, d, g⟩ := tests (Q := Q ^ E) (ξ := ξ) M two (q.trans le) R pos ⟨ι, _, t, s, eq, by grw [← pow_mul, mono (b := m) (by omega), long], short, rest⟩
      (by have := large (j := D) (by omega) long; grw [← q, short] at this; linarith [D.cast_nonneg (α := ℝ)]) ⟨l.1.trans' (by gcongr), l.2⟩
    refine turn _ e ℓ l _ (one_le_pow₀ (one.trans le)) ξ _ ⟨R.stepwise.comp fun z => (√u.bits)⁻¹ • M.neg (u.var (F.dir z)), fun _ => M.constW_neg _ _⟩
      (fun _ => (norm_test_le ..).trans (by simpa)) ⟨y, d.trans (anti (by omega)), g⟩ h thin.1 w (width.1.trans' ?_)
    grw [thin.2, inv_inv, ← pow_mul, ← pow_add]; exact mul_inv_le_one_of_le₀ (mono (by omega)) (by positivity)

end Target
end FiniteCoverTheory.Cost
