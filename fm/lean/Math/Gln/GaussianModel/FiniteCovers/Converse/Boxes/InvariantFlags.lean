import Gln.GaussianModel.FiniteCovers.Converse.Boxes.Defs

noncomputable section
namespace FiniteCoverTheory.Converse.Boxes
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Set Filter Topology Real Entropy

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Scene L Z} {K : Coords S.T.galois S.T.InClass}
  (P : Push S.T.galois S.T.InClass K.m K.adic K.real)

structure Good (S : Scene L Z) (n : ℕ) (y : L.SubspaceFlag) : Prop where
  const : y.In S.ConstW
  norm : ‖y‖ ≤ n ^ 3
  moment : y.MomentLE ((n ^ 3) ^ 4)

theorem Good.hasSmallHeightModerateMoment_of_good {n y} (h : Good S n y) : HasSmallHeightModerateMoment n y := ⟨by simp [height_eq_zero.2 (neutral_of_const S h.const)], h.moment⟩

variable (S) in
theorem eventually_good (a : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ {y : L.SubspaceFlag}, y.In S.ConstW → ‖y‖ ≤ (a * n : ℕ) ^ 2 → y.MomentLE ((a * n : ℕ) ^ 10) →
    Good S n (scaled n y) := by
  filter_upwards [eventually_cast (a ^ 2), eventually_cast (a ^ 10), eventually_cast 1] with n u v one y c l m
  refine ⟨const_scaled S c n, ?_, (momentLE_scaled m n).mono ?_⟩
  · grw [scaled, Flag.norm_smul _ (by positivity), l, Nat.cast_mul, mul_pow, u, inv_le_one_of_one_le₀ (one_le_sqrt.2 one)]; linarith
  · grw [Nat.cast_mul, mul_pow, v, div_le_self (by positivity) (one_le_pow₀ one), ← pow_succ', ← pow_mul]; exact pow_le_pow_right₀ one (by norm_num)

def Moves (A Λ₀ : ℝ) (z : Z) {N : ℕ} (k : Point K.s N → ℕ) : Prop :=
  ∃ e, ∃ Λ ≥ 0, LiesAlong k (P.adic (S.T.galois z)) e Λ ∧ ‖e‖ ≤ A ∧ (Λ + 1) * ‖e‖ ≤ A * 2 ^ N ∧ (e = P.real z ∨ e = 0 ∧ Λ ≤ Λ₀)

theorem exists_mild (a c : ℝ) : ∃ A, ∀ᶠ n : ℕ in atTop, ∀ x > 0, x ≤ a * exp (c * √n) → logb 2 x + 5 ≤ A * √n := by
  refine ⟨c / log 2 + 1, (tendsto_root.eventually_ge_atTop (logb 2 a + 5)).mono fun n h x p l => ?_⟩
  grw [logb_le_logb_of_le one_lt_two p l, logb_mul (left_ne_zero_of_mul (p.trans_le l).ne') (exp_ne_zero _), logb.eq_1 _ (exp _), log_exp, mul_div_right_comm]
  linarith

theorem exists_given_le (A : ℝ) {u c : ℝ} (one : 1 ≤ u) (pos : 0 ≤ c) : ∃ A', ∀ᶠ n : ℕ in atTop, ∀ {N g h : ℕ} {k : Point K.s N → ℕ} {Λ₀ z a b b₀} {f : ℤ},
    Moves P A Λ₀ z k → g * (a ⬝ᵥ P.adic (S.T.galois z)) = f → g * (b₀ ⬝ᵥ P.real z) = f → ‖b - b₀‖ ≤ (2 ^ N)⁻¹ →
      Λ₀ * |(f : ℝ)| ≤ u * exp (c * √n) * 2 ^ (N - h) → g * (‖b₀‖ + 1) ≤ u * exp (c * √n) * 2 ^ (N - h) →
        given (fun v => lead h ((g : ZMod (2 ^ N)) * number a b v)) k ≤ A' * √n := by
  obtain ⟨A', mild⟩ := exists_mild ((3 + (K.s + 1) * A) * u) c
  refine ⟨(K.s + 1) * A', mild.mono fun n mild N g h k Λ₀ z a b b₀ f ⟨e, Λ, p, along, size, wraps, cases⟩ int real near l l' => ?_⟩
  have E₁ : 1 ≤ u * exp (c * √n) := one_le_mul_of_one_le_of_one_le one (one_le_exp (by positivity))
  have A₀ := (_root_.norm_nonneg _).trans size
  rw [mul_assoc] at mild
  generalize u * exp (c * √n) = E at *
  have sA := mul_nonneg K.s.cast_nonneg A₀
  grw [along.given_le (A := (3 + (K.s + 1) * A) * E) int (by nlinarith) (wraps.trans (by gcongr; nlinarith)), mild _ (by positivity) le_rfl, mul_assoc]
  have x : ‖b‖ ≤ ‖b₀‖ + 1 := by grw [norm_le_insert' b b₀, near, inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)]
  have y : (g : ℝ) ≤ E * 2 ^ (N - h) := le_trans (le_mul_of_one_le_right g.cast_nonneg (by simp)) l'
  have : Λ * |f - g * (b ⬝ᵥ e)| ≤ (1 + K.s * A) * (E * 2 ^ (N - h)) := by
    obtain rfl | ⟨rfl, le⟩ := cases
    · have : Λ * ‖P.real z‖ * (2 ^ N)⁻¹ ≤ A := (mul_inv_le_iff₀ (by positivity)).2 (by linarith [_root_.norm_nonneg (P.real z)])
      grw [← real, ← mul_sub, ← sub_dotProduct, abs_mul, Nat.abs_cast, abs_dot_le, norm_sub_rev, near, ← y, ← this]
      linarith [g.cast_nonneg (α := ℝ)]
    · grw [← sA, le]; simpa using l
  grw [this, x, size, mul_add (g : ℝ), ← mul_assoc (g : ℝ), l', y]; linarith

theorem exists_norm_le : ∃ A ≥ 0, ∀ z, Z.pos z ≤ 1 → ‖P.real z‖ ≤ A := by
  obtain ⟨A, h⟩ := Z.isCompact_ker.exists_bound_of_continuousOn P.real.continuous.continuousOn
  have := (_root_.norm_nonneg _).trans (h 1 (by simp))
  refine ⟨exp (P.w * 1 / 2) * A, by positivity, fun z l => ?_⟩
  grw [← inv_mul_cancel_right z (Z.real (Z.pos z)), P.weight, _root_.norm_smul, h _ (by simp), norm_of_nonneg (exp_pos _).le, l]

structure IsClass (O : Set Z) : Prop where
  isOpen : IsOpen O
  nonempty : O.Nonempty
  flow (z t) : z * Z.real t ∈ O ↔ z ∈ O

theorem IsClass.exists_mem {O : Set Z} (h : IsClass O) (t) : ∃ z ∈ O, Z.pos z = t :=
  h.nonempty.elim fun z m => ⟨_, (h.flow z (t - Z.pos z)).2 m, by simp⟩

theorem isClass_cong (σ) : IsClass {z | Cong 1 (P.adic (S.T.galois z)) (P.adic σ)} :=
  ⟨(isClopen_cong ..).2.preimage (P.adic.continuous.comp S.T.galois.continuous), (S.T.surjective σ).imp fun _ e _ => by rw [e], by simp [Packets.galois_real]⟩

namespace CoverModelData
variable (X : CoverModelData K) (Λ₀ : ℕ → ℝ)

theorem abs_le (ζ) {a : ℝ} (p : 0 ≤ a) (l : Z.pos ζ ≤ a) : |K.real ζ ⬝ᵥ P.real 1| ≤ K.s * X.C * ‖P.real 1‖ * exp (K.m * a) := by
  have := X.nonneg
  grw [abs_dot_le, X.size, max_le l p]; linarith

structure Turns (ε : ℝ) (R R' : ℕ → L.SubspaceFlag) : Prop where
  good : ∀ᶠ n in atTop, Good S n (R n)
  good' : ∀ᶠ n in atTop, Good S n (R' n)
  out : ∃ P A O, IsClass O ∧ ∀ᶠ n in atTop, ∀ z ∈ O, Z.pos z ≤ 1 → ∃ k, Moves (K := K) P A (Λ₀ n) z k ∧ d2 (R n + scaled n ((X.M n).neg k)) (R' n) ≤ ε

def IsPushInvariant (Q : ℕ × Z → L.SubspaceFlag) : Prop :=
  ∃ B, ∀ ε > 0, ∀ R R', X.Turns Λ₀ ε R R' → Small (most 0) fun x => pair (Q x) (R x.1) - pair (Q x) (R' x.1) - ε * B

variable {X Λ₀} {Q : ℕ × Z → L.SubspaceFlag}

theorem tendsto_bits (m : ℕ) : Tendsto (fun n => (4 * m + 1) * n) atTop atTop := tendsto_id.const_mul_atTop' (by simp)

theorem IsPushInvariant.small (h : X.IsPushInvariant Λ₀ Q) (ι : Type) [Fintype ι] {α : ℕ → Type} {k₀ : ∀ n, K.Ω n → α n}
    (k : ∀ ε > 0, ∃ (R : ℕ → L.SubspaceFlag) (R' : ℕ → ι → L.SubspaceFlag), (∀ᶠ n in atTop, IsDigitRamp (X.M n) (k₀ n) (R n) (R' n)) ∧ ∀ i, ∃ P A O, IsClass O ∧
      ∀ᶠ n : ℕ in atTop, ∀ z ∈ O, Z.pos z ≤ 1 → ∃ k, Moves (K := K) P A (Λ₀ n) z k ∧ d2 (R n + (X.M n).neg k) (R' n i) ≤ ε * √n) :
    Small (most 0) fun x => pair (Q x) (scaled x.1 ((X.M x.1).neg (k₀ x.1)) + scaled x.1 ((X.M x.1).total 1)) := by
  obtain ⟨B, h⟩ := h
  refine .of_forall (e := fun ε => ∑ _ : ι, (ε + ε * B)) fun ε p => ?_
  obtain ⟨R, R', r, k⟩ := k ε p.1
  have g := r.and (eventually_good S (4 * K.m + 1))
  filter_upwards [tendsto_mostly.eventually r, eventually_all.2 fun i => h ε p.1 (fun n => scaled n (R n)) (fun n => scaled n (R' n i))
    ⟨g.mono fun _ ⟨r, g⟩ => g r.inside.const r.norm_le r.moment, g.mono fun _ ⟨r, g⟩ => g (r.inside' i).const (r.norm_le' i) (r.moment' i), by
      obtain ⟨P, A, O, c, k⟩ := k i
      refine ⟨P, A, O, c, k.mono fun n k z a b => (k z a b).imp fun _ => And.imp_right fun l => ?_⟩
      grw [← scaled_add, d2_scaled, l, mul_left_comm]; exact mul_le_of_le_one_right p.1.le inv_mul_le_one⟩ ε p.1] with x r l
  grw [← scaled_add, Model.neg_add_total, pair_scaled_right, r.pair_le, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by simpa only [mul_sub, pair_scaled_right] using sub_le_iff_le_add.1 (l i)

theorem IsPushInvariant.adic (h : X.IsPushInvariant Λ₀ Q) :
    Small (most 0) fun x => pair (Q x) (scaled x.1 ((X.M x.1).neg Prod.fst) + scaled x.1 ((X.M x.1).total 1)) := by
  obtain ⟨R, k⟩ := (((tendsto_bits K.m).eventually (exists_twoAdic_digitRamp K.s S.G)).mono fun n h => h (X.M n)).choice
  obtain ⟨R', k⟩ := k.choice
  refine h.small _ (k₀ := fun _ => Prod.fst) fun ε p => ⟨R, R', k.mono fun _ => And.left, fun i => ?_⟩
  obtain ⟨P, σ, e⟩ := K.adic_push i
  obtain ⟨A, A₀, l⟩ := exists_norm_le P
  refine ⟨P, 2 * A, _, isClass_cong P σ, k.mono fun n k z m pos => ?_⟩
  obtain ⟨k, a, b⟩ := k.2 i _ (P.real z) (e ▸ m)
  refine ⟨k, ⟨_, _, by positivity, a, by linarith [l z pos], ?_, .inl rfl⟩, b.trans (by positivity)⟩
  grw [l z pos]; nlinarith [one_le_pow₀ (n := (4 * K.m + 1) * n) (one_le_two (α := ℝ))]

theorem IsPushInvariant.real {lo : ℕ} (h : X.IsPushInvariant (fun n => 2 ^ (lo * n)) Q) (le : lo ≤ 4 * K.m + 1) :
    Small (most 0) fun x => pair (Q x) (scaled x.1 ((X.M x.1).neg (lowPart (lo * x.1))) + scaled x.1 ((X.M x.1).total 1)) := by
  refine h.small (Fin K.s ⊕ Fin K.s) (k₀ := fun n => lowPart (lo * n)) fun ε p => ?_
  obtain ⟨η, q, k⟩ := exists_real_digitRamp K.s S.G (ε := ε / √(4 * K.m + 1)) (by positivity)
  obtain ⟨R, k⟩ := (((tendsto_bits K.m).eventually k).mono fun n h => h (X.M n) (lo * n) (by gcongr)).choice
  obtain ⟨R', k⟩ := k.choice
  refine ⟨R, R', k.mono fun _ => And.left, Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩⟩
  · obtain ⟨P, σ, e⟩ := K.adic_push i
    exact ⟨P, 0, _, isClass_cong P σ, k.mono fun n k z m _ => (k.2.1 i _ (e ▸ m)).imp fun _ h =>
      ⟨⟨_, _, by positivity, h.1, by simp⟩, h.2.trans (by positivity)⟩⟩
  obtain ⟨P, y, e⟩ := K.real_push i
  obtain ⟨A, A₀, l⟩ := exists_norm_le P
  let t (z) := exp (P.w * (Z.pos z - Z.pos y) / 2)
  refine ⟨P, 2 * (1 + η) + 2 * A, {z | ‖(t z)⁻¹ • P.real z - Pi.single i 1‖ < η}, ⟨isOpen_lt (by simp only [t, ← exp_neg]; fun_prop) continuous_const,
    ⟨y, by simpa [t, e]⟩, fun z u => ?_⟩, k.mono fun n k z m pos => ?_⟩
  · simp only [mem_ofPred_eq, t, P.weight, _root_.smul_smul, ← exp_neg, ← exp_add, Z.pos_mul, Z.pos_real]; ring_nf
  have T : 0 < t z := exp_pos _
  obtain ⟨k, a, b⟩ := k.2.2 i (P.adic (S.T.galois z)) _ _ T (le_of_lt m)
  refine ⟨k, ⟨_, _, by positivity, a, by linarith [l z pos], ?_, .inl rfl⟩, b.trans_eq (by push_cast; rw [sqrt_mul (by positivity)]; field_simp)⟩
  have u := (norm_le_insert' _ (Pi.single i 1)).trans (add_le_add le_rfl (le_of_lt m))
  rw [_root_.norm_smul, norm_of_nonneg (by positivity), Pi.norm_single, norm_one] at u
  grw [← u, ← l z pos, div_eq_mul_inv]; nlinarith [one_le_pow₀ (n := (4 * K.m + 1) * n) (one_le_two (α := ℝ)), _root_.norm_nonneg (P.real z)]

end CoverModelData
end FiniteCoverTheory.Converse.Boxes
