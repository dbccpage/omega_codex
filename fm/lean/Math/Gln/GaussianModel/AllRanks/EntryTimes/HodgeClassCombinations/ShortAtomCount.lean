import Gln.GaussianModel.AllRanks.EntryTimes.InitialPart
import Gln.GaussianModel.AllRanks.Ample.Balls

noncomputable section

namespace Grand.Entry

open Real Finset Filter Matrix Tube
open scoped SchwartzMap

variable (n : ℕ) (N : Window)

theorem exists_reduced_frame : ∃ C ≥ (1 : ℝ), ∀ B : AtomicBall n N, ∃ j, ∃ (f : FramedBall n N j) (l : Fin j → ℝ), f.ball = B ∧ (∀ i, 0 < l i) ∧
    (∀ i, f.Q i i = l i ^ 2) ∧ ∀ (t i) {X}, 0 ≤ X → quad f.Q (pt t) ≤ X ^ 2 → |(t i : ℝ)| * l i ≤ C * X := by
  choose C C1 H using exists_reduced
  obtain ⟨K, hK⟩ := ((Set.finite_Iic n).image C).bddAbove
  have K1 := (C1 n).trans (hK ⟨n, le_refl n, rfl⟩)
  refine ⟨K, K1, fun B => ?_⟩
  obtain ⟨j, f, e⟩ := B.exists_frame
  obtain ⟨γ, h⟩ := H j f.Q f.Q_posDef
  rw [← f.Q_turn] at h
  have p (i) := (f.turn γ).Q_posDef.diag_pos (i := i)
  refine ⟨j, f.turn γ, _, by simpa, fun i => sqrt_pos.2 (p i), fun i => (sq_sqrt (p i).le).symm, fun t i X hX l => le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow, sq_abs, sq_sqrt (p i).le, mul_comm, mul_pow]
  exact (h (pt t) i).trans (mul_le_mul ((hK ⟨j, f.rank_le, rfl⟩).trans (le_self_pow₀ K1 two_ne_zero)) l (quad_nonneg (BallForms.Q_posDef _).posSemidef _) (sq_nonneg K))

theorem exists_card_le : ∃ K > 0, ∀ {c : Chain n} (A : Atoms c N) {t s L X : ℝ} {S : Finset A}, t ∈ c.times N.mod → 1 ≤ s → 1 ≤ L → L ≤ X →
    (c.ball N t).Spaced s → ¬(c.ball N t).Spans (L ^ 2) → (∀ a ∈ S, (a ≠ 0 → A.time a ≤ t) ∧ ‖(A.addr a).1‖ ≤ X) → #S ≤ (K * s * X) ^ n / L := by
  classical
  obtain ⟨C, C1, H⟩ := exists_reduced_frame n N
  have d1 := Ample.Inner.one_le_den N
  have s1 := Ample.Inner.one_le_size N
  refine ⟨5 * (C * N.den) * N.size, by positivity, fun {c} A t s L X S ht hs hL LX spaced spans mem => ?_⟩
  obtain ⟨j, f, l, hf, l0, hl, red⟩ := H (c.ball N t)
  obtain ⟨e, -, surj, addr, quad⟩ := A.exists_embedding ht hf
  have X1 := hL.trans LX
  let m (i) := ⌊C * (2 * N.den * X) / l i⌋₊
  have sub : S ⊆ ((Fintype.piFinset fun i => Icc (-m i : ℤ) (m i)) ×ˢ univ).image e := fun a h => by
    obtain ⟨a, rfl⟩ := (surj a).2 fun _ => (mem a h).1
    refine mem_image_of_mem _ (mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 ?_), mem_univ _⟩)
    rw [Int.natCast_floor_eq_floor (div_nonneg (by positivity) (l0 i).le), Int.le_floor, Int.cast_abs, le_div_iff₀ (l0 i)]
    refine red _ i (by positivity) ?_
    grw [Ample.Inner.Q_le_gram, ← Ample.Inner.den_mul_len, Ample.Inner.len, ← quad, ← addr, A.quad_le_one (mem _ h).1, (mem _ h).2, one_le_pow₀ (n := 2) X1]
    linarith [sq_nonneg (N.den * X)]
  have one {i r} (r1 : 1 ≤ r) (rX : r ≤ X) (h : r / s ≤ l i) : (2 * m i + 1 : ℝ) ≤ 5 * (C * N.den) * s * X / r := by
    have : 1 ≤ C * N.den * s * X / r := by grw [← C1, ← d1, ← hs, ← rX]; simp [(one_pos.trans_le r1).ne']
    grw [Nat.floor_le (div_nonneg (by positivity) (l0 i).le), ← h, div_div_eq_mul_div]
    linear_combination this
  have all (i) := one (i := i) le_rfl X1 <| (div_le_iff₀' (by positivity)).2 <| le_of_sq_le_sq (by
    have := spaced j f hf (Pi.single i 1) (by simp)
    rw [pt_single, quad_single, hl] at this
    grw [mul_pow, one_pow, ← le_self_pow₀ hs two_ne_zero, ← this]) (mul_nonneg (by positivity) (l0 i).le)
  have prod : ∏ i, (2 * m i + 1 : ℝ) ≤ (5 * (C * N.den) * s * X) ^ n / L := by
    obtain lt | rfl := f.rank_le.lt_or_eq
    · have : L ≤ 5 * (C * N.den) * s * X := by grw [← C1.le, ← d1, ← hs]; linarith
      calc _ ≤ ∏ _i : Fin j, 5 * (C * N.den) * s * X / 1 := by gcongr with i; exact all i
        _ ≤ _ := by grw [Fin.prod_const, div_one, le_div_iff₀ (by positivity), this, ← pow_succ, pow_le_pow_right₀ (hL.trans this) lt]
    obtain ⟨i, h⟩ : ∃ i, L < l i := by
      contrapose! spans
      exact ⟨f, hf, 1, by simp, fun i => by rw [← mulVec_single_one, one_mulVec, pt_single, quad_single, hl]; exact pow_le_pow_left₀ (l0 i).le (spans i) 2⟩
    calc _ ≤ ∏ k, 5 * (C * N.den) * s * X / if k = i then L else 1 := by
          gcongr with k
          split_ifs with e
          exacts [e ▸ one hL LX ((div_le_self (by positivity) hs).trans h.le), all k]
      _ = _ := by simp
  have tors : Fintype.card f.tors ≤ N.size ^ n := (Fintype.card_subtype_le _).trans (by simp)
  grw [card_le_card sub, card_image_le, card_product, card_univ, tors, Fintype.card_piFinset]
  simp only [Int.card_Icc, show ∀ k : ℕ, (k + 1 - -k : ℤ).toNat = 2 * k + 1 by omega]
  push_cast
  grw [prod]
  exact le_of_eq (by simp only [mul_pow]; ring)

theorem exists_le_card : ∃ K > 0, ∀ {c : Chain n} (A : Atoms c N) {t s L X : ℝ}, t ∈ c.times N.mod → 1 ≤ s → 0 < L → 0 < X → spread c t ≤ 1 →
    (c.ball N t).Spans s → ¬(c.ball N t).Spaced (L ^ 2) →
    ∃ S : Finset A, (∀ a ∈ S, (a ≠ 0 → A.time a ≤ t + X * c.z) ∧ ‖(A.addr a).1‖ ≤ X) ∧ (X / (K * s)) ^ n * L ≤ #S := by
  classical
  obtain ⟨C, C1, H⟩ := exists_reduced_frame n N
  refine ⟨2 * (n + 1) * C, by positivity, fun {c} A t s L X ht hs hL hX sp spans spaced => ?_⟩
  obtain ⟨j, f, l, hf, l0, hl, red⟩ := H (c.ball N t)
  obtain ⟨e, inj, pr, addr, quad⟩ := A.exists_embedding ht hf
  rw [spread, ← q'_ball c N, sqrt_le_one] at sp
  rw [← hf] at spans spaced sp
  obtain rfl : j = n := spans.rank_eq
  have short {t : Fin j → ℤ} {i X} (ne : t i ≠ 0) (hX : 0 ≤ X) (h : Tube.quad f.Q (pt t) ≤ X ^ 2) : l i ≤ C * X :=
    (le_mul_of_one_le_left (l0 i).le (mod_cast Int.one_le_abs ne)).trans (red t i hX h)
  let m (i) := ⌊X / (2 * (j + 1)) / l i⌋₊
  refine ⟨(Fintype.piFinset fun i => Icc (0 : ℤ) (m i)).image fun t => e (t, 0), forall_mem_image.2 fun v mem => ?_, ?_⟩
  · have : ∑ i, f.Q i i * pt v i ^ 2 ≤ (j + 1) * (X / (2 * (j + 1))) ^ 2 := (sum_le_card_nsmul _ _ ((X / (2 * (j + 1))) ^ 2) fun i _ => by
      obtain ⟨a, b⟩ := mem_Icc.1 (Fintype.mem_piFinset.1 mem i)
      have := l0 i
      grw [hl, ← mul_pow, pt_apply, b, Int.cast_natCast, Nat.floor_le (by positivity), mul_div_cancel₀ _ this.ne']).trans (by simp; gcongr; simp)
    have len : A.quad t (e (v, 0)) + ‖(A.addr (e (v, 0))).1‖ ^ 2 ≤ X ^ 2 := by
      grw [quad, addr, ← Ample.Inner.len, Ample.Inner.len_le, Ample.Inner.quad_gram_eq, length_le_form f.g f.q_nonneg f.q'_nonneg zero_le_one fun ξ =>
        (Ample.Inner.quad_le_trace f.q'_nonneg ξ).trans (mul_le_mul_of_nonneg_right sp (dot_nonneg ξ)), ← BallForms.Q, quad_le_diag f.Q_posDef.posSemidef, this,
        Fintype.card_fin]
      field_simp
      linarith [j.cast_nonneg (α := ℝ)]
    refine ⟨fun ne => ?_, le_of_sq_le_sq (by linarith [A.quad_nonneg t (e (v, 0))]) hX.le⟩
    obtain s | p := z_cases c
    · simpa [s] using (pr _).1 ⟨_, rfl⟩ s ne
    rw [A.quad_eq p ne] at len
    rw [← sub_le_iff_le_add', ← div_le_iff₀ p]
    linarith [add_one_le_exp ((A.time (e (v, 0)) - t) / c.z), le_of_sq_le_sq (le_of_add_le_of_nonneg_left len (sq_nonneg _)) hX.le]
  obtain ⟨v, ne, h⟩ : ∃ v ≠ 0, L ^ 2 * Tube.quad f.Q (pt v) < 1 := by simpa [AtomicBall.spaced_ball, Spaced] using spaced
  obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨B, det, cols⟩ := AtomicBall.spans_ball.1 spans
  rw [card_image_of_injective _ fun _ _ h => congrArg Prod.fst (inj h), Fintype.card_piFinset]
  calc _ = ∏ k, X / (2 * (j + 1)) / (C * (s / if k = i then L else 1)) := by simp [prod_mul_distrib, div_pow, mul_pow]; field_simp
    _ ≤ ∏ k, (m k + 1 : ℝ) := ?_
    _ = _ := by simp
  gcongr with k
  refine (div_le_div_of_nonneg_left (by positivity) (l0 k) ?_).trans (Nat.lt_floor_add_one _).le
  split_ifs with e
  · exact e ▸ short ne (by positivity) (by grw [← hs, div_pow, le_div_iff₀' (by positivity), h, one_pow])
  · obtain ⟨k', ne⟩ := not_forall.1 (mt (det_eq_zero_of_row_eq_zero k) det)
    exact short (t := B.col k') ne (by positivity) ((cols k').trans (by simpa using le_self_pow₀ hs two_ne_zero))

variable {n N} in
def Atoms.theta {c : Chain n} (A : Atoms c N) (φ : Test (Fin n) ℝ) (t : ℝ) : ℝ := ∑' a, φ (N.point (A.addr a)) * A.jump t a

variable {n} (ψ : 𝓢(Euc (Fin n), ℝ)) {b ρ : ℝ}

def average (b ρ : ℝ) : Test (Fin n) ℝ := (b / ρ ^ n) • Test.cell (stretch ρ ψ) 0 (N.den : ℚ)⁻¹

theorem average_point (hρ : 0 < ρ) (x : N.Point n) : average N ψ b ρ (N.point x) = b / ρ ^ n * ψ (ρ⁻¹ • x.1) := by
  classical simp [average, Test.cell_apply, NeZero.ne, Window.point, (N.inCell_lift x.2).mem, stretch_apply hρ.ne']

theorem eventually_theta_le (hb : 0 ≤ b) : ∀ᶠ D : ℕ in atTop, ∀ {c : Chain n} (A : Atoms c N) {t s ρ : ℝ}, t ∈ c.times N.mod → 2 ≤ s → s ^ D ≤ ρ →
    (c.ball N t).Spaced s → ¬(c.ball N t).Spans ((s ^ D) ^ 2) → A.theta (average N ψ b ρ) t ≤ 2⁻¹ := by
  classical
  obtain ⟨K, hK, H⟩ := exists_card_le n N
  have := Schwartz.size_nonneg (n + 2) ψ
  filter_upwards [eventually_le_pow fun s => 4 * b * Schwartz.size (n + 2) ψ * (K * s) ^ n] with D pow c A t s ρ ht hs l spaced spans
  have L1 : 1 ≤ s ^ D := one_le_pow₀ (by linarith)
  have hρ : 0 < ρ := by linarith
  refine tsum_le_of_sum_le' (by simp) fun S => ?_
  have sum := sum_le_of_card_le (s := {a ∈ S | a ≠ 0 → A.time a ≤ t}) (l := fun a => ‖ρ⁻¹ • (A.addr a).1‖) (d := n) (A := (K * s) ^ n * ρ ^ n / s ^ D)
    (fun _ _ => norm_nonneg _) fun r hr => (H A (X := ρ * r) ht (by linarith) L1 (by nlinarith) spaced spans
      (by simp +contextual [norm_smul, abs_of_pos hρ, inv_mul_le_iff₀ hρ])).trans_eq (by simp only [mul_pow]; ring)
  calc _ ≤ b / ρ ^ n * Schwartz.size (n + 2) ψ * ∑ a ∈ S with a ≠ 0 → A.time a ≤ t, ((1 + ‖ρ⁻¹ • (A.addr a).1‖) ^ (n + 2))⁻¹ := by
        rw [mul_sum, sum_filter]
        refine sum_le_sum fun a _ => ?_
        rw [average_point N ψ hρ, Atoms.jump]
        split_ifs
        · grw [← Schwartz.apply_le_size ψ _ (ρ⁻¹ • (A.addr a).1), ← le_norm_self (ψ _)]
          exact le_of_eq (by field_simp)
        · simp
    _ ≤ _ := by grw [sum]; field_simp; linarith [pow s hs]

theorem eventually_le_theta (hb : 0 < b) (nonneg : ∀ u, 0 ≤ ψ u) (pos : 0 < ψ 0) : ∀ᶠ D : ℕ in atTop, ∀ {c : Chain n} (A : Atoms c N) {t s ρ θ : ℝ},
    t ∈ c.times N.mod → 2 ≤ s → 0 < ρ → spread c t ≤ 1 → (c.ball N t).Spans s →
    HasSum (fun a => average N ψ b ρ (N.point (A.addr a)) * A.jump (t + ρ * c.z) a) θ → θ < 2 → (c.ball N t).Spaced ((s ^ D) ^ 2) := by
  obtain ⟨K, hK, H⟩ := exists_le_card n N
  obtain ⟨r, hr, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((ψ.continuous.tendsto 0).eventually_const_le (half_lt_self pos))
  filter_upwards [eventually_le_pow fun s => 4 / (b * ψ 0 * min r 1 ^ n) * (K * s) ^ n] with D pow c A t s ρ θ ht hs hρ sp spans sum lt
  by_contra spaced
  obtain ⟨S, mem, card⟩ := H A (X := min r 1 * ρ) ht (by linarith) (by positivity) (by positivity) sp spans spaced
  refine lt.not_ge (le_trans ?_ ((card_nsmul_le_sum S _ (b / ρ ^ n * (ψ 0 / 2)) fun a m => ?_).trans (sum_le_hasSum S (fun a _ => ?_) sum)))
  · grw [nsmul_eq_mul, ← card, ← pow s hs, div_pow, mul_pow _ ρ]
    exact le_of_eq (by field_simp; norm_num)
  · have := c.z_nonneg
    grw [average_point N ψ hρ, Atoms.jump, ite_eq_left fun ne => by grw [(mem a m).1 ne, min_le_right, one_mul], mul_one, near (x := ρ⁻¹ • (A.addr a).1)]
    grw [mem_closedBall_zero_iff, norm_smul, (mem a m).2, min_le_left, norm_of_nonneg (by positivity), inv_mul_le_iff₀' hρ]
  · have := nonneg (ρ⁻¹ • (A.addr a).1)
    rw [average_point N ψ hρ, Atoms.jump]
    positivity

end Grand.Entry
