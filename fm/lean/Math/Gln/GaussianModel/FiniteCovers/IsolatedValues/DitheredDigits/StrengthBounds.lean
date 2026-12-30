import Gln.GaussianModel.FiniteCovers.IsolatedValues.DitheredDigits.RoundedPairings

noncomputable section
namespace FiniteCoverTheory.Isolation.Dither
open GaussianFoundations GaussianFoundations.Flag Entropy Set Real MeasureTheory Blocks Matrix Filter
open scoped BigOperators

variable {k : ReadingData} {n n₀ D : ℕ} {B : Blocks n}

def Blocks.kept (B : Blocks n) (D : ℕ) : Set (B.Index D) := {l | B.stage D l ≠ 0}

theorem given_kept_le {c : Fin D → ℝ} {ε : ℝ} (one : B.e 1 + n₀ = n) (two : B.e 2 = n + n₀) (R : 1 ≤ B.R) (tame : k.Tame n₀) (sized : Sized n c)
    (low : Sized n₀ c) (dim : D ≤ (2 : ℝ) ^ (n₀ / 8 : ℝ)) (h : ε ∈ Icc 0 1) (small : 13 * 2 ^ (-(n₀ / 2 : ℝ)) ≤ ε ^ 2) (base : 2 ≤ k.B) :
    given (fun x : B.State D => k.var c x.1) (part (B.member D) (B.kept D)) ≤ 4 * ε * k.bits := by
  have n0 := n₀.cast_nonneg (α := ℝ)
  have log1 : 1 ≤ logb 2 k.B := by rw [le_logb_iff_rpow_le one_lt_two (by positivity), rpow_one]; exact_mod_cast base
  refine (given_pi_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (4 * ε * logb 2 k.B) fun l _ => ?_).trans_eq
    (by simp only [ReadingData.bits, ReadingData.cap, logb, Finset.card_univ, nsmul_eq_mul]; ring))
  refine (given_le_of_rare (fun x : B.State D => Cut 1 x ∨ ∃ j : ℤ, |k.β l * (c ⬝ᵥ x.1.vec) - j| ≤ 2 ^ (-(n₀ / 2 : ℝ))) (N := k.B) (ε := ε ^ 2)
    (by exact_mod_cast k.pos) ((prob_or_le₃ ..).trans ?_) (fun x y good _ e => ?_) fun _ => ⟨.univ, by simp, by simp⟩).trans ?_
  · have a := (uniform_fst (Ω' := Fin B.R × Fin D → ZMod (4 ^ n)).prob_comp_eq _).trans_le
      (sized.pr_dotProduct_near_int_le (tame_mono tame (by omega)) l (ε := 2 ^ (-(n₀ / 2 : ℝ))) (by positivity))
    have b : (2 : ℝ) ^ (-(n / 2 : ℝ)) ≤ 2 ^ (-(n₀ / 2 : ℝ)) := by gcongr; exacts [one_le_two, by omega]
    have d : D / (2 : ℝ) ^ B.len 1 ≤ 2 ^ (-(n₀ / 2 : ℝ)) := (div_le_div_of_nonneg_right dim (by positivity)).trans (by
      rw [show B.len 1 = 2 * n₀ by rw [len, two]; omega, ← rpow_natCast, ← rpow_sub two_pos]; gcongr <;> push_cast <;> linarith)
    linarith [(prob_cut_le (B := B) (D := D) 1).trans_eq (mul_div_assoc ..)]
  · simp only [not_or, not_exists, not_le] at good
    have agree : Agree 1 x y := fun s m j => ⟨part_eq.1 e (.inl (⟨s, m.2⟩, j)) (by simp [kept, stage]),
      part_eq.1 e (.inr (⟨s, m.2⟩, j)) (by have := m.1; simp [kept, stage]; omega)⟩
    have near (j) : |x.1.vec j - y.1.vec j| ≤ (2 ^ n₀)⁻¹ := by
      have : |((x.1 j).val - (y.1 j).val : ℤ)| ≤ 2 ^ B.e 1 := by
        have a := agree.corner good.1 ⟨le_rfl, R⟩ j; have b := rem_mem 1 x j; have c := rem_mem 1 y j
        simp only [coord, mem_Ico, Blocks.N, abs_le] at a b c ⊢; omega
      rw [Box.vec, Box.vec, ← sub_div, abs_div, abs_of_pos (a := 2 ^ n) (by positivity)]
      calc _ ≤ (2 : ℝ) ^ B.e 1 / 2 ^ (B.e 1 + n₀) := by rw [one]; gcongr; exact_mod_cast this
        _ = _ := by rw [pow_add]; field_simp
    have : |k.β l * (c ⬝ᵥ x.1.vec) - k.β l * (c ⬝ᵥ y.1.vec)| ≤ 2 ^ (-(n₀ / 2 : ℝ)) := by
      rw [← mul_sub, ← dotProduct_sub, abs_mul]
      calc _ ≤ 2 ^ (n₀ / 4 : ℝ) * ∑ _j : Fin D, 2 ^ (n₀ / 8 : ℝ) * ((2 : ℝ) ^ n₀)⁻¹ := mul_le_mul (tame l).2 ((Finset.abs_sum_le_sum_abs ..).trans
            (by simp only [abs_mul]; gcongr with j; exacts [low.le j, near j])) (by positivity) (by positivity)
        _ ≤ 2 ^ (n₀ / 4 : ℝ) * (2 ^ (n₀ / 8 : ℝ) * (2 ^ (n₀ / 8 : ℝ) * ((2 : ℝ) ^ n₀)⁻¹)) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; gcongr
        _ = _ := by rw [← rpow_natCast, ← rpow_neg zero_le_two]; simp only [← rpow_add two_pos]; congr 1; ring
    have a := good.2 ⌊k.β l * (c ⬝ᵥ x.1.vec)⌋
    have b := good.2 (⌊k.β l * (c ⬝ᵥ x.1.vec)⌋ + 1)
    rw [abs_of_nonneg (by simp)] at a; rw [abs_of_neg (by simp)] at b; rw [abs_le] at this; push_cast at b
    exact congrArg Int.cast (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm
  · rw [sqrt_sq h.1]; nlinarith [h.1, pow_le_of_le_one h.1 h.2 two_ne_zero]

theorem indicator_kept {I : ℕ} {ρ : ℕ → ℕ} (zero : ρ 0 = 2) (top : ρ I = B.R) (mono : ∀ i < I, ρ i ≤ ρ (i + 1)) (R : 1 < B.R) :
    (B.kept D).indicator (1 : B.Index D → ℝ) = ∑ a, Pi.single (.inl a) 1 + ∑ j, Pi.single (.inr (⟨1, R⟩, j)) 1 +
      ∑ i ∈ Finset.range I, ∑ j : Fin D, (B.hidden (ρ i) (ρ (i + 1)) j : Set (B.Index D)).indicator 1 := by
  ext (a | ⟨r, j⟩)
  · simp [kept, stage, Pi.single_apply]
  have : ∑ i ∈ Finset.range I, (if ρ i ≤ r ∧ r < ρ (i + 1) then 1 else 0 : ℝ) = (if r < ρ I then 1 else 0) - if r < ρ 0 then 1 else 0 := by
    rw [← Finset.sum_range_sub fun i => if r < ρ i then (1 : ℝ) else 0]
    exact Finset.sum_congr rfl fun i m => by have := mono i (Finset.mem_range.1 m); split_ifs <;> first | omega | simp
  have e (i) : ∑ j' : Fin D, (B.hidden (ρ i) (ρ (i + 1)) j' : Set (B.Index D)).indicator (1 : B.Index D → ℝ) (.inr (r, j)) =
      if ρ i ≤ r ∧ r < ρ (i + 1) then 1 else 0 := by
    split_ifs with h <;> simp [indicator_apply, h]
  simp only [Pi.add_apply, Finset.sum_apply, e, this]
  obtain ⟨_ | _ | r, l⟩ := r <;> simp [kept, stage, Pi.single_apply, zero, top, l]

def offsetLens (a : Fin B.R × Fin D) : Lens (B.State D) (ZMod (4 ^ n)) := Lens.snd.trans (.apply a)

theorem offsetLens_rest {a} {x y : B.State D} (e : (offsetLens a).rest x = (offsetLens a).rest y) : x.1 = y.1 ∧ ∀ b ≠ a, x.2 b = y.2 b :=
  ⟨(congrArg Prod.fst (congrFun e 0) :), fun b ne => by simpa [offsetLens, Lens.rest, ne] using congrArg (·.2 b) (congrFun e 0)⟩

variable {L : Lin} [World L]

theorem pair_kept_le {C : Constants L} {G : Gauss C} {M : Model G (B.State D)} (F : Flags M (B.member D)) {I : ℕ} {ρ : ℕ → ℕ} (one : B.e 1 + n₀ = n)
    (two : B.e 2 = n + n₀) (pos : 1 ≤ n₀) (zero : ρ 0 = 2) (top : ρ I = B.R) (mono : ∀ i < I, ρ i ≤ ρ (i + 1)) (R : 1 < B.R) : ∃ Λ > 1, ∀ A : L.SubspaceFlag,
    (∀ a, 0 ≤ pair A (M.neg (offsetLens a).rest)) → pair A (M.flag (part (B.member D) (B.kept D))) ≤ ‖A‖ * ((1 + 2 * D) * √(n₀ : ℝ)) +
      ∑ i ∈ Finset.range I, ∑ j : Fin D,
        (pair A (F.q (weights B D Λ)) - pair A (F.q (weights B D Λ - (B.hidden (ρ i) (ρ (i + 1)) j : Set (B.Index D)).indicator 1))) := by
  obtain ⟨Λ, Λ1, hΛ⟩ := ((eventually_gt_atTop 1).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (∑ a, 2 * √(ent (B.member D (.inr a)))))).exists
  refine ⟨Λ, Λ1, fun A blind => ?_⟩
  have Λ0 : (0 : ℝ) < Λ := by positivity
  have offset (a) : F.Falls A (weights B D Λ) (Pi.single (.inl a) 1) (‖A‖ / Λ * (2 * √(ent (B.member D (.inr a))))) := by
    have same (b) (x y : B.State D) : B.member D (.inl b) x = B.member D (.inl b) y ↔ x.2 b = y.2 b := off_eq
    have free : info (B.member D (.inl a)) (offsetLens a).rest ≤ info (offsetLens a).get (offsetLens a).rest := info_mono (fun x y => (same a x y).2) fun _ _ => id
    refine (F.falls_offset (l := .inl a) (l' := .inr a) (R := weights B D Λ) (by simp) (blind a) ((free.trans_eq (Lens.info_rest _)).antisymm (info_nonneg ..))
      (fun x y e h => (offsetLens a).eq_iff.2 ⟨(same a x y).1 h, e⟩) ?_ fun _ => pow_pos Λ0 _).mono
        (le_of_eq (by simp only [weights, stage, Sum.elim_inl, Sum.elim_inr, pow_succ]; field_simp))
    rintro (b | b) p q x y e
    · exact (same ..).2 ((offsetLens_rest e).2 b (by simpa using p))
    · have : off b.1 x b.2 = off b.1 y b.2 := (same b x y).2 ((offsetLens_rest e).2 b (by simpa using q))
      simp only [Blocks.member, Sum.elim_inr, dig, coord, (offsetLens_rest e).1, this]
  have self (x) : F.Falls A (weights B D Λ) x (pair A (F.q (weights B D Λ)) - pair A (F.q (weights B D Λ - x))) := ⟨1, by simp⟩
  have := ((Flags.Falls.sum (s := .univ) fun a _ => offset a).add (.sum (s := .univ) fun j _ => F.falls_norm A _ (Pi.single (.inr (⟨1, R⟩, j)) 1))).add
    (.sum (s := .range I) fun i _ => .sum (s := .univ) fun (j : Fin D) _ => self ((B.hidden (ρ i) (ρ (i + 1)) j : Set (B.Index D)).indicator 1))
  rw [← indicator_kept zero top mono R] at this
  rw [← F.flag]
  refine this.pair_le.trans (add_le_add_left ?_ _)
  rw [← Finset.mul_sum, ← Finset.mul_sum _ _ ‖A‖]
  have a0 : 0 ≤ ‖A‖ := by simp
  calc _ ≤ ‖A‖ / Λ * (Λ * √(n₀ : ℝ)) + ‖A‖ * ∑ _j : Fin D, 2 * √(n₀ : ℝ) := by
        gcongr _ * ?_ + _ * ∑ j, ?_ with j
        · exact hΛ.trans (le_mul_of_one_le_right Λ0.le (one_le_sqrt.2 (Nat.one_le_cast.2 pos)))
        · rw [F.norm_single _ zero_le_one, one_mul, (B.isChart _).ent_eq, sqrt_le_left (by positivity), mul_pow, sq_sqrt n₀.cast_nonneg]
          simp only [size, Sum.elim_inr, Nat.cast_pow, Nat.cast_ofNat, logb_pow, logb_self_eq_one one_lt_two, mul_one, len, two]; norm_cast; omega
    _ = ‖A‖ * _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp

variable [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (S : Scene P) {c : Comb}

theorem blind_eventually_pair_average_nonneg {Ω α : Type} (M : Model S.G Ω) (l : Lens Ω (Box S.D n)) {w : Ω → α} (h : l.get.FactorsThrough w) (t) :
    ∀ᶠ y in P.c.generic, 0 ≤ pair (average S (M.restrict l) c k t y) (M.neg w) := by
  filter_upwards [Marking.le_pair_avg (c.marking (fun _ => S.mark (M.restrict l) k k.bits) t) (S.constW_neg M w)] with y
  refine le_trans (integral_nonneg fun z => ?_)
  by_cases e : c.profile z = 0
  · simp [e]
  obtain ⟨j, hj⟩ := Comb.exists_of_profile e
  have free := meanOn_of_joint (M.joint_flag_neg (k := fun x => k.var (S.form (S.round n z)) (l.get x)) (k' := w) fun _ _ e => congrArg _ (h e)) (by simp)
  simp only [Comb.marking_N hj, Scene.mark, M.flag_restrict, smul_def, comp_eq_on, Flag.on]
  split_ifs <;> simp [free]

theorem le_pair_kept : ∀ᶠ C : ℕ in atTop, ∀ ⦃c : Comb⦄ ⦃k : ReadingData⦄ ⦃n n₀ : ℕ⦄ ⦃B : Blocks n⦄ (M : Model S.G (B.State S.D)) ⦃Q : ℝ⦄, 100 ≤ c.b → c.Bounded Q →
    C * log Q ≤ n₀ → C ≤ n₀ → 0 < k.cap → k.Tame n₀ → k.Full n (k.cap / 10) → B.e 1 + n₀ = n → B.e 2 = n + n₀ → 1 ≤ B.R → ∀ z, c.profile z ≠ 0 →
      3 / 5 * √k.bits ≤ pair (M.flag (part (B.member S.D) (B.kept S.D))) (bar c.b ((S.mark (M.restrict .fst) k k.bits).y z)) := by
  obtain ⟨C, crosses⟩ := S.exists_crosses
  filter_upwards [eventually_ge_atTop (60 + C + 2 * (C * S.a) + 2 * S.a)] with K big c k n n₀ B M Q hb bounded far Kn cap tame full one two R z ne
  have U := cap.trans_le (cap_le_bits cap)
  have l0 : 0 ≤ log Q := log_nonneg (le_trans (by norm_cast; omega) bounded.b)
  have inside (j : ℕ) (l : j ≤ C * S.a + S.a) {n'} (h : n₀ ≤ n') : j * |Z.pos z| ≤ n' :=
    (mul_le_mul_of_nonneg_left (bounded.abs_pos_le ne) j.cast_nonneg).trans (le_trans (by rw [← mul_assoc]; gcongr; norm_cast; omega) (far.trans (Nat.cast_le.2 h)))
  have cross (n') (a : n₀ ≤ n') (b : n' ≤ n) :=
    have near : S.Near n' (S.round n z) z := fun i j =>
      have l : ((2 : ℝ) ^ (15 * n))⁻¹ ≤ (2 ^ (15 * n'))⁻¹ := by gcongr; simp
      ((S.isRounding n).near (inside _ (by omega) (a.trans b)) i j).imp l.trans' l.trans'
    have l : C * S.a * |Z.pos z| ≤ n' := by exact_mod_cast inside (C * S.a) (by omega) a
    crosses n' (by omega) (θ := 1) l (by rwa [mul_one]) near (by rwa [mul_one] : S.Near n' (S.round n z) _)
  have x := cross n₀ le_rfl (by omega)
  have sized := (cross n (by omega) le_rfl).sized
  have g := given_kept_le (ε := 400⁻¹) one two R tame sized x.sized x.dim (by norm_num)
    (le_trans (b := 13 * 2 ^ (-(30 : ℝ))) (by gcongr; exacts [one_le_two, by linarith [show (60 : ℝ) ≤ n₀ by norm_cast; omega]]) (by norm_num))
    (by by_contra h; simp [ReadingData.cap, show k.B = 1 by have := k.pos; omega] at cap)
  have bars := norm_bar_mark S (M.restrict .fst) cap hb z
  have b := (neg_le_abs _).trans ((abs_pair_sub_le _ _ _).trans (mul_le_mul (d2_bar_mark S (M.restrict .fst) cap hb z)
    (norm_mark_le S (M.restrict .fst) cap z) (by simp) (by norm_num)))
  have d : 9 / 10 ≤ ‖(S.mark (M.restrict .fst) k k.bits).y z‖ ^ 2 := by
    rw [norm_mark_sq S _ cap, le_div_iff₀ U]; exact le_of_eq_of_le (by rw [ReadingData.bits]; ring) (full.le_ent sized)
  have e : (S.mark (M.restrict .fst) k k.bits).y z = (√k.bits)⁻¹ • M.flag fun x => k.var (S.form (S.round n z)) x.1 :=
    congrArg ((√k.bits)⁻¹ • ·) (M.flag_restrict .fst _)
  generalize (S.mark (M.restrict .fst) k k.bits).y z = m at *
  have f : 4 / 5 ≤ pair m (bar c.b m) := by rw [Flag.pair_comm]; linarith only [b, d, Flag.pair_self m]
  subst e
  rw [pair_smul_left _ _ (by positivity), le_inv_mul_iff₀ (by positivity)] at f
  have g := (sqrt_le_sqrt g).trans_eq (show _ = √k.bits / 10 by rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, sq_sqrt U.le]; ring)
  linarith only [le_pair_flag M _ (part (B.member S.D) (B.kept S.D)) bars, f, g]

theorem le_strength : ∃ C : ℕ, ∀ ⦃c : Comb⦄ ⦃k : ReadingData⦄ ⦃n n₀ I : ℕ⦄ ⦃M : Model S.G (Box S.D n)⦄ ⦃B : Blocks n⦄ ⦃Q : ℝ⦄ ⦃ρ : ℕ → ℕ⦄ ⦃κ : ℕ → ℝ⦄,
    100 ≤ c.b → c.Bounded Q → C * log Q ≤ n₀ → 0 < k.cap → k.Tame n₀ → k.Full n (k.cap / 10) → B.e 1 + n₀ = n → B.e 2 = n + n₀ → ρ 0 = 2 → ρ I = B.R →
    (∀ i < I, ρ i ≤ ρ (i + 1) ∧ Slides S M c k B (ρ i) (ρ (i + 1)) (κ i)) → S.D * ∑ i ∈ Finset.range I, κ i ≤ 10⁻¹ →
      k.cap ≤ C * n₀ * c.strength (S.mark M k k.bits) := by
  obtain ⟨C, agree, big⟩ := ((le_pair_kept S).and (eventually_gt_atTop (4 * (1 + 2 * S.D) ^ 2))).exists
  refine ⟨C, fun c k n n₀ I M₀ B Q ρ κ hb bounded far cap tame full one two zero top slides small => ?_⟩
  have l1 : 1 ≤ log Q := by
    have : 3 ≤ Q := le_trans (by norm_cast; omega) bounded.b
    exact (le_log_iff_exp_le (by positivity)).2 (by linarith [exp_one_lt_d9])
  have Cn := Nat.cast_le.1 ((le_mul_of_one_le_right (Nat.cast_nonneg _) l1).trans far)
  have R : 1 < B.R := by
    have : ρ 0 ≤ ρ I := Nat.decreasingInduction (motive := fun j _ => ρ j ≤ ρ I) (fun j l => (slides j l).1.trans) le_rfl I.zero_le
    omega
  obtain ⟨M, rfl⟩ := M₀.exists_extend (A := B.State S.D) .fst
  obtain ⟨F⟩ := (B.isChart S.D).nonempty_flags M
  obtain ⟨Λ, Λ1, upper⟩ := pair_kept_le F one two (by omega) zero top (fun i l => (slides i l).1) R
  have low := Comb.le_expect_integral (S.mark (M.restrict .fst) k k.bits) (M.mean_flag _) (agree M hb bounded far Cn cap tame full one two R.le)
  have up (t) : ∀ᶠ y in P.c.generic,
      ∫ z, c.profile z * (M.flag (part (B.member S.D) (B.kept S.D))).meanOn ((c.marking (fun _ => S.mark (M.restrict .fst) k k.bits) t).N z) ≤
        √(c.marking (fun _ => S.mark (M.restrict .fst) k k.bits) t).var * ((1 + 2 * S.D) * √(n₀ : ℝ)) + ∑ i ∈ Finset.range I, ∑ j : Fin S.D,
          (pair (average S (M.restrict .fst) c k t y) (F.q (weights B S.D Λ)) -
            pair (average S (M.restrict .fst) c k t y) (F.q (weights B S.D Λ - (B.hidden (ρ i) (ρ (i + 1)) j : Set (B.Index S.D)).indicator 1))) := by
    have blind := eventually_all.2 fun a => blind_eventually_pair_average_nonneg (c := c) (k := k) S M .fst (w := (offsetLens a).rest) (fun _ _ e => (offsetLens_rest e).1) t
    simp only [average] at blind ⊢
    rw [← Comb.marking_ψ (m := fun _ => S.mark (M.restrict .fst) k k.bits) (t := t)]
    generalize c.marking (fun _ => S.mark (M.restrict .fst) k k.bits) t = N at blind ⊢
    filter_upwards [N.le_pair_avg (S.constW_flag M (part (B.member S.D) (B.kept S.D))), N.var_avg, blind] with y le var blind
    have := upper ((N.avg y).shift (-N.mean))
    simp only [pair_shift_left, F.mean, M.mean_flag, M.mean_neg, mul_zero, add_zero, sub_zero] at this le
    rw [← var, sqrt_sq (Flag.norm_nonneg _)]
    exact le.trans (this blind)
  have := P.c.square.neBot
  obtain ⟨y, up, falls⟩ := ((eventually_all.2 up).and
    ((eventually_all_finset (Finset.range I)).2 fun i h => eventually_all.2 fun j => (slides i (Finset.mem_range.1 h)).2 F j rfl Λ1)).exists
  have main := low.trans (Finset.expect_le_expect fun t _ => up t)
  simp only [Finset.expect_add_distrib, ← Finset.expect_mul, Finset.expect_sum_comm] at main
  have main := main.trans (add_le_add (mul_le_mul_of_nonneg_right (Comb.expect_sqrt_le _) (by positivity))
    (Finset.sum_le_sum fun i h => Finset.sum_le_sum fun j _ => falls i h j))
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at main
  have s0 := c.strength_nonneg (S.mark (M.restrict .fst) k k.bits)
  generalize c.strength (S.mark (M.restrict .fst) k k.bits) = s at main s0 ⊢
  have : √k.bits ≤ 2 * √s * ((1 + 2 * S.D) * √(n₀ : ℝ)) := by linarith only [main, mul_le_mul_of_nonneg_left small (sqrt_nonneg k.bits)]
  calc _ ≤ _ := (cap_le_bits cap).trans (sqrt_le_iff.1 this).2
    _ = (4 * (1 + 2 * S.D) ^ 2 : ℕ) * n₀ * s := by simp only [mul_pow, sq_sqrt s0, sq_sqrt n₀.cast_nonneg]; push_cast; ring
    _ ≤ _ := by gcongr ((?_ : ℕ) : ℝ) * _ * _

end FiniteCoverTheory.Isolation.Dither
