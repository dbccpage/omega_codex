import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.GradedPieces

noncomputable section
namespace FiniteCoverTheory.Pack
open GaussianFoundations GaussianFoundations.Flag Filter Real Finset
variable {E L : Type*} [Lattice E] [BoundedOrder E] [RankLattice E] [Lattice L] [BoundedOrder L] [RankLattice L] {ι : Type} [Fintype ι] {u : ℝ}

theorem Tower.exists_ladder (T : Tower E L) {f : ℕ → L → ℝ} {c γ : ℝ} (low : ∀ i A, c ≤ f i A) (pos : 0 < γ) (k : ℕ) :
    ∃ C, T.Ladder C (k + 1) ∧ ∀ i < k, ∀ A, T.InvolvesFinitelyManyFactors A → C (i + 2) ≤ A → A ≤ C i → f i (C (i + 1)) ≤ f i A + γ := by
  have ne : {C | T.Ladder C (k + 1)}.Nonempty :=
    ⟨fun | 0 => ⊤ | _ + 1 => ⊥, fun | 0 => T.isLat.top | _ + 1 => T.isLat.bot, fun _ => bot_le, rfl, rfl⟩
  obtain ⟨_, ⟨C, h, rfl⟩, lt⟩ := lt_sInf_add_pos (ne.image fun C => ∑ i ∈ range k, f i (C (i + 1))) pos
  refine ⟨C, h, fun i l A a lo hi => ?_⟩
  have h' : T.Ladder (Function.update C (i + 1) A) (k + 1) :=
    ⟨fun j => by grind [h.old j], fun j => by grind [h.le j], by simp [h.top], by simp [l.ne', h.bot]⟩
  have : _ ≤ ∑ j ∈ range k, f j (Function.update C (i + 1) A (j + 1)) + γ := lt.le.trans (add_le_add_left
    (csInf_le ⟨∑ _i ∈ range k, c, by rintro _ ⟨C, -, rfl⟩; exact sum_le_sum fun i _ => low i _⟩ (by exact ⟨_, h', rfl⟩)) γ)
  rw [← sub_le_iff_le_add', ← sum_sub_distrib, sum_eq_single_of_mem i (mem_range.2 l) (by simp +contextual), Function.update_self] at this
  linarith

theorem Piece.least_le_sum (P : Piece E ι) (hu : u ∈ Set.Ioo 0 1) {C k} (h : P.T.Ladder C k) (s : ℝ) {μ : ℝ} (pos : 0 < μ) :
    P.least u ≤ ∑ i ∈ range k, (u * (P.part h i (s + μ * i)).ν₀ u ⊤ + (1 - u) * ∑ x, (P.part h i (s + μ * i)).ν u x ⊤) := by
  let m (t : ℝ) := min ⌈(t - s) / μ⌉₊ k
  have anti : Antitone fun t => C (m t) := fun _ _ _ => antitone_nat_of_succ_le h.le (by unfold m; gcongr)
  have top : C (m s) = ⊤ := by simp [m, h.top]
  have bot : C (m (s + μ * k)) = ⊥ := by simp [m, pos.ne', h.bot]
  have t := Tame.of_bounded anti top bot
  have z : P.T.Holds (reg _ t) := ⟨⟨s, s + μ * k, lawSupportedIn_Icc_iff.2 ⟨top_unique (top.ge.trans (le_reg t s)), fun _ l =>
    bot_unique ((reg_le t l).trans bot.le)⟩⟩, by
      filter_upwards [P.T.fresh, (eventually_all_finite (Set.finite_Iic k)).2 fun i _ => h.old i] with n f old
      exact (near_reg t).isIn f.closed fun _ => old _ (Set.mem_Iic.2 (min_le_right ..))⟩
  refine (Tower.least_le hu z).trans (le_of_eq ?_)
  have b := Integrates.sum (range k) fun i => ((integrates_left hu.1 (s + μ * i)).mul (P.ν₀ u (C i) - P.ν₀ u (C (i + 1)))).add
    ((integrates_right (sub_pos.2 hu.2) (s + μ * i)).mul (∑ x, P.ν u x (C i) - ∑ x, P.ν u x (C (i + 1))))
  refine (price_integrates_layer hu P.x.bdd (fun x => (P.f x).bdd) z.bdd _).2.symm.trans (.trans (.trans ?_ b.2) (sum_congr rfl fun i _ => ?_))
  · refine MeasureTheory.integral_congr_ae ((reg_ae t).mono fun y e => ?_)
    let g (i) := exp (y / u) * P.ν₀ u (C (max (m y) i)) + exp (-y / (1 - u)) * ∑ x, P.ν u x (C (min (m y) i))
    have le : m y ≤ k := min_le_right ..
    refine .trans (by simp [g, e, layer, le, h.top, h.bot, ν₀, ν]; ring) ((sum_range_sub' g k).symm.trans (sum_congr rfl fun i l => ?_))
    have : y ≤ s + μ * i ↔ m y ≤ i := by simp [m, (mem_range.1 l).not_ge, div_le_iff₀' pos, add_comm]
    simp only [g, this]
    split_ifs with c
    · simp [c, c.trans i.le_succ]; ring
    · simp [(not_le.1 c).le, Nat.add_one_le_of_lt (not_le.1 c)]; ring
  · simp only [ν₀_part, ν_part, ← mul_sum, sum_sub_distrib, Between.val_top]; ring

theorem Piece.exists_slopes (P : Piece E ι) (hu : u ∈ Set.Ioo 0 1) {ε e : ℝ} (ε0 : 0 < ε) (e0 : 0 < e) :
    ∃ (C k : _) (h : P.T.Ladder C k) (s σ : ℕ → ℝ), (∀ i < k, (P.part h i (s i)).Stable u (σ i)) ∧
      ∑ i ∈ range k, σ i ≤ ε * ∑ i ∈ range k, (P.part h i (s i)).ν₀ u ⊤ + 3 * e ∧
      P.least u ≤ ∑ i ∈ range k, ((P.part h i (s i)).ν₀ u ⊤ + σ i) := by
  have u0 := hu.1
  have θ0 := sub_pos.2 hu.2
  let β (A) := ∑ x, P.ν u x A
  have α0 (A) : 0 ≤ P.ν₀ u A := val_nonneg ..
  have β0 (A) : 0 ≤ β A := sum_nonneg fun _ _ => val_nonneg ..
  have αm : Monotone (P.ν₀ u) := P.x.bdd.val_mono _
  have βm : Monotone β := fun _ _ l => sum_le_sum fun x _ => (P.f x).bdd.val_mono _ l
  obtain ⟨μ, μ0, hμ⟩ : ∃ μ > 0, exp (μ / u - -μ / (1 - u)) = 1 + ε := ⟨u * (1 - u) * log (1 + ε),
    mul_pos (by positivity) (log_pos (by linarith)), .trans (by congr 1; field_simp; ring) (exp_log (by linarith))⟩
  have far (c) := (tendsto_exp_atBot.mul_const c).eventually_le_const (u := e) (by simpa)
  obtain ⟨s, hs⟩ := ((tendsto_id.atBot_div_const u0).eventually (far (P.ν₀ u ⊤))).exists
  obtain ⟨k, hk⟩ := (((tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left _ s
    (tendsto_natCast_atTop_atTop.const_mul_atTop μ0))).atBot_div_const θ0).eventually (far (β ⊤))).exists
  obtain ⟨a, ea⟩ : ∃ a : ℕ → ℝ, ∀ i : ℕ, exp ((s + μ * i) / u) = a i := ⟨_, fun _ => rfl⟩
  obtain ⟨b, eb⟩ : ∃ b : ℕ → ℝ, ∀ i : ℕ, exp (-(s + μ * i) / (1 - u)) = b i := ⟨_, fun _ => rfl⟩
  have a0 (i) : 0 < a i := ea i ▸ exp_pos _
  have b0 (i) : 0 < b i := eb i ▸ exp_pos _
  have step (i) : a (i + 1) / b (i + 1) = (1 + ε) * (a i / b i) := by
    simp only [← ea, ← eb, ← hμ, ← exp_sub, ← exp_add]; congr 1; push_cast; ring
  obtain ⟨γ, γ0, hγ⟩ := exists_pos_mul_lt e0 (∑ i ∈ range (k + 1), b i)
  obtain ⟨C, h, least⟩ := P.T.exists_ladder (f := fun i A => a (i + 1) / b (i + 1) * P.ν₀ u A - β A) (c := -β ⊤)
    (fun i A => by linarith [βm (le_top (a := A)), mul_nonneg (div_pos (a0 (i + 1)) (b0 (i + 1))).le (α0 A)]) γ0 k
  let σ (i) := ε * (a i * (P.ν₀ u (C i) - P.ν₀ u (C (i + 1)))) + b i * γ + (if i = 0 then e else 0) + if i = k then e else 0
  have p (i) := mul_nonneg ε0.le (mul_nonneg (a0 i).le (sub_nonneg.2 (αm (h.le i))))
  have q (i j : ℕ) : 0 ≤ if i = j then e else 0 := by positivity
  have r (i) := mul_pos (b0 i) γ0
  have cancel (i) := div_mul_cancel₀ (a i) (b0 i).ne'
  have stable (i) (l : i < k + 1) : (P.part h i (s + μ * i)).Stable u (σ i) := by
    constructor <;> simp only [ν₀_part, ν_part, ← mul_sum, sum_sub_distrib, Between.val_top, ea, eb, σ]
    · intro A old
      have lo : C (i + 1) ≤ A.1 := (inf_eq_left.2 (h.le i)).ge.trans A.ge
      rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
      · have := least i l A.1 (Tower.predicate_fst_of_sub old) ((h.le _).trans lo) A.le
        rw [step] at this
        have := a0 i; have := b0 i
        linear_combination b i * ‹_ - _ ≤ _› + ε * a i * αm A.le + q i 0 + q i k + (1 + ε) * (P.ν₀ u A.1 - P.ν₀ u (C (i + 1))) * cancel i
      · simp only [Function.comp, eb] at hk
        rw [ite_eq_left rfl]
        have := a0 i; have := b0 i
        linear_combination hk + b i * (βm (le_top (a := A.1)) + β0 (C (i + 1))) + a i * αm lo + p i + q i 0 + r i
    · rcases i with _ | i
      · have : a 0 * P.ν₀ u (C 0) ≤ e := by simpa [← ea, h.top] using hs
        rw [ite_eq_left rfl]
        linarith [p 0, q 0 k, r 0, mul_nonneg (a0 0).le (α0 (C (0 + 1))), mul_nonneg (b0 0).le (sub_nonneg.2 (βm (h.le 0)))]
      · have := b0 (i + 1)
        linear_combination b (i + 1) * least i (by omega) (C (i + 1 + 1)) (h.old _) le_rfl ((h.le _).trans (h.le _)) + p (i + 1) + q (i + 1) 0 +
          q (i + 1) k - (P.ν₀ u (C (i + 1)) - P.ν₀ u (C (i + 1 + 1))) * cancel (i + 1)
  refine ⟨C, _, h, fun i => s + μ * i, σ, stable, ?_, (P.least_le_sum hu h s μ0).trans (sum_le_sum fun i l => ?_)⟩
  · simp [ν₀_part, ea, σ, sum_add_distrib, ← mul_sum, ← sum_mul]
    linarith
  · have : 0 ≤ σ i := add_nonneg (add_nonneg (add_nonneg (p i) (r i).le) (q ..)) (q ..)
    linarith [mul_le_mul_of_nonneg_left ((stable i (mem_range.1 l)).le (Tower.isLat _).top) θ0.le, mul_nonneg u0.le this]

end FiniteCoverTheory.Pack
