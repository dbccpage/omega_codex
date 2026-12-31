import Gln.GaussianModel.FiniteCovers.GenericPrime.Descent.StageData
import Gln.GaussianModel.FiniteCovers.GenericPrime.Descent.CommonFlag

noncomputable section
namespace FiniteCoverTheory.Generic.Descent
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives Isolation Entropy Filter Real
open Set hiding pair_comm
open scoped BigOperators
variable {L : Lin} [World L] {D n' n t U : ℕ} {x : ℝ}

theorem expect_pair_le {T : Type} [Fintype T] {A : T → L.SubspaceFlag} {τ : Aut L} {g : Option (Fin D) → L.SubspaceFlag} {R : L.SubspaceFlag} {e : ℝ}
    (sum : ∀ A, ∑ i, pair A (g (some i)) + pair A R ≤ D * pair A (g none)) (h : ∀ i, 𝔼 s, pair (A s) (τ • g none) ≤ 𝔼 s, pair (A s) (τ • g (some i)) + e) :
    𝔼 s, pair (A s) (τ • R) ≤ D * e := by
  have e (A B : L.SubspaceFlag) : pair (τ⁻¹ • A) B = pair A (τ • B) := by rw [← pair_aut τ, smul_inv_smul]
  have a := Finset.expect_le_expect (s := .univ) fun s _ => sum (τ⁻¹ • A s)
  have b := Finset.sum_le_sum (s := .univ) fun i _ => h i
  simp only [e, Finset.expect_add_distrib, Finset.expect_sum_comm, ← Finset.mul_expect] at a
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at b
  linarith

theorem Sizes.sqrt_le (h : Sizes D n' n t U x) {d : ℝ} (p : 0 ≤ d) : √(2 * (4 * d + exp (-U))) ≤ 3 * √d + 2 * x⁻¹ := by
  have := h.big
  have : exp (-U) ≤ x⁻¹ ^ 2 := by
    rw [exp_neg, inv_pow, ← exp_one_pow]
    exact inv_anti₀ (by positivity) ((h.pow_le (by simp)).trans (pow_le_pow_left₀ two_pos.le (by linarith [add_one_le_exp 1]) _))
  rw [sqrt_le_left (by positivity)]
  nlinarith [sq_sqrt p, sq_nonneg x⁻¹, show 0 ≤ √d * x⁻¹ by positivity]

theorem Sizes.le_of_sq (h : Sizes D n' n t U x) {y : ℝ} (l : y ^ 2 ≤ (n + 1) * D * ((n + 1) ^ 2 * (2 * n))) : y ≤ x := by
  refine (le_of_sq_le_sq (l.trans ?_) (by positivity)).trans h.large
  rw [← sub_nonneg]; ring_nf; positivity

variable [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (S : Scene P)

theorem eventually_test (C : ℕ) : ∀ᶠ K in atTop, ∀ {c n' n t U d} {x : ℝ}, Step S K c n' n t U d → x = n ^ 4 → ∀ (M : Model S.G (OverlappingRegisters S.D n' n)) (i),
    ∃ (ξ : ℝ) (E : Finset Nat.Primes) (s : Z → ZMod (4 ^ n) → Box S.D n) (e : Z → (Fin (n + 1) → ZMod (4 ^ n)) → Box S.D n'),
      (x ^ 15) ^ C ≤ exp ξ ∧ ∑ p ∈ E, log p / p ≤ ((x ^ 15) ^ 4)⁻¹ ∧
      ∀ p ∈ P.good, p ∉ E → ∀ θ, IsConj (P.cls p) θ → ∀ z, Close (x ^ 15) (S.pt i) ξ (z * θ) → c.profile z ≠ 0 → -(3 * √d + 4 * x⁻¹) ≤
        pair (M.neg (slide i (s (S.round n (z * θ))) (e (S.round n (z * θ))))) (marks S (M.restrict (wholeLens (x ^ 7)⁻¹)) c.b t (S.round n z)) := by
  obtain ⟨C₂, dir⟩ := exists_dir S.toCoef
  obtain ⟨k, hk⟩ := exists_nat_ge (300 * (C + 6) + 2 : ℝ)
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_crosses S k, eventually_ge_atTop (400 * (S.D + 1)), cast.eventually_ge_atTop C₂, cast.eventually_ge_atTop (480 * (C + 6))]
    with K cross k₁ k₂ k₃ c n' n t U d x h hx M i
  have sz : Sizes S.D n' n t U x := hx ▸ h.sizes k₁
  have n1 := h.one_le
  have l1 := h.bounded'.one_le_log
  have x1 := sz.one_le
  have nx : n ≤ x := hx ▸ le_self_pow₀ n1 four_ne_zero
  have xX : x ≤ x ^ 15 := le_self_pow₀ x1 (by simp)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (x ^ 15) ^ (C + 6) := ⟨_, rfl⟩
  have lu : log u = 60 * (C + 6) * log n := by simp only [hu, hx, log_pow]; push_cast; ring
  have Xu {k} (l : k ≤ C + 6) : (x ^ 15) ^ k ≤ u := hu ▸ pow_le_pow_right₀ (x1.trans xX) l
  clear hu hx
  have u1 : 1 ≤ u := by simpa using Xu (Nat.zero_le _)
  have lu1 : 3 * log n ≤ log u := by rw [lu]; gcongr; linarith [C.cast_nonneg (α := ℝ)]
  replace hk := mul_le_mul_of_nonneg_right hk (zero_le_one.trans l1)
  obtain ⟨A, sweep, quiet⟩ := h.sweep
  obtain ⟨E, mem, few⟩ := exists_finset_sum_log_div_le u1 (quiet _ ⟨one_le_pow₀ u1, by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    push_cast; linarith [mul_le_mul_of_nonneg_right k₃ (zero_le_one.trans l1)]⟩)
  choose! s e test using fun y m k => sz.exists_test M (i := i) (v := S.dir y) m k sweep
  refine ⟨5 * log u, E, s, e, (Xu (Nat.le_add_right ..)).trans ((log_le_iff_le_exp (by positivity)).1 (by linarith)), few.trans ?_,
    fun p good out θ conj z close ne => ?_⟩
  · calc _ ≤ x ^ 15 * x ^ 15 / (x ^ 15) ^ 6 :=
          div_le_div₀ (by positivity) (mul_le_mul (by linarith [sz.big]) (nx.trans xX) n.cast_nonneg (by positivity)) (by positivity) (Xu (Nat.le_add_left ..))
      _ = _ := by field_simp
  have p₁ := h.bounded'.abs_pos_le ne
  obtain ⟨c₁, c₂⟩ := close.2
  have p₂ : |Z.pos (z * θ)| ≤ k * log n := abs_le.2 ⟨by linarith, by linarith⟩
  have p₃ : |Z.pos z| ≤ k * log n := by linarith
  obtain ⟨-, lo⟩ := cross h le_rfl h.level_le p₃ p₂
  obtain ⟨near, hi⟩ := cross h h.level_le le_rfl p₃ p₂
  obtain ⟨v₁, v₂⟩ := dir (κ := (x ^ 7)⁻¹ ^ 2) (by linarith) close near
    (inv_anti₀ (by positivity) ((sz.pow_le le_rfl).trans (pow_le_pow_right₀ one_le_two (by linarith only [h.short, h.two_le, n.zero_le]))))
    ((mul_le_mul_of_nonneg_right (k₂.trans ((Nat.cast_le.2 (h.large.trans h.level_le)).trans nx)) (by positivity)).trans_eq (by field_simp))
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ x1)))
  have k := test _ ⟨v₁, (le_abs_self _).trans (lo.le i)⟩ v₂ c.b _ _ (4 * d + exp (-U)) lo.sized hi.near <| by_contra fun k =>
    out (mem p ⟨good, θ, conj, k⟩ (by
      rw [Z.pos_mul, Isolation.pos_of_isConj (Λ := P.toLocal) conj] at c₁ c₂
      constructor <;> linarith [abs_le.1 p₁]))
  simp only [marks, mark_restrict, wholeLens_get]
  exact le_trans (by linarith only [sz.sqrt_le h.mem.1]) k

theorem blind_avg_near_flag_snd_le : ∀ᶠ K in atTop, ∀ {c n' n t U d} {x : ℝ} [NeZero n], Step S K c n' n t U d → x = n ^ 4 → ∀ (M : Model S.G (OverlappingRegisters S.D n' n)) {τ : Aut L}
    (a : P.Const (Aut.graph τ)) (o : On P.sitesᶜ (Aut.graph τ)), ∀ᶠ y in P.c.generic,
      𝔼 s, pair (((fine c n (cellIn_round S n fun z => constW_aut a o (constW_marks S (M.restrict (wholeLens (x ^ 7)⁻¹)) c.b t z))).M s).avg y)
        (τ • M.flag Prod.snd) ≤ S.D * (3 * √d + 6 * x⁻¹) := by
  obtain ⟨C, pass⟩ := passes S
  obtain ⟨N, pass⟩ := eventually_atTop.1 pass
  filter_upwards [eventually_test S C, eventually_ge_atTop (400 * (S.D + 1)), eventually_ge_atTop N] with K test k₁ k₂ c n' n t U d x _ h hx M τ a o
  have sz : Sizes S.D n' n t U x := hx ▸ h.sizes k₁
  have big := sz.big
  have x1 := sz.one_le
  have nx : n ≤ x := hx ▸ le_self_pow₀ h.one_le four_ne_zero
  have xX : x ≤ x ^ 15 := le_self_pow₀ x1 (by simp)
  obtain ⟨X, eX⟩ : ∃ X : ℕ, X = x ^ 15 := ⟨(n ^ 4) ^ 15, by rw [hx, Nat.cast_pow, Nat.cast_pow]⟩
  have nX : n ≤ X := Nat.cast_le (α := ℝ).1 (eX ▸ nx.trans xX)
  have et : toleranceBound n * x = x⁻¹ := by rw [toleranceBound, hx]; have := h.one_le; field_simp
  replace pass := pass X (k₂.trans (h.large.trans (h.level_le.trans nX))) c n fun z => constW_aut a o (constW_marks S (M.restrict (wholeLens (x ^ 7)⁻¹)) c.b t z)
  rw [eX] at pass
  obtain ⟨g, hg, sum, add⟩ := exists_stairs M
  refine (eventually_all.2 fun i => ?_).mono fun y k => expect_pair_le sum k
  obtain ⟨ξ, E, s, e, high, few, test⟩ := test h hx M i
  clear hx
  refine (pass (fun y => τ • M.neg (slide i (s y) (e y))) (τ • g none) (τ • g (some i)) (S.pt i) ξ (3 * √d + 5 * x⁻¹) E (h.bounded'.mono (nx.trans xX)) nX high
    ⟨by positivity, ?_⟩ few (fun y => ⟨constW_aut a o (S.constW_neg M _), by rw [mean_aut, M.mean_neg], (norm_aut _ _).trans_le ((sz.norm_neg M _).trans xX)⟩) ?_
    (fun z _ => by rw [← aut_add, add]) fun p good out θ conj z close ne => ?_).mono fun y k =>
      k.trans (add_le_add le_rfl (by linarith only [inv_anti₀ (one_pos.trans_le x1) xX]))
  · have : √d ≤ x := (sqrt_le_left (by positivity)).2 (h.mem.2.trans (nx.trans (le_self_pow₀ x1 two_ne_zero)))
    exact le_trans (by nlinarith only [this, big, inv_le_one_of_one_le₀ x1]) (pow_le_pow_right₀ x1 (by simp : 2 ≤ 15))
  · have all (i : Option (Fin S.D)) : (τ • g i).In P.ConstW ∧ IsNormal (τ • g i) ∧ ‖τ • g i‖ ≤ x ^ 15 :=
      let ⟨k, w, ⟨v, normal⟩, l⟩ := hg i
      ⟨constW_aut a o fun t => ⟨k t, off S (w t)⟩, ⟨v, (law_aut _ _).trans normal⟩, (norm_aut _ _).trans_le ((sz.le_of_sq l).trans xX)⟩
    rintro _ (rfl | rfl); exacts [all _, all _]
  replace test := test p good out θ conj z close ne
  have l := sz.norm_neg M (slide i (s (S.round n (z * θ))) (e (S.round n (z * θ))))
  generalize M.neg (slide i _ _) = y at test l
  have r := (abs_le.1 ((abs_pair_sub_le _ _ (τ • y)).trans (mul_le_mul (d2_fine_marks S (M.restrict (wholeLens (x ^ 7)⁻¹)) t a o (h.b_le.trans h.level_le) z)
    ((norm_aut _ _).trans_le l) (Flag.norm_nonneg _) (tolerance_pos₂ (NeZero.pos n)).le))).1
  rw [pair_aut, et, pair_comm _ y] at r
  rw [pair_comm]; linarith only [r, test]

theorem sub_le_of_compare {s v v' ε μ K D : ℝ} (one : s ≤ 1) (old : s ≤ v') (p : 0 ≤ v) (pε : 0 < ε) (pμ : 0 ≤ μ) (pD : 0 ≤ D) (k : 9 + 18 * D ≤ K)
    (h : ε * ((1 - ε - 2 * ε) * v' - 2 * ε - μ - v) ≤ 2 * (2 * ε ^ 2 + 9 * D * ε ^ 2)) : s - (K * ε + μ) ≤ v := by
  replace h := le_of_mul_le_mul_left (h.trans_eq (by ring : _ = ε * ((4 + 18 * D) * ε))) pε
  obtain l | l := le_total (3 * ε) 1 <;> nlinarith

theorem stage : ∀ᶠ K : ℕ in atTop, ∀ {c n' n t U d} [NeZero n] [NeZero n'], Step S K c n' n t U d → ∀ s ≤ 1,
    (∀ M : Model S.G (Box S.D n'), s ≤ coherence S c t M) → ∀ M : Model S.G (Box S.D n), s - K * ((d / t) ^ (1 / 4 : ℝ) + c.b / n') ≤ coherence S c t M := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [blind_avg_near_flag_snd_le S, eventually_crosses S 2, eventually_ge_atTop (400 * (S.D + 1)), cast.eventually_ge_atTop (2 * S.D * ‖S.ev‖),
    cast.eventually_ge_atTop (9 + 18 * S.D + 8)] with K blind cross k₁ k₂ k₃ c n' n t U d _ _ h s one old M
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = n ^ 4 := ⟨_, rfl⟩
  obtain ⟨M, rfl⟩ := M.exists_extend (wholeLens (n' := n') (x ^ 7)⁻¹)
  obtain ⟨τ, V, a, o, -, lo, hi⟩ := M.exists_apart
  replace o := off S o
  replace blind := blind h hx M a o
  have sz : Sizes S.D n' n t U x := hx ▸ h.sizes k₁
  have big := sz.big
  have n1 := h.bounded.large
  have ηx : toleranceBound n + 20 * (x ^ 3)⁻¹ ≤ 2 * x⁻¹ ^ 2 := by rw [show toleranceBound n = x⁻¹ ^ 2 by rw [toleranceBound, hx]; ring]; field_simp; linarith only [big]
  have nx : (n' : ℝ) ^ 2 ≤ x := hx ▸ (pow_le_pow_left₀ n'.cast_nonneg (Nat.cast_le.2 h.level_le) 2).trans (pow_le_pow_right₀ h.one_le (by simp))
  clear hx
  have d0 := h.mem.1
  have ρ0 : 0 ≤ (d / t) ^ (1 / 4 : ℝ) := by positivity
  have ρ2 : (√t)⁻¹ * √d = ((d / t) ^ (1 / 4 : ℝ)) ^ 2 := by rw [inv_mul_eq_div, ← sqrt_div d0, ← rpow_natCast, ← rpow_mul (by positivity), sqrt_eq_rpow]; norm_num
  generalize (d / t) ^ (1 / 4 : ℝ) = ρ at ρ0 ρ2
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ρ + (n' : ℝ)⁻¹ := ⟨_, rfl⟩
  have i0 : 0 < (n' : ℝ)⁻¹ := by positivity
  have ε0 : 0 < ε := by linarith
  have xε : x⁻¹ ≤ ε ^ 2 := by grw [← nx, ← inv_pow]; gcongr; linarith
  have w {n} (M : Model S.G (Box S.D n)) (z) := constW_aut a o (constW_marks S M c.b t z)
  have t0 : 0 ≤ (√t)⁻¹ := by positivity
  have lies (z) : (τ • marks S (M.restrict .fst) c.b t z).In (On V ·) := on_mark lo _ _ _
  have key := (fine c n (cellIn_round S n (w (M.restrict (wholeLens (x ^ 7)⁻¹))))).compare (fine c n' (cellIn_round S n' (w (M.restrict .fst))))
    (by rw [c.mass_profile]; linarith [c.b_pos]) (stepwise_pieceOf c n') (fun t u z e => by simp only [fine, e]) (mass_piece c n')
    ((constW_aut a o (S.constW_flag M Prod.snd)).smul isLat_constW (√t)⁻¹) (by simp [mean_smul _ t0]) (U := V) (η := 2 * x⁻¹ ^ 2) (η' := 2 * ε - 2 * x⁻¹ ^ 2)
    (e := 9 * S.D * ε ^ 2) (fun _ z => In.smul (lies (S.round n' z)) (isLat_class _) (n' / c.b) _)
    (In.smul (fun s => On.mono (M.flag_restrict .snd id ▸ hi.flag id s) (sdiff_subset_compl _ _)) (isLat_class _) _) (by linarith) ε0
    (fun z ne => ⟨_, w (M.restrict .fst) (S.round n' z), lies _, (d2_fine_marks S _ t a o h.b_le z).trans ?_, ?_⟩) (blind.mono fun y k => ?_)
  · rw [var_fine_aut c n (cellIn_round S n (constW_marks S _ c.b t)) o, var_fine_aut c n' (cellIn_round S n' (constW_marks S _ c.b t)) o, ← coherence, ← coherence,
      add_sub_cancel, c.mass_profile, Flag.norm_smul _ t0, norm_aut] at key
    grw [sz.norm_flag, inv_sqrt_le_one, show 2 * x⁻¹ ^ 2 * (1 * x) = 2 * x⁻¹ by field_simp, xε] at key
    have b1 : (n' : ℝ)⁻¹ ≤ c.b * (n' : ℝ)⁻¹ := le_mul_of_one_le_left i0.le (mod_cast c.b_pos)
    have k := le_sub_iff_add_le.2 k₃
    refine le_trans ?_ (sub_le_of_compare one (old _) (Family.var_nonneg _) ε0 (by positivity) S.D.cast_nonneg k key)
    rw [hε, div_eq_mul_inv]; linarith only [ρ0, mul_le_mul_of_nonneg_left b1 (le_trans (by positivity) k)]
  · have a : toleranceBound n' ≤ (n' : ℝ)⁻¹ := inv_anti₀ (by positivity) (le_self_pow₀ (by linarith) (by simp))
    have b : 2 * x⁻¹ ^ 2 ≤ (n' : ℝ)⁻¹ := by field_simp; nlinarith only [nx, n1, big]
    linarith
  · have p : |Z.pos z| ≤ (2 : ℕ) * log n := mod_cast h.bounded'.abs_pos_le ne
    obtain ⟨near, s⟩ := cross h (θ := 1) le_rfl h.level_le p (by rwa [mul_one])
    obtain ⟨near', s'⟩ := cross h (θ := 1) le_rfl le_rfl p (by rwa [mul_one])
    rw [mul_one] at near near'
    have k := sz.d2_add M c.b s.sized s'.sized (abs_form_sub_le near near' (k₂.trans (mod_cast h.large.trans n'.lt_two_pow_self.le)))
    rw [← d2_aut τ, aut_add, aut_add, aut_smul] at k
    have l := d2_fine_marks S (M.restrict (wholeLens (x ^ 7)⁻¹)) t a o (h.b_le.trans h.level_le) z
    refine (d2_triangle _ _ _).trans ((add_le_add ((d2_add_le _ _ _).trans l) ?_).trans ηx)
    rw [marks, marks, mark_restrict]; exact k
  · simp only [pair_smul_right _ _ t0, ← Finset.mul_expect]
    grw [k]
    calc _ = S.D * (3 * ((√t)⁻¹ * √d) + 6 * ((√t)⁻¹ * x⁻¹)) := by ring
      _ ≤ _ := by grw [ρ2, inv_sqrt_le_one, xε, show ρ ≤ ε by linarith]; linarith only

end FiniteCoverTheory.Generic.Descent
