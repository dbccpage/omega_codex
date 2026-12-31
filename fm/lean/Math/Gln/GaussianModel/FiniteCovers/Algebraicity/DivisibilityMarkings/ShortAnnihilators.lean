import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.Basic

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

variable {I : Index} {X : Primes}

structure Pretheory.Kills (T : Pretheory I X) (D : Div I X) (p : I.P) (N : I.Z) (b w₀ u₀ Δ : I.K) : Prop where
  ne_zero : N ≠ 0
  size_le : N.size ≤ b
  whole {w u ξ δ ε : I.K} : w₀ ≤ w → u₀ ≤ u → 0 < ε → δ ≤ ξ + Δ + 2 * ε.log →
    (T.marking₂ p none δ).gap (N • T.loc.β (w - b)) (T.hat (T.piece D.B w ξ u)) ≤ ε * b
  part {w u ξ δ ε τ : I.K} (y : I.Z) : w₀ ≤ w → u₀ ≤ u → 0 < ε → δ ≤ ξ + Δ + 2 * ε.log → 0 ≤ τ → τ ≤ b → y.size + τ + b ≤ w →
    (T.marking₂ p none δ).gap ((N * y) • T.loc.β τ) (T.hat (T.piece D.B w ξ u)) ≤ ε * τ

theorem Pretheory.Kills.mono {T : Pretheory I X} {D p N} {b w₀ u₀ Δ w₁ u₁ Δ₁ : I.K} (h : T.Kills D p N b w₀ u₀ Δ) (hw : w₀ ≤ w₁)
    (hu : u₀ ≤ u₁) (hΔ : Δ₁ ≤ Δ) : T.Kills D p N b w₁ u₁ Δ₁ :=
  ⟨h.1, h.2, fun a b c d => h.whole (hw.trans a) (hu.trans b) c (by linarith),
    fun y a b c d => h.part y (hw.trans a) (hu.trans b) c (by linarith)⟩

theorem Model.chinese {M : Model I} {v N : I.Z} {w} (hv : v ≠ 0) (h : IsCoprime v N) (le : v.size + N.size ≤ w) :
    M.β w ≤ v • M.β (w - v.size) ⊔ N • M.β v.size := fun x hx => by
  obtain ⟨a, b, e⟩ := h
  obtain ⟨c, -, z, hz, k⟩ := M.divide hv (M.smul_mem (N := b) hx le_rfl)
  refine Noise.mem_sup.2 ⟨x - N • z, (M.mem_smul_β hv).2 ⟨sub_mem hx (M.smul_mem hz le), a • x + N • c, ?_⟩, _,
    Noise.smul_mem_smul N hz, by simp⟩
  linear_combination (norm := module) N • k - e • x

theorem Primes.exists_small (X : Primes) (I : Index) : ∃ p : I.P, p.Has X.Good ∧ ∀ R : I.K, R.Large → p.log < R := by
  obtain ⟨k, hk, good⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually X.eventually_good).exists
  refine ⟨.const I k hk, by simpa using good hk, fun R h => ?_⟩
  rw [P.log_const]
  exact (real_lt.2 (lt_add_one _)).trans_le (h.real_le _)

namespace Theory
variable (T : Theory I X) {D : Div I X} {p : I.P} {R L m μ b w₀ u₀ w u ε g H : I.K}

theorem exists_hull (p : I.P) (hg : g ∈ Set.Ioc 0 1) (hu : u₀ ∈ Set.Icc 0 1) (h : ∀ ξ, T.corank D.B w₀ ξ u₀ ≤ μ) :
    ∃ Y, T.rk.gap (T.gen.β w₀) Y ≤ 6 * p.log / g * μ ∧ ∀ ξ ∈ Set.Icc 0 p.log, Y ≤ T.piece D.B w₀ ξ (u₀ + 2 * g) := by
  obtain ⟨g₀, g₁⟩ := hg
  have p₀ := p.log_pos
  set n := (p.log / (g / 2)).ceil
  refine ⟨(T.gen.β w₀).iInf (n + 1) fun j => T.piece D.B w₀ (j.val * (g / 2)) u₀, ?_, fun ξ ⟨ξ₀, ξ₁⟩ => ?_⟩
  · refine (T.rk.gap_iInf_le _ _ _ _).trans ?_
    rw [Rank.gap_self, zero_add]
    refine ((n + 1).sum_le fun j _ => (T.gap_piece ..).trans_le (h _)).trans
      (mul_le_mul_of_nonneg_right ?_ ((T.corank_nonneg ..).trans (h 0)))
    have a : n.val < _ := K.ceil_lt_add_one (by positivity)
    have b := le_div_self p₀.le g₀ g₁
    push_cast
    linear_combination a + 4 * b + 4 * p.half_le_log
  · have a := (div_le_iff₀ (half_pos g₀)).1 (ξ / (g / 2)).le_ceil
    have b := (lt_div_iff₀ (half_pos g₀)).1 (sub_lt_iff_lt_add.2 (K.ceil_lt_add_one (a := ξ / (g / 2)) (by positivity)))
    have c : (1 + g)⁻¹ ≤ 1 - g / 2 := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith
    refine (Noise.iInf_le (j := (ξ / (g / 2)).ceil) _ (N.lt_add_one_iff.2 (K.ceil_le_iff.2 (le_trans (by gcongr) (K.le_ceil _))))).trans
      (T.piece_le_lower D (a := 1 + g) _ a (by positivity) ?_ hu.1 (by nlinarith [hu.2]))
    linarith [K.one_sub_inv_le_log (a := 1 + g) (by positivity)]

theorem exists_vector_of_hull {Y} (free : D.B.Free p none) (pos : 0 < H) (hH : 2 * H ≤ w₀) (small : T.rk.gap (T.gen.β w₀) Y ≤ H)
    (h : ∀ ξ ∈ Set.Icc 0 p.log, Y ≤ T.piece D.B w₀ ξ u₀) (lt : u₀ < u) (hw : w₀ ≤ w) {t} (t₀ : 0 ≤ t) (t₁ : t + 2 * H ≤ w) :
    ∃ n : I.Z, n ≠ 0 ∧ n.size ∈ Set.Icc t (t + 2 * H) ∧ T.IsVector D.B p none w u (n • Point.one I) := by
  obtain ⟨v, v₀, hv⟩ := Z.exists_size (le_min t₀ (sub_nonneg.2 hH))
  obtain ⟨v', v₀', hv'⟩ := Z.exists_size (sub_nonneg.2 (min_le_left t (w₀ - 2 * H)))
  obtain ⟨α, ne, holds, vec⟩ := T.exists_vector (t := w₀) (g := v • .id _) (Y := (T.gen.β (2 * H)).pull (v • .id _) Y)
    (w := .const _ (2 * H)) free lt (by simpa using Noise.pull_le) 0
    (fun ξ k σ _ => by rw [Noise.map_pull]; exact inf_le_right.trans (by simpa using h ξ (by simpa using k))) (by
      have := (T.rk.gap_mono (smul_β_le (N := v) (w := 2 * H) (by linarith [min_le_right t (w₀ - 2 * H)])) le_rfl).trans small
      rw [Noise.smul_def, Rank.gap_map_eq, T.rk.dim_β (by positivity)] at this
      linarith)
  have α₀ : α.val ≠ 0 := by simpa
  have := holds.size_le (.inl ne)
  refine ⟨v' * (v * α.val), by simp [*], ?_, ?_⟩
  · rw [Z.size_mul v₀' (mul_ne_zero v₀ α₀), Z.size_mul v₀ α₀]
    constructor <;> linarith [α.val.size_nonneg]
  · convert vec.smul (N := v') (t' := w) (by rcases min_cases t (w₀ - 2 * H) with k | k <;> linarith) using 1
    ext
    simp

theorem multiples_of_vectors {N : I.Z} (pos : 0 < H) (hN : N.size ≤ 2 * H) (vec : T.IsVector D.B p none w u (N • Point.one I))
    (h : ∀ t ≥ 0, t + 2 * H ≤ w → ∃ n : I.Z, n ≠ 0 ∧ n.size ∈ Set.Icc t (t + 2 * H) ∧ T.IsVector D.B p none w u (n • Point.one I))
    {y : I.Z} (hy : y.size ≤ w) : T.IsVector D.B p none (w + 5 * H) u ((N * y) • Point.one I) := by
  refine ⟨vec.free, fun τ τ₀ => le_antisymm (le_of_forall_pos_le_add fun ε ε₀ => ?_) (T.vectors.lack_nonneg _ _ _ _ vec.free)⟩
  have w₀ := y.size_nonneg.trans hy
  obtain ⟨s, mem, le⟩ := Z.exists_family w₀ (lt_add_of_pos_right w pos)
  set f := fun y : I.Z => T.lack D.B p none (w + 5 * H + τ) u τ ((N * y) • Point.one I)
  have hf : Internal f := (T.vectors.internal_lack _ _ _ vec.free).comp (by fun_prop)
  obtain ⟨c, c₀, hc⟩ := exists_pos_mul_lt ε₀ w
  obtain ⟨z, hz, best⟩ := s.exists_max fun y => f y - c * y.size
  suffices f z = 0 by
    change f y ≤ _
    nlinarith [best y (mem y hy), z.size_nonneg]
  rcases le_total z.size (3 * H) with short | long
  · simpa [f, smul_smul, mul_comm z] using (vec.smul (N := z) (t' := w + 5 * H) (by linarith)).lack τ τ₀
  obtain ⟨n, n₀, ⟨n₁, n₂⟩, v⟩ := h (z.size - 3 * H) (by linarith) (by linarith [le z hz])
  have r := Z.size_rem_le z n₀
  have q : (z.quo n).size ≤ 3 * H := Z.size_quo_le (by positivity) (by linarith)
  have a := (v.smul (N := N * z.quo n) (t' := w + 5 * H) (by linarith [N.size_mul_le (z.quo n)])).lack τ τ₀
  have b := T.vectors.lack_add (w + 5 * H + τ) u τ ((N * z.quo n) • n • Point.one I) ((N * z.rem n) • Point.one I) vec.free
  rw [a, zero_add, smul_smul, ← add_smul, show N * z.quo n * n + N * z.rem n = N * z by linear_combination N * z.quo_add_rem n] at b
  change f z ≤ f (z.rem n) at b
  nlinarith [best _ (mem (z.rem n) (by linarith [le z hz]))]

theorem gap_le_of_vector {n : I.Z} {τ ξ δ} (hR : R.Large) (vec : T.IsVector D.B p none (w - τ) u₀ (n • Point.one I)) (hu₀ : 0 ≤ u₀)
    (τ₀ : 0 ≤ τ) (le : τ + n.size ≤ w) (hu : u₀ + R⁻¹ / 5 ≤ u) (pos : 0 < ε)
    (hδ : δ ≤ ξ + ((p.log / R ^ 4).log - D.B.logConductor p) + 2 * ε.log) :
    (T.marking₂ p none δ).gap (n • T.loc.β τ) (T.hat (T.piece D.B w ξ u)) ≤ ε * τ := by
  rcases le_or_gt 1 ε with big | small
  · exact (Rank.gap_le_dim ..).trans ((Rank.dim_map_le ..).trans ((Rank.dim_β _ τ₀).trans_le (le_mul_of_one_le_left τ₀ big)))
  have R₀ := hR.pos
  have R₁ := hR.one_le
  have p₀ := p.log_pos
  have g₁ : R⁻¹ / 5 ≤ u - u₀ := by linarith
  have g₀ : 0 < u - u₀ := lt_of_lt_of_le (by positivity) g₁
  have C : (125 * (T.const + 1) ^ 2 : I.K) ≤ R := mod_cast hR _
  have := vec.depth (t' := w) (σ := 1) (ξ := ξ) (δ := δ) (ε := ε / (T.const + 1) * (R⁻¹ / 5)) τ₀ (by simp) g₀ (by positivity) ?_ ?_
  · simp only [Noise.map_hom_int, Point.val_smul, Point.val_one, mul_one, Marking.turn_one, add_sub_cancel, Option.map_none] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ τ₀)
    field_simp
    nlinarith [T.const.cast_nonneg (α := I.K)]
  · rw [T.piece_eq_box]
    · simpa [Noise.map_hom_int] using smul_β_le le
    refine lt_add_of_nonneg_of_lt hu₀ ?_
    rw [Marking.turn_down, Marking.dvd_down, one_lt_div (by positivity)]
    exact (mul_lt_of_lt_one_left (by positivity) ((div_le_self pos.le (by simp)).trans_lt small)).trans_le g₁
  · have : (p.log / R ^ 4 * ε ^ 2).log ≤ ((ε / (T.const + 1) * (R⁻¹ / 5)) ^ 2 * (u - u₀) * p.log).log := by
      refine K.log_le_log (by positivity) ?_
      grw [← g₁]
      field_simp
      linarith
    rw [K.log_mul (by positivity) (by positivity), K.log_pow pos] at this
    push_cast at this
    linarith

theorem onto_of_vanish {v N : I.Z} {K : T.gen.Noise (int I)} (hK : K ≤ T.gen.β w) (hv : v ≠ 0) (cop : IsCoprime v N)
    (le : v.size + N.size ≤ w) (h : ∀ ε > 0, ∃ δ, (T.marking₂ p none δ).gap (N • T.loc.β v.size) (T.hat K) ≤ ε * b) (δ) :
    (T.marking₂ p none δ).gap (T.loc.β w) (v • T.loc.β (w - v.size) ⊔ T.hat K) ≤ 0 := le_of_forall_pos_le_add fun ε pos => by
  obtain ⟨c, c₀, hc⟩ := exists_pos_mul_lt pos b
  obtain ⟨δ', h₁⟩ := h c c₀
  have h₂ := T.image_mono p none (N • T.loc.β v.size) K (min_le_right δ δ')
  have h₃ := T.coker_anti p none (v • T.loc.β (w - v.size) ⊔ T.hat K) (Y := T.gen.β w)
    (by simpa using ⟨smul_β_le (by simp), T.hat_le_β hK⟩) (min_le_left δ δ')
  have h₄ := ((T.marking₂ p none (min δ δ')).gap_mono (chinese hv cop le) le_rfl).trans
    (Rank.gap_sup_sup _ _ _ (v • T.loc.β (w - v.size)) (T.hat K))
  simp only [T.hat_beta, Rank.gap_self] at h₃ h₄
  linarith

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Pretheory.Kills.generates {T : Theory I X} {N Δ t} (h : T.Kills D p N b w₀ u₀ Δ) (t₀ : 0 ≤ t) :
    ∃ v : I.Z, v ≠ 0 ∧ v.size = t ∧ ∀ w ξ u, w₀ ≤ w → t + b ≤ w → u₀ ≤ u → T.gen.β w ≤ v • T.gen.β (w - t) ⊔ T.piece D.B w ξ u := by
  obtain ⟨v, v₀, rfl, cop, -⟩ := Z.exists_coprime h.ne_zero D.s t₀
  refine ⟨v, v₀, rfl, fun w ξ u hw le hu => ?_⟩
  rw [T.le_iff_gap, ← T.gap_β_hat p none 0 (sup_le (smul_β_le (by simp)) (T.piece_le_β ..))]
  refine le_trans (Rank.gap_mono _ le_rfl (le_trans (by simp) (T.le_hat_sup ..))) (T.onto_of_vanish (T.piece_le_β D w ξ u) v₀ cop
    (by linarith [h.size_le]) (fun ε pos => ⟨ξ + Δ + 2 * ε.log, le_trans ?_ (h.whole (ξ := ξ) hw hu pos le_rfl)⟩) 0)
  gcongr
  linarith

theorem exists_kills (hR : R.Large) (good : p.Has X.Good) (free : p ∉ D.s) (pos : 0 < μ) (hu : u₀ ∈ Set.Icc 0 1)
    (h : ∀ ξ, T.corank D.B w₀ ξ u₀ ≤ μ) (hb : R ^ 2 * μ * p.log ≤ b) (hw : b ≤ w₀) :
    ∃ N, T.Kills D p N b (w₀ + 2 * b) (u₀ + R⁻¹) ((p.log / R ^ 4).log - D.B.logConductor p) := by
  have R₀ := hR.pos
  have R₁ := hR.ofNat_le 300
  have p₀ := p.log_pos
  have b₀ : 0 < b := lt_of_lt_of_le (by positivity) hb
  have g₀ : 0 < R⁻¹ / 5 := by positivity
  obtain ⟨Y, small, hY⟩ := T.exists_hull p ⟨g₀, by linarith [inv_le_one_of_one_le₀ hR.one_le]⟩ hu h
  have vecs {w} := T.exists_vector_of_hull (w := w) (H := b / 10) (u := u₀ + 3 * (R⁻¹ / 5)) ⟨good, fun _ => free, .inl rfl⟩ (by positivity)
    (by linarith) (small.trans (by grw [← hb]; field_simp; linarith)) hY (by linarith)
  obtain ⟨N, N₀, ⟨-, N₁⟩, vec⟩ := vecs le_rfl le_rfl (by linarith)
  set Δ := (p.log / R ^ 4).log - D.B.logConductor p
  have part {w u ξ δ ε τ : I.K} (y : I.Z) (hw : w₀ + τ + b / 2 ≤ w) (hu' : u₀ + 4 * (R⁻¹ / 5) ≤ u) (ε₀ : 0 < ε)
      (hδ : δ ≤ ξ + Δ + 2 * ε.log) (τ₀ : 0 ≤ τ) (hy : y.size + τ + b / 2 ≤ w) :
      (T.marking₂ p none δ).gap ((N * y) • T.loc.β τ) (T.hat (T.piece D.B w ξ u)) ≤ ε * τ := by
    have := T.multiples_of_vectors (w := w - τ - b / 2) (H := b / 10) (y := y) (by positivity) (by linarith) (vec.mono (by linarith) le_rfl)
      (fun t a b => vecs (by linarith) a b) (by linarith)
    exact T.gap_le_of_vector hR (this.mono (by linarith) le_rfl) (by linarith [hu.1]) τ₀ (by linarith [N.size_mul_le y]) (by linarith) ε₀ hδ
  refine ⟨N, N₀, by linarith, fun {w u ξ δ ε} hw' hu' ε₀ hδ => ?_,
    fun y a b c d e f g => part y (by linarith) (by linarith) c d e (by linarith)⟩
  obtain ⟨v, v₀, hv, cop, -⟩ := Z.exists_coprime N₀ D.s (t := w - b) (by linarith)
  set K := T.piece D.B (w - b / 2) ξ (u₀ + 4 * (R⁻¹ / 5))
  have onto := T.onto_of_vanish (p := p) (b := w - b) (K := K) (T.piece_le_β ..) v₀ cop (by linarith) (fun ε ε₀ => ⟨ξ + Δ + 2 * ε.log, ?_⟩) δ
  · have a := part (w := w) (u := u) (τ := w - b / 2 - v.size) v (by linarith) (by linarith) ε₀ hδ (by linarith) (by linarith)
    have c := (T.marking₂ p none δ).gap_of_le (T.smul_hat_le (N := N) (Y := K) (T.smul_piece_le D.B ξ (t' := w) (u' := u) (by linarith) (by linarith)))
    grw [Rank.gap_triangle _ _ (N • (v • T.loc.β (w - b / 2 - v.size) ⊔ T.hat K)), Rank.gap_smul_le, Noise.smul_sup, Rank.gap_sup_le,
      smul_smul, a, c, show w - b ≤ w - b / 2 by linarith, onto]
    nlinarith
  · set n := ((w - b) / b).ceil
    have n₀ : 0 < n.val := Index.N.val_pos.2 (Index.K.ceil_pos (div_pos (by linarith) b₀))
    obtain ⟨τ, e⟩ : ∃ τ, n.val * τ = w - b := ⟨_, mul_div_cancel₀ _ n₀.ne'⟩
    have τ₀ : 0 ≤ τ := by nlinarith
    have τ₁ : τ ≤ b := by have : _ ≤ n.val * b := (div_le_iff₀ b₀).1 (Index.K.le_ceil _); nlinarith
    have := n.le_add_mul (fun j => (T.marking₂ p none (ξ + Δ + 2 * ε.log)).gap (N • T.loc.β (j.val * τ)) (T.hat K)) (c := ε * τ) fun j lt => by
      obtain ⟨y, y₀, hy⟩ := Z.exists_size (mul_nonneg j.val_nonneg τ₀)
      have := mul_le_mul_of_nonneg_right (Index.N.val_add_one_le lt) τ₀
      grw [β_le_smul_sup (w := (j + 1).val * τ) (w' := τ) y₀ (by push_cast; linarith) hy.le, Noise.smul_sup, Rank.gap_sup_le, smul_smul,
        part y (by linarith) le_rfl ε₀ le_rfl τ₀ (by linarith), add_comm]
    simp only [e, Index.N.val_zero, zero_mul, β_nonpos le_rfl, Noise.smul_bot, Rank.bot_gap] at this
    rw [hv]
    linear_combination this + ε * e

theorem ae_kills (hR : R.Large) (large : ∀ p ∈ D.s, p.log.Large) (few : D.s.IsSparsePrimeSet) (hm : D.Below m) (hL : I.logU ≤ L)
    (many : (4 * L).log ≤ m.log + D.s.logCard) (pos : 0 < μ) (hu : u₀ ∈ Set.Icc 0 1) (h : ∀ ξ, T.corank D.B w₀ ξ u₀ ≤ μ)
    (hb : R ^ 3 * μ * L ≤ b) (hw₀ : b ≤ w₀) (hw : w₀ + 3 * b ≤ w) (lt : u₀ + R⁻¹ < u) (hε : 0 < ε) (ξ : I.K) :
    ∀ᶠ p in (PrimeSet.window L).family.ae, ∃ N, T.Kills D p N b (w₀ + 2 * b) (u₀ + R⁻¹) ((L / (R ^ 5 * m)).log - D.s.logCard) ∧
      ∀ δ ≤ ξ + (ε ^ 2 * L / (R ^ 5 * m)).log - D.s.logCard,
        (T.marking₂ p none δ).gap (N • T.loc.β (w - b)) (T.hat (T.piece D.B w ξ u)) ≤ ε * R ^ 3 * μ := by
  have R₀ := hR.pos
  have R₂ := hR.ofNat_le 2
  have m₀ := hm.pos
  have big := I.large_logU.mono hL
  have L₀ := big.pos
  have L₁ := big.one_le
  have c₀ : 0 < R ^ 3 * μ := by positivity
  have c₁ : R ^ 3 * μ ≤ b := by nlinarith
  obtain ⟨q, good, small⟩ := X.exists_small I
  obtain ⟨_, k⟩ := T.exists_kills (b := R ^ 3 * μ) hR good (fun k => (small _ (large q k)).false) pos hu h
    (by grw [small R hR]; linarith) (by linarith)
  obtain ⟨v, -, hv, onto⟩ := k.generates (t := w - b - R ^ 3 * μ) (by linarith)
  specialize onto (w - b) ξ _ (by linarith) (by linarith) le_rfl
  rw [sub_sub_cancel] at onto
  set δ := ξ + (ε ^ 2 * L / (R ^ 5 * m)).log - D.s.logCard with hδ
  have ht := (T.ht_piece D.B (w - b) ξ (u₀ + R⁻¹)).vanish' (ξ' := δ + (PrimeSet.window L).logCard) fun c _ => by
    have a := c.mul_log_le_logU 6
    have b := (ε ^ 2 * L / (R ^ 5 * m)).mul_log_le_logU 6
    have d := D.s.few_iff_mul_logCard_le.1 few 6
    push_cast at a b d
    linarith [PrimeSet.half_le_logCard big, le_abs_self c.log, neg_abs_le (ε ^ 2 * L / (R ^ 5 * m)).log]
  filter_upwards [(Family.ae_iff _).2 (((Pretheory.Typical.β (R ^ 3 * μ)).smul v).sup ht.typical).same,
    PrimeSet.ae_notMem _ (PrimeSet.not_isSparsePrimeSet_window hL) few, Family.ae_mem _] with p same free mem
  rw [PrimeSet.mem_family] at mem
  have p₀ := p.log_pos
  have p₁ := PrimeSet.le_log big mem
  have p₂ := PrimeSet.log_le big mem
  obtain ⟨N, k⟩ := T.exists_kills (b := b) hR (PrimeSet.has_of_mem big mem X.eventually_good) free pos hu h
    (by grw [← hb, show p.log ≤ R * L by nlinarith]; linarith) hw₀
  replace k := k.mono (Δ₁ := (L / (R ^ 5 * m)).log - D.s.logCard) le_rfl le_rfl (by
    have a := hm.logConductor_le (p := p) ((K.log_le_log (add_pos I.large_logU.pos p₀) (by linarith)).trans many)
    have : (L / (R ^ 5 * m) * (2 * m)).log ≤ (p.log / R ^ 4).log := K.log_le_log (by positivity) (by field_simp; nlinarith)
    rw [K.log_mul (by positivity) (by positivity)] at this
    linarith)
  refine ⟨N, k, fun δ' le => (T.image_mono _ _ _ _ le).trans ?_⟩
  have a := k.part (w := w) (u := u) (ξ := ξ) (δ := δ) v (by linarith) lt.le hε (by
    rw [hδ, mul_div_assoc, K.log_mul (by positivity) (by positivity), K.log_pow hε]
    push_cast
    linarith) c₀.le c₁ (by linarith)
  have c := (T.marking₂ p none δ).gap_of_le (T.smul_hat_le (T.smul_piece_le D.B ξ (N := N) (t := w - b) (t' := w) (by linarith [k.size_le]) lt))
  have d := (Rank.Same.rfl.gap_eq (same none δ le_rfl)).symm.trans (Rank.gap_of_le _ (T.hat_mono onto))
  rw [T.hat_beta] at d
  grw [Rank.gap_triangle _ _ (N • (v • T.loc.β (R ^ 3 * μ) ⊔ T.hat (T.piece D.B (w - b) ξ (u₀ + R⁻¹)))), Rank.gap_smul_le,
    Noise.smul_sup, Rank.gap_sup_le, smul_smul, a, c, d]
  linarith

end Theory

theorem Pretheory.Kills.vanish {T : Theory I X} {D p N} {b w₀ u₀ Δ w u ξ δ : I.K} (h : T.Kills D p N b w₀ u₀ Δ) (hw : w₀ ≤ w)
    (hu : u₀ ≤ u) (le : δ + I.logU / 2 ≤ ξ + Δ) : (T.marking₂ p none δ).gap (N • T.loc.β (w - b)) (T.hat (T.piece D.B w ξ u)) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε pos => ?_) (Rank.gap_nonneg ..)
  obtain ⟨c, c₀, hc⟩ := exists_pos_mul_lt pos b
  have := c.mul_log_le_logU 4
  push_cast at this
  exact (h.whole hw hu c₀ (by linarith [neg_abs_le c.log])).trans (by linarith)

end FiniteCoverTheory.DivisibilityMarkings
