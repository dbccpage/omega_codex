import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.RankStability
import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.Transfer

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

namespace Pretheory
variable {I : Index} {X : Primes} {T : Theory I X} {D : Div I X} {L L' Λ ε τ θ w u μ t : I.K} {n : I.N}

theorem Steady.kills {η ε' G w₁ u₁} (h : T.Steady D L w u η μ ε' G n) (hL : I.logU ≤ L) (le : L ≤ L') (pos : 0 < μ) (hu : u ∈ Set.Icc 0 1)
    (many : (4 * L').log ≤ D.s.logCard) (ht : I.logU ^ 18 * μ * L' ≤ t) (hw : t ≤ w) (hw₁ : w + 3 * t ≤ w₁)
    (hu₁ : u + (I.logU ^ 6)⁻¹ < u₁) (ξ) :
    ∀ᶠ p in (PrimeSet.window L').family.ae, ∃ N : I.Z, N ≠ 0 ∧ N.size < 2 * I.logU ^ 18 * μ * p.log ∧
      (∀ ξ ≥ 0, (T.marking₂ p none (-I.logU)).gap (N • T.loc.β t) (T.hat (T.piece D.B w₁ ξ u₁)) = 0) ∧
      (T.marking₂ p none (ξ + (L' / (I.logU ^ 68 * (L + 1))).log - D.s.logCard)).gap (N • T.loc.β t) (T.hat (T.piece D.B w₁ ξ u₁)) ≤
        I.logU⁻¹ * μ := by
  have big := I.large_logU.mono hL
  have R₀ := I.large_logU.pos
  have L₀ := big.pos
  have e : (I.logU ^ 6) ^ 3 = I.logU ^ 18 := by ring
  filter_upwards [T.ae_kills (b := I.logU ^ 18 * μ * L') (w := w₁) (ε := I.logU⁻¹ ^ 19) (I.large_logU.pow (n := 6) (by simp))
    (h.within big).large h.few (h.within big).below (hL.trans le) (by linarith [K.log_nonneg (a := L + 1) (by linarith)]) pos hu h.corank_le
    (by rw [e]) (by linarith) (by linarith) hu₁ (by positivity) ξ, Family.ae_mem _] with p ⟨N, k, deep⟩ mem
  have p₁ := PrimeSet.le_log (big.mono le) ((PrimeSet.mem_family _).1 mem)
  have b₀ : 0 < I.logU ^ 18 * μ * L' := by have := (big.mono le).pos; positivity
  have t₁ : t ≤ w₁ - I.logU ^ 18 * μ * L' := by linarith
  refine ⟨N, k.ne_zero, by grw [k.size_le, ← p₁]; linarith, fun ξ ξ₀ => le_antisymm ?_ (Rank.gap_nonneg ..), ?_⟩
  · grw [t₁]
    refine (k.vanish (by linarith) hu₁.le ?_).le
    have a := (L' / ((I.logU ^ 6) ^ 5 * (L + 1))).mul_log_le_logU 4
    have b := D.s.few_iff_mul_logCard_le.1 h.few 4
    push_cast at a b
    linarith [neg_abs_le (L' / ((I.logU ^ 6) ^ 5 * (L + 1))).log]
  · grw [t₁, deep _ (le_of_eq (by congr 3; field_simp))]
    exact le_of_eq (by field_simp)

theorem Steady.exists_flat {η Q} (h : T.Steady D L w u η μ ε I.logU n) (hL : I.logU ≤ L) (hε : ε ≤ 2⁻¹) (n₀ : 0 < n) (hQ : L + 1 ≤ Q)
    (hn : n.val ≤ Q) (hη : Q⁻¹ ≤ η / 4) (hμ : Q⁻¹ ≤ ε * μ) (hw : Q ^ 1000 ≤ w) (many : w.log ≤ D.s.logCard) (t₀ : 0 ≤ t)
    (ht : 4 * t ≤ η * w) : ∃ v ∈ Set.Ico (u + η / 2) (u + η), T.Flat D (w + 3 * t) v t μ ε ∧ n.val * (1 - 2 * ε) * μ ≤
      T.rk.gap (T.gen.β (w + 3 * t)) ((T.gen.β (w + 3 * t)).iInf n fun j => T.piece D.B (w + 3 * t) (j.val * I.logU) v) := by
  have big := I.large_logU.mono hL
  have L₀ := big.pos
  have Q₀ : 0 < Q := by linarith
  have Q₁ := inv_pos.2 Q₀
  have wide : (L + 1) ^ 10 ≤ w := (pow_le_pow_left₀ (by positivity) hQ 10).trans ((pow_le_pow_right₀ (by linarith) (by simp)).trans hw)
  have w₀ := (pow_pos Q₀ _).trans_le hw
  have w₁ := hw.trans (le_add_of_nonneg_right (b := 3 * t) (by positivity))
  clear hw
  have u₀ := h.le_level
  have u₁ := h.level_le
  have w₂ : 2 ≤ w := le_trans (by linarith [big.one_le]) ((le_self_pow₀ (by linarith) (by simp)).trans wide)
  obtain ⟨v, ⟨v₀, v₁⟩, sep⟩ := T.separated (u₀ := u + η / 2) ⟨(h.within big).large, (h.within big).below.mono hQ⟩ h.few (by linarith only [hL, hQ]) hn w₁
    ((K.log_le_log (by positivity) (by nlinarith only [w₂, ht, u₀, u₁, hε])).trans ((K.log_mul w₀ w₀).trans_le (by linarith only [many])))
    ⟨by linarith only [Q₁, hη, u₀, hε], by linarith only [Q₁, hη, u₁]⟩ I.large_logU.pos.le (by
      have a := Q.mul_log_le_logU 2000
      have b := D.s.few_iff_mul_logCard_le.1 h.few 2
      push_cast at a b
      linarith only [a, b, le_abs_self Q.log, K.log_nonneg (a := w + 3 * t) (by linarith only [w₂, t₀])])
  clear w₁
  have ge {w' u'} := h.le_corank (w' := w') (u' := u') big wide hε n₀
  have le {w' u'} := h.corank_le' (w' := w') (u' := u') big wide hε
  clear wide
  refine ⟨v, ⟨v₀, by linarith⟩, ⟨by linarith, le (by linarith) (by linarith), v + η / 8, by linarith,
    fun ξ w' k => ge ⟨by linarith [k.1], by linarith [k.2]⟩ ⟨by linarith, by linarith⟩ ξ⟩, ?_⟩
  have := (n.le_sum fun j _ => ge ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ _).trans sep
  nlinarith only [this, hμ, Q₁, N.one_le_val n₀]

theorem Steady.exists_reward {η v} (h : T.Steady D L w u η μ ε I.logU n) (hL : I.logU ^ (T.const + 23) ≤ L) (le : L ≤ L') (μ₀ : 0 < μ)
    (hε : ε ∈ Set.Icc I.logU⁻¹ 1) (hn : n.val ∈ Set.Icc (I.logU ^ (T.const + 22)) (L / I.logU / 6)) (many : (4 * L').log ≤ D.s.logCard)
    (hθ : 2 * I.logU ^ 18 * μ ≤ θ) (ht : 2 * θ * (L' + 1) ≤ t) (ht' : L + 1 ≤ t) (hw : t ≤ w) (hw' : 3 * t ≤ η * w)
    (hv : v ∈ Set.Ioo (u + (I.logU ^ 6)⁻¹) (u + η)) (flat : T.Flat D (w + 3 * t) v t μ ε) (sep : n.val * (1 - 2 * ε) * μ ≤
      T.rk.gap (T.gen.β (w + 3 * t)) ((T.gen.β (w + 3 * t)).iInf n fun j => T.piece D.B (w + 3 * t) (j.val * I.logU) v)) :
    ∃ ξ, (1 - 7 * ε) * μ ≤
      T.reward (.window L') θ (w + 3 * t) (ξ + (L' / (I.logU ^ 68 * (L + 1))).log - D.s.logCard) (T.piece D.B (w + 3 * t) ξ v) := by
  have R := I.large_logU
  have R₀ := R.pos
  have E : 2 * (3 * I.logU ^ T.const + I.logU + 1) ≤ I.logU ^ (T.const + 3) := by
    have a := R.mul_pow_le 12 (show T.const < T.const + 3 by simp)
    have b := R.mul_pow_le 8 (show 1 < T.const + 3 by omega)
    push_cast at a b
    linarith only [a, b, R.one_le]
  have C₀ := pow_pos R₀ T.const
  have L₂ : I.logU ^ T.const + I.logU ≤ L :=
    le_trans (by linarith only [E, C₀, R₀]) ((pow_le_pow_right₀ R.one_le (show T.const + 3 ≤ _ by simp)).trans hL)
  have L₁ : I.logU ≤ L := by linarith only [L₂, C₀]
  have big := R.mono L₁
  have g₀ : 0 < (I.logU ^ 6)⁻¹ := by positivity
  have θ₀ : 0 < 2 * I.logU ^ 18 * μ := by positivity
  have n₁ := (one_le_pow₀ R.one_le).trans hn.1
  have few := D.s.few_iff_mul_logCard_le.1 h.few 2
  push_cast at few
  have t₁ : 2 * (2 * I.logU ^ 18 * μ) * (L' + 1) ≤ t := by have := (big.mono le).pos; grw [hθ, ht]
  have kill {L₃} (k : L₃ ∈ Set.Icc L L') := h.kills L₁ k.1 μ₀ ⟨by linarith only [h.le_level, hε.2], by linarith only [h.level_le, hv.1, hv.2, g₀]⟩
    ((K.log_le_log (by linarith only [k.1, big.pos]) (by linarith only [k.2])).trans many) (by nlinarith only [t₁, θ₀, k.1, k.2, big.pos]) hw le_rfl hv.1
  have a := flat.transfer (n := n) (δ := -I.logU) θ₀ L₂ le t₁ ht' R₀.le (by have := hn.2; field_simp at this; nlinarith only [this, n₁, R₀])
    fun _ k => (kill k 0).mono fun _ => .imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩
  have b := h.mul_le_sum.trans (n.sum_mono (g := fun j => T.reward (.window L) 1 (w + 3 * t) (-I.logU) (T.piece D.B (w + 3 * t) (j.val * I.logU) v))
    fun j _ => (T.reward_anti_depth _ _ (T.piece_le_β ..) (by linarith only [few, R₀, mul_nonneg j.val_nonneg R₀.le])).trans <|
      T.reward_anti _ (fun p k => by linarith only [PrimeSet.log_le big k, ht', hw, big.pos]) (T.piece_le_β ..)
        (T.piece_mono _ _ (by linarith only [hw']) hv.2))
  have c : 2 * I.logU ^ 18 * μ * (3 * I.logU ^ T.const + I.logU + 1) ≤ n.val * ε * μ := by
    grw [← hε.1, ← hn.1]
    refine le_trans ?_ (le_of_eq (show I.logU ^ 18 * μ * I.logU ^ (T.const + 3) = _ by field_simp; ring))
    linear_combination I.logU ^ 18 * μ * E
  obtain ⟨j, -, best⟩ := n.range.exists_mean_le fun j =>
    T.reward (.window L') (2 * I.logU ^ 18 * μ) (w + 3 * t) (-I.logU) (T.piece D.B (w + 3 * t) (j.val * I.logU) v)
  replace best := (le_of_mul_le_mul_left (b := (1 - 5 * ε) * μ) (by rw [← N.sum]; linarith only [a, b, c, sep]) (one_pos.trans_le n₁)).trans best
  have thick := (PrimeSet.window L').family.mean_mono fun p _ => (T.marking₂ p none (-I.logU)).coker_le_of_dvd (w + 3 * t)
    (T.hat (T.piece D.B (w + 3 * t) (j.val * I.logU) v)) (p.pow_dvd_pow hθ) (p.pow_ne_zero θ)
  refine ⟨j.val * I.logU, le_of_add_le_add_right (a := 2 * ε * μ) (le_trans (le_of_eq (by ring))
    ((best.trans thick).trans (flat.reward_le (θ₀.le.trans hθ) ?_ ?_)))⟩
  · have := (L' / (I.logU ^ 68 * (L + 1))).mul_log_le_logU 2
    push_cast at this
    linarith only [this, few, mul_nonneg j.val_nonneg R₀.le, neg_abs_le (L' / (I.logU ^ 68 * (L + 1))).log]
  filter_upwards [kill ⟨le, le_rfl⟩ (j.val * I.logU), Family.ae_mem _] with p ⟨N, N₀, lt, _, k⟩ mem
  have := PrimeSet.log_le (big.mono le) ((PrimeSet.mem_family _).1 mem)
  exact ⟨by nlinarith only [this, ht, θ₀, hθ], N, N₀, lt.trans_le (mul_le_mul_of_nonneg_right hθ p.log_pos.le), k.trans (by grw [hε.1])⟩

theorem Primary.window (h : T.Primary L Λ ε τ) (hL : I.logU ^ (T.const + 71) ≤ L) (le : L ≤ L') (hε : ε ∈ Set.Icc I.logU⁻¹ 1000⁻¹)
    (τ₀ : 0 < τ) (Λ₀ : 0 ≤ Λ) (tame : ∀ k : ℕ, k * Λ ≤ I.logU) (hθ : L ^ 2 ≤ θ) :
    ∃ τ' > 0, T.Primary L' (Λ + 2 * L.log - L'.log) (350 * ε) τ' θ := by
  have R := I.large_logU
  have R₀ := R.pos
  have pw (C m : ℕ) (lt : m < T.const + 71) := (R.mul_pow_le C lt).trans hL
  have L₁ : I.logU ≤ L := by simpa using pw 1 1 (by omega)
  have big := R.mono L₁
  have L₀ := big.pos
  have L₀' := L₀.trans_le le
  have ε₀ := (inv_pos.2 R₀).trans_le hε.1
  have θ₁ := (one_le_pow₀ big.one_le).trans hθ
  have lg (a : I.K) := abs_le.1 (by simpa using a.mul_log_le_logU 1 : |a.log| ≤ I.logU)
  obtain ⟨n, n₁, n₂⟩ : ∃ n : I.N, n.val ∈ Set.Icc (I.logU ^ (T.const + 22)) (L / I.logU / 6) :=
    ⟨_, K.le_ceil _, (K.ceil_lt_add_one (by positivity)).le.trans (by
      rw [div_div, le_div_iff₀ (by positivity)]
      linear_combination (norm := (push_cast; ring_nf; rfl)) pw 12 (T.const + 23) (by omega) + 6 * I.logU * one_le_pow₀ (n := T.const + 22) R.one_le)⟩
  have n₀ := N.val_pos.1 ((pow_pos R₀ _).trans_le n₁)
  set t := 2 * θ * (L' + 1) with ht
  have t₁ : L + 1 ≤ t := by nlinarith only [ht, θ₁, le, L₀]
  have η₀ : 0 < I.logU⁻¹ ^ 5 := by positivity
  obtain ⟨Q, Q₁, Q₂, Q₃, Q₄⟩ := ((eventually_ge_atTop (L + 1)).and ((eventually_ge_atTop n.val).and
    ((eventually_ge_atTop (I.logU⁻¹ ^ 5 / 4)⁻¹).and (eventually_ge_atTop (50 * ε * (τ / I.logU ^ 3))⁻¹)))).exists
  obtain ⟨D, w, u, μ, k, hw, hμ, ⟨c₀, c₁⟩, -⟩ := h.exists_steady L₁ hε τ₀ (lg τ).1 (lg L).2 (by simpa [abs_of_nonneg Λ₀] using tame 1)
    (by rwa [abs_of_nonneg Λ₀]) I.logU (Q ^ 1000 ⊔ (L + 1) ^ 10 ⊔ t ⊔ 4 * L' ⊔ 4 * t / I.logU⁻¹ ^ 5) n₀
  simp only [sup_le_iff, div_le_iff₀' η₀] at hw
  obtain ⟨⟨⟨⟨w₁, w₂⟩, w₃⟩, w₄⟩, w₅⟩ := hw
  have μ₀ := lt_of_lt_of_le (by positivity) hμ
  have ε₂ : 50 * ε ≤ 2⁻¹ := by linarith only [hε.2]
  have many : w.log ≤ D.s.logCard := by linarith only [c₀, Λ₀]
  obtain ⟨v, ⟨v₀, v₁⟩, flat, sep⟩ := k.exists_flat L₁ ε₂ n₀ Q₁ Q₂ (inv_le_of_inv_le₀ (by positivity) Q₃)
    ((inv_le_of_inv_le₀ (by positivity) Q₄).trans (by grw [hμ])) w₁ many (by linarith only [t₁, L₀]) w₅
  obtain ⟨ξ, rew⟩ := k.exists_reward (θ := θ) (by simpa using pw 1 (T.const + 23) (by omega)) le μ₀ ⟨by linarith only [hε.1, ε₀], by linarith only [ε₂]⟩
    ⟨n₁, n₂⟩ ((K.log_le_log (by positivity) w₄).trans many) (by
      grw [show μ ≤ 4 * L by nlinarith only [k.rank_le big n₀, ε₂, μ₀, big.one_le], ← hθ]
      linear_combination (norm := (push_cast; ring_nf; rfl)) L * pw 8 18 (by omega)) le_rfl t₁ w₃ (by linarith only [w₅, t₁, L₀])
    ⟨lt_of_lt_of_le (by rw [add_lt_add_iff_left]; field_simp; linarith only [R.ofNat_le 3]) v₀, v₁⟩ flat sep
  refine ⟨μ, μ₀, (T.primary_of_leg (θ := θ) (k.within big) w₂ (k.inv_le big ε₂) (L₁.trans le) (one_pos.trans_le θ₁) (by linarith only [ht, w₃, t₁, L₀])
    (by linarith only [ht, t₁, L₀]) (by linarith only [v₀, η₀]) (k.corank_le ξ) (by positivity) rew ?_).mono ?_ (by linarith only) le_rfl⟩
  · have a := (L' / (I.logU ^ 68 * (L + 1))).mul_log_le_logU 8
    have b := D.s.few_iff_mul_logCard_le.1 k.few 8
    push_cast at a b
    linarith only [a, b, L₁, le, neg_abs_le (L' / (I.logU ^ 68 * (L + 1))).log]
  have : (I.logU ^ 68 * (L + 1) * (4 / (7 * (50 * ε))) * I.logU).log ≤ (L * L).log := K.log_le_log (by positivity) (by
    grw [← hε.1, show L + 1 ≤ 2 * L by linarith only [big.one_le]]
    field_simp
    have := pw 1 70 (by omega)
    push_cast at this
    linarith only [this, L₀])
  rw [K.log_mul (by positivity) R₀, K.log_mul (by positivity) (by positivity), K.log_mul L₀ L₀] at this
  rw [K.log_div L₀' (by positivity)]
  linarith only [this, c₁, R.log.ofNat_le 2]

end Pretheory
end FiniteCoverTheory.DivisibilityMarkings
