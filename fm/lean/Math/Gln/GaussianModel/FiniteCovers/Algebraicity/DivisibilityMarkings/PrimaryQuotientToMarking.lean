import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.RankStability
import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.SmallConductor

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

namespace Pretheory
variable {I : Index} {X : Primes} {T : Theory I X} {D : Div I X} {L R ε τ η w u μ G : I.K} {n : I.N}

set_option maxHeartbeats 1000000

theorem Steady.le_rank (h : T.Steady D L w u (R⁻¹ ^ 5) μ ε G n) (hL : I.logU ≤ L) (hR : R.Large) (hε : ε ≤ 2⁻¹) (n₀ : 0 < n) (μ₀ : 0 < μ)
    (wide : (L + 1) ^ 10 ≤ w) (hw : 8 * R ^ 23 * L ≤ w) (card : D.s.logCard ∈ Set.Icc (8 : I.K).log (R ^ 2 * w / L).log) :
    R⁻¹ ^ 100 ≤ μ := by
  have big := I.large_logU.mono hL
  have L₀ := big.pos
  have L₁ := big.one_le
  have R₀ := hR.pos
  have w₁ : L + 1 ≤ w := (le_self_pow₀ (by linarith only [L₀]) (by simp)).trans wide
  have w₀ : 0 < w := by linarith only [w₁, L₀]
  have η₀ : 0 < R⁻¹ ^ 5 := by positivity
  have η₁ : R⁻¹ ^ 5 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR.one_le)
  have g₀ : 0 < (R ^ 6)⁻¹ := by positivity
  have u₀ : 2⁻¹ ≤ u := by linarith only [h.le_level, hε]
  have b₀ : 0 < R ^ 13 * μ := by positivity
  have b₁ : 2 * (R ^ 13 * μ) ≤ R⁻¹ ^ 5 * w := by
    grw [← hw, show μ ≤ 4 * L by nlinarith only [h.rank_le big n₀, hε, μ₀, L₁]]
    field_simp
    linarith only [one_le_pow₀ (n := 5) hR.one_le]
  obtain ⟨q, good, small⟩ := X.exists_small I
  have free : q ∉ D.s := fun k => (small _ ((h.within big).large q k)).false
  obtain ⟨N, k⟩ := T.exists_kills (b := R ^ 13 * μ) (hR.pow (n := 6) (by simp)) good free μ₀
    ⟨by linarith only [u₀], by linarith only [h.level_le, η₀]⟩ h.corank_le (by grw [small R hR]; linarith only) (by nlinarith only [b₀, b₁, η₁, w₀])
  set w' := (1 + R⁻¹ ^ 5) * w with hw'
  set u' := u + (R ^ 6)⁻¹
  have u₁ : 2⁻¹ ≤ u' := u₀.trans (le_add_of_nonneg_right g₀.le)
  have le : w ≤ w' - R ^ 13 * μ := by linarith only [hw', b₀, b₁]
  have below := (h.within big).below
  have image := k.whole (w := w') (ξ := 0) (δ := (R ^ 60 * w)⁻¹.log) (ε := R⁻¹ ^ 14) (by linarith only [hw', b₁]) le_rfl (by positivity) (by
    have q₀ := q.log_pos
    have a := below.logConductor_le (p := q) (by
      grw [← card.1, ← K.log_mul (by positivity) (by simp)]
      exact K.log_le_log (add_pos I.large_logU.pos q₀) (by linarith only [hL, small L big, L₀]))
    have : ((R ^ 60 * w)⁻¹ * (2 * (L + 1)) * (R ^ 2 * w / L)).log ≤ (q.log / (R ^ 6) ^ 4 * R⁻¹ ^ 14 * R⁻¹ ^ 14).log :=
      K.log_le_log (by positivity) (by
        grw [← q.half_le_log]
        field_simp
        nlinarith only [(hR.pow (n := 6) (by simp)).ofNat_le 8, L₁])
    rw [K.log_mul, K.log_mul, K.log_mul (b := R⁻¹ ^ 14), K.log_mul (b := R⁻¹ ^ 14)] at this <;> try positivity
    linarith only [this, a, card.2])
  have coker := T.bezout_at (w' := w') (u := u') (ξ := 0) (Δ := (R ^ 60 * w)⁻¹) (below.mono (w₁.trans le)) k.ne_zero (by linarith only [k.size_le])
    (by linarith only [u₁]) ((K.log_le_log (by positivity) (by grw [← u₁]; norm_num)).trans card.1) free (by positivity) (zero_add _).le
  have fall : T.h1 D.B (w' - R ^ 13 * μ) u' - T.h1 D.B w' u' ≤ R ^ 13 * μ * μ / (R⁻¹ ^ 5 * w) := by
    have := T.h1_sub_le (below.mono w₁) le (sub_le_self _ b₀.le) u'
    rw [sub_sub_cancel] at this
    grw [(T.h1_le_corank D w 0 (u := u') (by linarith only [u₁])).trans (h.corank_le' big wide hε le_rfl (lt_add_of_pos_right _ g₀) 0)] at this
    rwa [le_div_iff₀' (by positivity), show R⁻¹ ^ 5 * w = w' - w by rw [hw']; ring]
  have rank := h.le_corank big wide hε n₀ (w' := w') (u' := u') ⟨by linarith only [le, b₀], le_rfl⟩
    ⟨le_add_of_nonneg_right g₀.le, (add_lt_add_iff_left u).2 (by field_simp; linarith only [hR.ofNat_le 2])⟩ 0
  grw [← T.gap_hat_piece D q none (R ^ 60 * w)⁻¹.log, Rank.gap_triangle _ _ (N • T.loc.β (w' - R ^ 13 * μ) ⊔ T.hat (T.piece D.B w' 0 u')),
    Rank.gap_sup_le, Rank.gap_self, image, coker, fall, ← u₁, show (2 / 2⁻¹ : I.K) ≤ R ^ 60 * w by
      nlinarith only [(hR.pow (n := 60) (by simp)).ofNat_le 4, w₁, L₀]] at rank
  have : (1 - ε) * μ ≤ (2 * R ^ 78 * μ + R⁻¹) * μ := rank.trans_eq (by field_simp; ring)
  have a := hR.mul_pow_le 8 (show 78 < 100 by simp)
  push_cast at a
  rw [inv_pow, inv_le_iff_one_le_mul₀' (by positivity)]
  nlinarith only [le_of_mul_le_mul_right this μ₀, a, hε, μ₀, inv_anti₀ four_pos (hR.ofNat_le 4)]

theorem Steady.primary {δ w' u'} (h : T.Steady D L w u η μ ε G 1) (hL : L.Large) (hε : ε ≤ 2⁻¹) (wide : (L + 1) ^ 10 ≤ w) (n₀ : 0 < n)
    (hw : w' ∈ Set.Icc (w + n.val * (L + 1)) ((1 + η) * w)) (hu : u' ∈ Set.Ioc u (u + η)) (hδ : δ ≤ -D.s.logCard + n.val.log) :
    (PrimeSet.window L).family.mean (fun p => (T.marking₂ p none δ).gap (p.pow n.val • T.loc.β w) (T.hat (T.piece D.B w' 0 u'))) ≤ ε * μ := by
  have w₁ : L + 1 ≤ w := (le_self_pow₀ (by linarith only [hL.pos]) (by simp)).trans wide
  have le {w' u'} := h.corank_le' (w' := w') (u' := u') hL wide hε
  clear wide
  refine (Family.mean_mono _ (g := fun p => μ - (T.marking₂ p none (-D.s.logCard)).coker ((1 + η) * w) (p.pow 1)
    (T.hat (T.piece D.B ((1 + η) * w) 0 (u + η)))) fun p mem => ?_).trans ?_
  · have p₁ := PrimeSet.log_le hL ((PrimeSet.mem_family _).1 mem)
    have size := (p.size_pow zero_le_one).trans (one_mul _)
    obtain ⟨c, e⟩ : (p.pow 1).npow n ∣ p.pow n.val := n.induction (P := fun n => (p.pow 1).npow n ∣ p.pow n.val) (by simp) fun j _ k => by
      simpa [Z.npow_succ] using (mul_dvd_mul_right k _).trans (p.pow_mul_dvd j.val_nonneg zero_le_one)
    have : c.size = 0 := by
      have := p.size_pow n.val_nonneg
      have ne := e ▸ p.pow_ne_zero n.val
      simpa [e, Z.size_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne), size] using this
    grw [e, mul_smul, smul_β_le (N := c) (w := w) (w' := w) (by simp [this])]
    refine T.gap_npow_le n₀ le_rfl (by nlinarith [hw.1, n.val_nonneg]) hu.1 hδ fun w₁ u₁ a b c d => ?_
    have := (T.marking₂ p none (-D.s.logCard)).coker_add_gap (w₁ + (p.pow 1).size) (p.pow 1) (T.hat (T.piece D.B (w₁ + (p.pow 1).size) 0 u₁))
    rw [add_sub_cancel_right, T.gap_hat_piece] at this
    have p₀ := p.log_pos
    linarith [le (w' := w₁ + (p.pow 1).size) (by linarith) c 0, (T.marking₂ p none (-D.s.logCard)).coker_le_of_le (w := w₁ + (p.pow 1).size)
      (p.pow_ne_zero 1) (by linarith) (T.hat_le_β (T.piece_le_β ..)) (T.hat_mono (T.piece_mono D.B 0 (b.trans hw.2) (d.trans_le hu.2)))]
  have := h.mul_le_sum
  rw [← zero_add (1 : I.N), N.sum_succ _] at this
  simp only [N.sum_zero, N.val_zero, zero_mul, zero_sub, zero_add, N.val_one, reward] at this
  rw [Family.mean_sub _, Family.mean_const]
  linarith

theorem Primary.exists_leg {P : I.N} {W ε' : I.K} (h : T.Primary P.val (R / P.val).log ε τ) (hP : I.logU ^ 11 ≤ P.val ^ 10) (hR : R.Large)
    (mild : ∀ n : ℕ, R ^ n ≤ P.val) (hε : ε ∈ Set.Icc R⁻¹ 1000⁻¹) (le : 100 * ε ≤ ε') (τ₀ : 0 < τ) (hτ : -R ≤ τ.log) (lg : P.val.log ≤ R)
    (W₁ : 1 ≤ W) (hW : P.val ^ 3 ≤ W.log ^ 4) : Nonempty (Leg T ε') := by
  have R₀ := hR.pos
  have hL : I.logU ≤ P.val := le_of_pow_le_pow_left₀ (n := 10) (by simp) P.val_nonneg ((pow_le_pow_right₀ I.large_logU.one_le (by simp)).trans hP)
  have big := I.large_logU.mono hL
  have P₀ := big.pos
  have ε₀ := (inv_pos.2 R₀).trans_le hε.1
  have ε₂ : 50 * ε ≤ 2⁻¹ := by linarith only [hε.2]
  have η₀ : 0 < R⁻¹ ^ 5 := by positivity
  obtain ⟨D, w, u, μ, k, hw, hμ, ⟨c₀, c₁⟩, h1⟩ := h.exists_steady hL hε τ₀ hτ lg (by
    rw [K.log_div R₀ P₀]
    exact abs_sub_le_of_nonneg_of_le hR.log.pos.le (by linarith only [K.log_le_sub_one R₀]) big.log.pos.le lg) (K.mul_log_le_logU _) 0
    (W ⊔ (P.val + 1) ^ 10 ⊔ 8 * R ^ 23 * P.val ⊔ P.val ^ 4 / R⁻¹ ^ 5 ⊔ (8 * P.val) ^ 2) one_pos
  simp only [sup_le_iff, div_le_iff₀' η₀] at hw
  obtain ⟨⟨⟨⟨w₁, w₂⟩, w₃⟩, w₄⟩, w₅⟩ := hw
  have w₀ := one_pos.trans_le (W₁.trans w₁)
  have μ₀ := lt_of_lt_of_le (by positivity) hμ
  have few : D.s.logCard ≤ (R ^ 2 * w / P.val).log := by
    rw [show R ^ 2 * w / P.val = w * (R / P.val) * R by ring, K.log_mul (by positivity) R₀, K.log_mul w₀ (by positivity)]
    linarith only [c₁, hR.log.ofNat_le 2]
  have many : (8 : I.K).log ≤ D.s.logCard ∧ w.log ≤ 2 * D.s.logCard := by
    have := K.log_le_log (by positivity) w₅
    rw [K.log_pow (by positivity), K.log_mul (by simp) P₀] at this
    rw [K.log_div R₀ P₀] at c₀
    push_cast at this
    constructor <;> linarith only [this, c₀, hR.log.pos, big.log.pos, K.log_nonneg (a := (8 : I.K)) (by simp)]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (R ^ 5) ^ 100 := ⟨_, rfl⟩
  have pw (C m : ℕ) (lt : m < 5 * 100) : C * R ^ m ≤ ℓ := by rw [hℓ, ← pow_mul]; exact hR.mul_pow_le C lt
  have ℓ₀ : 0 < ℓ := by rw [hℓ]; positivity
  have few' : D.s.logCard ≤ (ℓ * w / P.val).log := by grw [few, show R ^ 2 ≤ ℓ by simpa using pw 1 2 (by simp)]
  have P₄ := pow_pos P₀ 4
  have hw' : w + P.val ^ 4 ∈ Set.Icc w ((1 + R⁻¹ ^ 5) * w) := ⟨by linarith only [P₄], by linarith only [w₄]⟩
  have ge := k.le_corank big w₂ ε₂ one_pos hw' (u' := u + R⁻¹ ^ 5 / 2) ⟨by linarith only [η₀], by linarith only [η₀]⟩ 0
  have inv (m : ℕ) (lt : m < 5 * 100) : ℓ⁻¹ ≤ R⁻¹ ^ m / 2 := (inv_anti₀ (by positivity) (pw 2 m lt)).trans_eq (by simp [div_eq_mul_inv])
  let L : MarkedPrimeParameters I X := ⟨P.val, ℓ, w, D.s, D.good, fun n => by simpa using pw n 0 (by simp), fun n => by rw [hℓ, ← pow_mul, ← pow_mul]; exact mild _,
    hP, W₁.trans w₁, hW.trans (pow_le_pow_left₀ (K.log_nonneg W₁) (K.log_le_log (by positivity) w₁) 4), k.subset, k.few, few'⟩
  refine ⟨L, L.efficient T (hR.pow (n := 5) (by simp)) hℓ.ge (few.trans (by dsimp [L]; gcongr; exacts [hR.one_le, by simp])) many.2 h1,
    u, u + R⁻¹ ^ 5 / 2, T.corank D.B (w + P.val ^ 4) 0 (u + R⁻¹ ^ 5 / 2), by linarith only [k.le_level, le, ε₀], add_le_add le_rfl (inv 5 (by simp)),
    by linarith only [k.level_le, η₀], rfl, (inv 100 (by simp)).trans ?_, (k.corank_le 0).trans ?_, fun {θ} e => ?_⟩
  · nlinarith only [ge, k.le_rank hL hR ε₂ one_pos μ₀ w₂ w₃ ⟨many.1, few⟩, μ₀, ε₂]
  · have := T.corank_nonneg D.B (w + P.val ^ 4) 0 (u + R⁻¹ ^ 5 / 2)
    grw [← le, ← ge]
    nlinarith only [mul_pos μ₀ ε₀, ε₂]
  obtain ⟨n, rfl, n₀, n₁⟩ : ∃ n : I.N, θ = n.val ∧ 0 < n.val ∧ n.val ≤ P.val ^ 2 := by
    rcases e with rfl | rfl
    · exact ⟨1, by simp, by simp, by rw [N.val_one]; exact one_le_pow₀ big.one_le⟩
    · exact ⟨P ^ 2, by simp [L], by rw [N.val_pow]; positivity, by simp⟩
  refine (k.primary (w' := w + P.val ^ 4) big ε₂ w₂ (N.val_pos.1 n₀) ⟨?_, hw'.2⟩ ⟨by linarith only [η₀], by linarith only [η₀]⟩ ?_).trans ?_
  · grw [n₁, show P.val + 1 ≤ P.val ^ 2 by nlinarith only [big.ofNat_le 2]]
    linarith only
  · rw [show n.val * L.P / (L.ℓ * L.w) = n.val / (ℓ * w / P.val) by simp only [L]; field_simp, K.log_div n₀ (by positivity)]
    linarith only [few']
  · have := T.corank_nonneg D.B (w + P.val ^ 4) 0 (u + R⁻¹ ^ 5 / 2)
    grw [← le, ← ge]
    nlinarith only [mul_pos μ₀ ε₀, ε₂]

end Pretheory
end FiniteCoverTheory.DivisibilityMarkings
