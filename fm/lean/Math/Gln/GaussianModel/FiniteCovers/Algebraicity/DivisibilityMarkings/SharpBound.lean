import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.SamplingBound
import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.NearlyPrimaryQuotients
import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.IndependentScales

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

variable {I : Index} {X : Primes} {L w : I.K}

theorem Div.below_window {D : Div I X} (hL : L.Large) (h : ∀ p ∈ D.s, p ∈ PrimeSet.window L) : D.Below (L + 1) := fun p k => by
  linarith [PrimeSet.log_le hL (h p k)]

theorem Div.within_window {D : Div I X} {Q} (hL : L.Large) (h : ∀ p ∈ D.s, p ∈ PrimeSet.window L) (le : L + 1 ≤ Q) : D.Within Q :=
  ⟨fun p k => hL.mono (PrimeSet.le_log hL (h p k)), (D.below_window hL h).mono le⟩

theorem Theory.sum_reward_le (T : Theory I X) (hL : I.logU ≤ L) {n : I.N} {δ} {K : I.N → T.gen.Noise (int I)} (le : ∀ j, K j ≤ T.gen.β w)
    (h : ∀ j < n, T.Ht (δ + (PrimeSet.window L).logCard) (K j) 0) (hK : Internal K := by fun_prop) :
    (n.sum fun j => T.reward (.window L) 1 w δ (K j)) + T.rk.gap (T.gen.β w) ((T.gen.β w).iInf n K) ≤
      (n.sum fun j => T.rk.gap (T.gen.β w) (K j)) + (L + 1) := by
  unfold Pretheory.reward
  rw [← (Pretheory.Typical.β w).mean_gap ((Pretheory.Typical.β w).iInf h) none, ← Family.mean_sum _ _, ← Family.mean_add _]
  refine Family.mean_le _ fun p hp => ?_
  have a := n.sum_congr fun j _ => ((T.marking₂ p none δ).coker_add_gap w (p.pow 1) _).trans (T.gap_β_hat _ _ _ (le j))
  have b := (T.marking₂ p none δ).gap_iInf_le n (fun j => T.hat (K j)) (T.loc.β w) (p.pow 1 • T.loc.β (w - (p.pow 1).size))
  rw [n.sum_add] at a
  rw [Rank.gap_of_le _ (smul_β_le (sub_add_cancel ..).le)] at b
  generalize (T.loc.β w).iInf n _ = H at b ⊢
  linarith [(T.marking₂ p none δ).coker_add_gap w (p.pow 1) H, (T.marking₂ p none δ).coker_le_size w H (p.pow_ne_zero 1), p.size_pow zero_le_one,
    PrimeSet.log_le (I.large_logU.mono hL) ((PrimeSet.mem_family _).1 hp)]

namespace Sampling
variable {S : Sampling I X} (T : Theory I X) (hW : S.W.s = .window L) (hL : I.logU ≤ L) (few : ∀ k : ℕ, k * S.logCard ≤ I.logU)
  (hw : (L ^ 2) ^ 1000 ≤ w) (many : w.log ≤ 2 * S.logCard) {G : I.K} (hG : 1 ≤ G) (far : S.logCard - w.log + 2000 * L.log ≤ G)
include hW hL few hw many hG far

theorem mul_mean_corank_le {u : I.K} (hu : u ∈ Set.Icc L⁻¹ 1) : u * (S.family.mean fun D => T.corank D.B w 0 u) ≤ 32 * G := by
  have l := I.large_logU.mono hL
  have L₀ := l.pos
  have L₁ : 16 ≤ L := l.ofNat_le 16
  have u₀ := (inv_pos.2 L₀).trans_le hu.1
  have G₀ := one_pos.trans_le hG
  obtain ⟨Q, hQ, logQ, hw⟩ : ∃ Q, 16 * L ≤ Q ∧ Q.log = 2 * L.log ∧ Q ^ 1000 ≤ w :=
    ⟨L ^ 2, sq L ▸ mul_le_mul_of_nonneg_right L₁ L₀.le, by simp [K.log_pow L₀], hw⟩
  clear ‹(L ^ 2) ^ 1000 ≤ w›
  have q : Q.Large := l.mono (by linarith)
  have Qw : Q ≤ w := (le_self_pow₀ q.one_le (by simp)).trans hw
  have Qx : Q.log ≤ S.logCard := by
    have := K.log_le_log (pow_pos q.pos _) hw
    rw [K.log_pow q.pos] at this
    push_cast at this
    linarith [q.log.pos]
  have Qu : 16 / u ≤ Q := le_trans (by rw [div_eq_mul_inv]; gcongr; exact inv_le_of_inv_le₀ L₀ hu.1) hQ
  have uQ : Q⁻¹ ≤ u / 16 := inv_le_of_inv_le₀ (by positivity) (by rwa [inv_div])
  obtain ⟨n, n₁, n₂⟩ : ∃ n : I.N, L / 8 / G ≤ n.val ∧ n.val < L / 8 / G + 1 := ⟨_, K.le_ceil _, K.ceil_lt_add_one (by positivity)⟩
  have upper : (S.family.mean fun D => n.sum fun j =>
      T.reward S.W.s 1 w (j.val * G - S.logCard) (T.piece D.B w (j.val * G) (u / 2))) ≤ 2 * L := S.family.mean_le fun D hD => by
    have e := logCard_eq hD
    obtain ⟨v, hv, sep⟩ := T.separated (n := n) (u₀ := u / 4) (D.within_window (Q := Q) l (hW ▸ subset hD) (by linarith))
      (D.s.few_iff_mul_logCard_le.2 (e ▸ few)) (by linarith) (by linarith [div_le_self (a := L / 8) (by positivity) hG]) hw (e ▸ many)
      ⟨by linarith, by linarith [hu.2]⟩ G₀.le (by linarith)
    have a := T.sum_reward_le hL (n := n) (δ := -S.logCard) (fun j => T.piece_le_β D w (j.val * G) v) fun j hj =>
      (T.ht_corank D _ _ (by linarith [hv.1])).window hL <| by
        have := few 8
        push_cast at this
        linarith [(le_div_iff₀ G₀).1 (show j.val ≤ L / 8 / G by linarith [N.val_add_one_le hj])]
    simp only [T.gap_piece] at a
    refine (n.sum_mono (g := fun j => T.reward (.window L) 1 w (-S.logCard) (T.piece D.B w (j.val * G) v)) fun j _ => ?_).trans
      (by linarith [hu.2])
    rw [hW]
    exact (T.reward_anti_depth _ _ (T.piece_le_β ..) (by linarith [mul_nonneg j.val_nonneg G₀.le])).trans
      (T.reward_anti _ (fun p k => by linarith [PrimeSet.log_le l k]) (T.piece_le_β ..) (T.piece_mono _ _ le_rfl (by linarith [hv.2])))
  rw [Family.mean_sum _ _] at upper
  have lower : n.val * (u / 2 * S.family.mean fun D => T.corank D.B w 0 u) ≤ 2 * L := le_trans (n.le_sum fun j _ => by
    simpa using S.mean_corank_le T (χ := fun _ => 1) (w := w) (u := u / 2) (u' := u) (g := u / 4) (e := 0)
      (S.W.below_window l fun _ k => hW ▸ k) (by linarith) le_rfl (by positivity)
      ((K.log_le_log (by positivity) (le_trans (le_of_eq (by field_simp; norm_num)) Qu)).trans Qx)
      (by positivity) (by linarith) le_rfl (by simp) (by simp) (j.val * G)) upper
  have μ₀ := S.family.mean_nonneg fun D _ => T.corank_nonneg D.B w 0 u
  have := (mul_le_mul_of_nonneg_right n₁ (mul_nonneg (half_pos u₀).le μ₀)).trans lower
  field_simp at this
  linarith

theorem mean_h1_le : (S.family.mean fun D => T.h1 D.B w L⁻¹) ≤ 128 * G * L.log := by
  have key {u} := mul_mean_corank_le T hW hL few hw many hG far (u := u)
  clear hw
  have l := I.large_logU.mono hL
  have L₀ := l.pos
  have G₀ := one_pos.trans_le hG
  have := L.floor.add_mul_le (c := 0) (fun j => (S.family.mean fun D => T.h1 D.B w ((j.val + 1) / L)) + 64 * G * (j.val + 1).log)
    fun j hj => by
      have le := (N.val_add_one_le hj).trans (K.floor_le L₀.le)
      have a₁ := le_add_of_nonneg_left (a := 1) j.val_nonneg
      push_cast
      generalize j.val + 1 = a at *
      have a₀ := one_pos.trans_le a₁
      have h₁ := S.family.mean_mono fun D _ => T.h1_convex D.B w 0 (a / L) ((a + 1) / L)
      rw [Family.mean_add _, Family.mean_const_mul _ _, show a / L - (a + 1) / L = -(a⁻¹ * (a / L)) by field_simp; ring] at h₁
      have h₂ := mul_le_mul_of_nonneg_left (key (u := a / L) ⟨by rw [← one_div]; gcongr, (div_le_one L₀).2 le⟩) (inv_pos.2 a₀).le
      have h₃ : a⁻¹ ≤ 2 * ((a + 1).log - a.log) := by
        rw [← K.log_div (by positivity) a₀]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (K.one_sub_inv_le_log (by positivity)) two_pos.le)
        field_simp
        linarith
      linarith [mul_le_mul_of_nonneg_left h₃ G₀.le]
  rw [S.family.mean_congr fun D _ => T.h1_eq_zero D.B (u := (L.floor.val + 1) / L) w
    (by simpa using (one_le_div L₀).2 L.lt_floor_add_one.le)] at this
  simp only [N.val_zero, zero_add, one_div, K.log_one, Family.mean_const] at this
  have log : (L.floor.val + 1).log ≤ L.log + L.log := by
    rw [← K.log_mul L₀ L₀]
    exact K.log_le_log (L₀.trans L.lt_floor_add_one) (by nlinarith only [K.floor_le L₀.le, (l.ofNat_le 2 : 2 ≤ L)])
  linarith [mul_le_mul_of_nonneg_left log G₀.le]

end Sampling
end FiniteCoverTheory.DivisibilityMarkings
