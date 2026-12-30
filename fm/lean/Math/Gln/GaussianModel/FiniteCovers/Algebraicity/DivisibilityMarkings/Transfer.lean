import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.ShortAnnihilators

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

variable {I : Index} {X : Primes} {T : Theory I X} {D : Div I X} {L L' w u t μ ε θ δ : I.K}

theorem Theory.fan_transfer {Y Z} (pos : 0 < θ) (hL : I.logU ^ T.const + I.logU ≤ L) (le : L ≤ L') (hw : 2 * θ * L' ≤ w)
    (typ : ∀ L' ≥ L, T.Typical (.window L') δ Y Z) :
    (PrimeSet.window L').family.mean (fun p => (T.marking₂ p none δ).gap (p.pow θ • T.loc.β (w - θ * p.log)) Z) ≤
      (PrimeSet.window L).family.mean (fun p => (T.marking₂ p none δ).gap (p.pow θ • T.loc.β (w - θ * p.log)) Z) +
        θ * (3 * I.logU ^ T.const + I.logU + 1) := by
  have R₀ := I.large_logU.pos
  have big := I.large_logU.mono ((le_add_of_nonneg_left (by positivity)).trans hL)
  obtain ⟨F, -, ht, dim, h⟩ := T.fans θ (L - I.logU) w δ pos (by linarith) (by nlinarith)
  have fan {L'} (le : L ≤ L') : T.Typical (.window L') δ F (T.hat F) := (ht.raise (by
    have := L'.mul_log_le_logU 2
    push_cast at this
    linarith [PrimeSet.le_logCard (big.mono le), le_abs_self L'.log, I.large_logU.ofNat_le 10])).typical
  have a := h L (by linarith) (by nlinarith)
  have b := h L' (by linarith) hw
  have c := (PrimeSet.window L').family.mean_mono fun p _ =>
    (T.marking₂ p none δ).gap_triangle (p.pow θ • T.loc.β (w - θ * p.log)) (T.hat F) Z
  have d := (PrimeSet.window L).family.mean_mono (f := fun p => (T.marking₂ p none δ).gap (T.hat F) Z)
    (g := fun p => (T.marking₂ p none δ).gap (p.pow θ • T.loc.β (w - θ * p.log)) (T.hat F) +
      (T.marking₂ p none δ).gap (p.pow θ • T.loc.β (w - θ * p.log)) Z + θ * (I.logU ^ T.const + I.logU + 1)) fun p mem => by
      have := (T.marking₂ p none δ).gap_comm (T.hat F) (p.pow θ • T.loc.β (w - θ * p.log))
      rw [Rank.dim_smul _ _ (p.pow_ne_zero θ), Rank.dim_β_eq_max, T.dim_hat] at this
      nlinarith [(T.marking₂ p none δ).gap_triangle (T.hat F) (p.pow θ • T.loc.β (w - θ * p.log)) Z, le_max_left (w - θ * p.log) 0,
        PrimeSet.log_le big ((PrimeSet.mem_family _).1 mem), (abs_le.1 dim).1]
  rw [Family.mean_add _, (fan le).mean_gap (typ _ le)] at c
  rw [Family.mean_add _, Family.mean_add _, Family.mean_const, (fan le_rfl).mean_gap (typ _ le_rfl)] at d
  linarith

structure Pretheory.Flat (T : Pretheory I X) (D : Div I X) (w u t μ ε : I.K) : Prop where
  wide : t ≤ w
  le (ξ) : T.corank D.B w ξ u ≤ μ
  ge : ∃ u' > u, ∀ ξ, ∀ w' ∈ Set.Icc w (w + t), (1 - ε) * μ ≤ T.corank D.B w' ξ u'

namespace Pretheory.Flat

theorem rest_le (h : T.Flat D w u t μ ε) {p : I.P} {N π : I.Z} (hπ : p.IsPow π) (hN : N ≠ 0) (lt : N.size < π.size) (le : 2 * π.size ≤ t)
    (ξ δ) : (T.marking₂ p none δ).gap (p.rest N • T.loc.β π.size) (T.hat (T.piece D.B w ξ u)) ≤
      (T.marking₂ p none δ).coker w π (T.hat (T.piece D.B w ξ u)) + (T.marking₂ p none δ).gap (N • T.loc.β t) (T.hat (T.piece D.B w ξ u)) + ε * μ := by
  obtain ⟨u', hu, ge⟩ := h.ge
  have π₀ := π.size_nonneg
  have := h.wide
  have a := (T.marking₂ p none δ).gap_rest_le (t := π.size) (w₁ := w) hπ.ne_zero
    ((p.isPow_part N).dvd_of_size_lt hπ (by linarith [p.size_part_add hN, (p.rest N).size_nonneg])) hN (by linarith)
    (T.smul_hat_le (T.smul_piece_le D.B ξ (t := w) le_rfl hu))
  rw [T.gap_hat_piece, T.gap_hat_piece] at a
  have sub := T.hat_mono (T.piece_mono D.B ξ (le_add_of_nonneg_right (a := w) π₀) hu)
  linarith [h.le ξ, ge ξ (w + π.size) ⟨by linarith, by linarith⟩,
    (T.marking₂ p none δ).coker_le_of_le (w := w) hπ.ne_zero (by linarith) (T.hat_le_β (T.piece_le_β ..)) sub,
    (T.marking₂ p none δ).gap_mono (Noise.smul_mono (N := N) (β_mono (show π.size + π.size ≤ t by linarith))) sub]

theorem reward_le (h : T.Flat D w u t μ ε) {s : PrimeSet I} {ξ δ'} (θ₀ : 0 ≤ θ) (le : δ ≤ δ')
    (kill : ∀ᶠ p in s.family.ae, 2 * (θ * p.log) ≤ t ∧ ∃ N : I.Z, N ≠ 0 ∧ N.size < θ * p.log ∧
      (T.marking₂ p none δ').gap (N • T.loc.β t) (T.hat (T.piece D.B w ξ u)) ≤ ε * μ) :
    T.reward s θ w δ (T.piece D.B w ξ u) ≤ T.reward s θ w δ' (T.piece D.B w ξ u) + 2 * ε * μ := by
  rw [reward, reward, ← s.family.mean_const (2 * ε * μ), ← s.family.mean_add]
  refine s.family.mean_mono_ae (kill.mono fun p ⟨a, N, N₀, b, c⟩ => ?_)
  rw [← p.size_pow θ₀] at a b
  grw [Rank.coker_le_gap _ (p.pow_ne_zero θ) ((p.isPow_pow θ).isCoprime (p.not_dvd_rest N₀)) le_rfl (T.hat_le_β (T.piece_le_β ..)),
    T.image_mono _ _ _ _ le, h.rest_le (p.isPow_pow θ) N₀ b a, c]
  linarith

theorem transfer (h : T.Flat D w u t μ ε) {n : I.N} {G : I.K} (θ₀ : 0 < θ) (hL : I.logU ^ T.const + I.logU ≤ L) (le : L ≤ L')
    (ht : 2 * θ * (L' + 1) ≤ t) (ht' : L + 1 ≤ t) (G₀ : 0 ≤ G) (low : n.val * G + I.logU ≤ δ + L / 2)
    (kill : ∀ L₁ ∈ Set.Icc L L', ∀ᶠ p in (PrimeSet.window L₁).family.ae, ∃ N : I.Z, N ≠ 0 ∧ N.size < θ * p.log ∧
      ∀ ξ ≥ 0, (T.marking₂ p none δ).gap (N • T.loc.β t) (T.hat (T.piece D.B w ξ u)) = 0) :
    T.rk.gap (T.gen.β w) ((T.gen.β w).iInf n fun j => T.piece D.B w (j.val * G) u) +
        (n.sum fun j => T.reward (.window L) 1 w δ (T.piece D.B w (j.val * G) u)) ≤
      (n.sum fun j => T.reward (.window L') θ w δ (T.piece D.B w (j.val * G) u)) + n.val * (1 + ε) * μ +
        θ * (3 * I.logU ^ T.const + I.logU + 1) := by
  have big := I.large_logU.mono ((le_add_of_nonneg_left (pow_pos I.large_logU.pos _).le).trans hL)
  have typ (L₁) (le : L₁ ≥ L) := (Typical.β (T := T.toReductions) (s := .window L₁) (δ := δ) w).iInf (n := n)
    (Y := fun j => T.piece D.B w (j.val * G) u) fun j lt => (T.ht_piece ..).vanish (by
      nlinarith [PrimeSet.half_le_logCard (big.mono le), N.val_lt.2 lt])
  have fan := Theory.fan_transfer θ₀ hL le (w := w) (by linarith [h.wide]) typ
  set Z := (T.loc.β w).iInf n fun j => T.hat (T.piece D.B w (j.val * G) u)
  have sub (r : T.loc.Rank) {Y} (le : Y ≤ T.loc.β w) : r.gap Y Z ≤ n.sum fun j => r.gap Y (T.hat (T.piece D.B w (j.val * G) u)) := by
    simpa [r.gap_of_le le] using r.gap_iInf_le n (fun j => T.hat (T.piece D.B w (j.val * G) u)) (T.loc.β w) Y
  have a := (PrimeSet.window L).family.mean_mono_ae (g := fun _ => n.val * μ)
    (f := fun p => (T.marking₂ p none δ).gap (p.pow θ • T.loc.β (w - θ * p.log)) Z +
      n.sum fun j => (T.marking₂ p none δ).coker w (p.pow 1) (T.hat (T.piece D.B w (j.val * G) u))) (by
    filter_upwards [kill L ⟨le_rfl, le⟩, Family.ae_mem _] with p ⟨N, N₀, lt, k⟩ mem
    have := PrimeSet.log_le big ((PrimeSet.mem_family _).1 mem)
    rw [← p.size_pow θ₀.le] at lt ⊢
    grw [sub _ (smul_β_le (by simp))]
    rw [← n.sum_add]
    refine n.sum_le fun j _ => ?_
    grw [Rank.coker_le_part _ (t := t) (p.isPow_pow 1) N₀ (by rw [p.size_pow zero_le_one]; linarith) (T.hat_le_β (T.piece_le_β ..)),
      k _ (mul_nonneg j.val_nonneg G₀), Rank.coker_le_of_dvd _ _ _ ((p.isPow_part N).dvd_of_size_lt (p.isPow_pow θ)
        (by linarith [p.size_part_add N₀, (p.rest N).size_nonneg])) (p.pow_ne_zero θ), add_zero, add_comm, Rank.coker_add_gap,
      T.gap_hat_piece, h.le])
  have b := (PrimeSet.window L').family.mean_mono_ae (f := fun p => (T.marking₂ p none δ).gap (T.loc.β w) Z)
    (g := fun p => (n.sum fun j => (T.marking₂ p none δ).coker w (p.pow θ) (T.hat (T.piece D.B w (j.val * G) u))) + n.val * (ε * μ) +
      (T.marking₂ p none δ).gap (p.pow θ • T.loc.β (w - θ * p.log)) Z) (by
    filter_upwards [kill L' ⟨le, le_rfl⟩, Family.ae_mem _] with p ⟨N, N₀, lt, k⟩ mem
    have short : 2 * (θ * p.log) ≤ t := by nlinarith [PrimeSet.log_le (big.mono le) ((PrimeSet.mem_family _).1 mem)]
    rw [← p.size_pow θ₀.le] at lt short ⊢
    rw [← Rank.coker_add_gap _ w (p.pow θ), add_le_add_iff_right, ← n.sum_const, ← n.sum_add]
    grw [Rank.coker_le_gap _ (Y := Z) (p.pow_ne_zero θ) ((p.isPow_pow θ).isCoprime (p.not_dvd_rest N₀)) le_rfl Noise.iInf_le_left,
      sub _ (smul_β_le (by linarith [p.size_part_add N₀, (p.part N).size_nonneg, h.wide]))]
    refine n.sum_mono fun j _ => ?_
    grw [h.rest_le (p.isPow_pow θ) N₀ lt short, k _ (mul_nonneg j.val_nonneg G₀), add_zero])
  rw [Family.mean_add _, Family.mean_sum _ n, Family.mean_const] at a
  rw [Family.mean_add _, Family.mean_add _, Family.mean_sum _ n, Family.mean_const, (Typical.β w).mean_gap (typ _ le)] at b
  unfold reward
  linarith

end Pretheory.Flat
end FiniteCoverTheory.DivisibilityMarkings
