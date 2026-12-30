import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.CoprimeSlopes

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

namespace Theory
variable {I : Index} {X : Primes} (T : Theory I X) {D : Div I X} {w₀ w w' u : I.K} {N : I.Z}

theorem coker_le_h1_sub (h : D.Below w) (le : w + N.size ≤ w') (ξ u) {c δ : I.K} {p : I.P} (deep : 0 < c → ξ + c.log ≤ δ ∧ p ∉ D.s) :
    ∃ H, T.Ht ξ (N • T.gen.β w ⊔ T.piece D.B w' ξ u) H ∧
      H + u * T.rk.gap (T.gen.β w') (N • T.gen.β w ⊔ T.piece D.B w' ξ u) +
        c * T.loss p none δ (N • .id _) (T.gen.β w) (T.piece D.B w' ξ u) ≤
      T.h1 D.B w u - T.h1 D.B w' u + T.reward D.s 1 w' (ξ - D.s.logCard) (N • T.gen.β w ⊔ T.piece D.B w' ξ u) := by
  obtain ⟨H₁, H₂, h₁, h₂, a⟩ := T.pieces.gain_split (s := .single p) (δ := δ) (c := c) (Marking.maps_dvd D.s D.good 1 N one_pos le_rfl)
    (T.ht_β ξ w) (T.ht_piece D.B w' ξ u) (by simpa using deep)
  have hY := sup_le (smul_β_le le) (T.piece_le_β D w' ξ u)
  have h' := h.mono (le_of_add_le_of_nonneg_left le N.size_nonneg)
  have gain {w Y} (h : D.Below w) := T.gain_eq_reward (w := w) (Y := Y) D.good ξ zero_le_one (by simpa [Div.Below] using h)
  have b := T.reward_le_h1 D.good u zero_le_one (by simpa [Div.Below] using h) Noise.pull_le h₁
  have r := T.rk.dim_pull (T.gen.β w) (T.piece D.B w' ξ u) (N • .id _)
  have e := T.h1_eq_reward h' ξ u
  simp only [← Noise.smul_def, K.log_one, add_zero, one_mul, T.defect_eq, PrimeSet.mean_single] at a h₂ r
  rw [gain h le_rfl, gain h Noise.pull_le, gain h' hY, gain h' (T.piece_le_β ..)] at a
  rw [T.rk.gap_of_ge Noise.pull_le] at b
  rw [← gap_piece, T.rk.gap_of_ge (T.piece_le_β ..)] at e
  refine ⟨H₂, h₂, ?_⟩
  rw [T.rk.gap_of_ge hY]
  linarith [congrArg (u * ·) r, T.reward_nonneg D.s 1 w (ξ - D.s.logCard) (T.gen.β w)]

theorem h1_anti_width (h : D.Below w) (le : w ≤ w') (hu : 0 ≤ u) : T.h1 D.B w' u ≤ T.h1 D.B w u := by
  obtain ⟨H, ht, a⟩ := T.coker_le_h1_sub (N := 1) (w' := w') (c := 0) (δ := 0) (p := .const I 2 Nat.prime_two) h (by simpa) 0 u (by simp)
  rw [one_smul] at a
  have b := (T.reward_anti (0 - D.s.logCard) h (sup_le (β_mono le) (T.piece_le_β D w' 0 u)) le_sup_left).trans
    (T.reward_le_gap _ _ _ le_rfl)
  rw [Rank.gap_self] at b
  linarith [ht.nonneg, mul_nonneg hu (T.rk.gap_nonneg (T.gen.β w') (T.gen.β w ⊔ T.piece D.B w' 0 u))]

theorem convexOn_h0 (D : Div I X) (u) : ConvexOn I.K .univ (T.h0 D.B · u) := by
  refine Internal.convexOn (by fun_prop) convex_univ fun w t pos _ _ => ?_
  obtain ⟨v, ne, rfl⟩ := Z.exists_size pos.le
  have hK := T.piece_le_β D w 0 u
  obtain ⟨H₁, H₂, h₁, h₂, a⟩ := T.degree_split (Marking.maps_dvd D.s D.good 1 v one_pos le_rfl) (T.ht_piece D.B w 0 u)
    (T.ht_piece D.B w 0 u)
  have b := T.le_h0 D.B (t := w - v.size) u (fun x hx => by
    simpa using cancel ne (hK (by simpa using (Noise.mem_pull.1 hx).2))) h₁
  have c := T.le_h0 D.B (t := w + v.size) u (by
    rw [Marking.dvd_width, box_zero]
    exact sup_le ((Noise.smul_mono hK).trans (smul_β_le le_rfl)) (hK.trans (β_mono (by linarith)))) h₂
  simp only [K.log_one, add_zero, one_mul, Pretheory.height] at a
  linarith [congrArg (u * ·) (T.rk.dim_pull (T.piece D.B w 0 u) (T.piece D.B w 0 u) (v • .id _))]

theorem h1_sub_le (h : D.Below w₀) (le : w₀ ≤ w) (le' : w ≤ w') (u) :
    (w' - w₀) * (T.h1 D.B w u - T.h1 D.B w' u) ≤ (w' - w) * T.h1 D.B w₀ u := by
  have e {w} (le : w₀ ≤ w) : T.h0 D.B w u = T.h1 D.B w u - D.s.family.mean P.log + u * w := by
    rw [Pretheory.h1, T.degree_dvd _ zero_le_one (by simpa [Div.Below] using h.mono le), Marking.dvd_width, box_zero,
      T.rk.dim_β (h.pos.le.trans le)]
    ring
  have pos := mul_nonneg (sub_nonneg.2 le') (T.h1_nonneg D.B w' u)
  obtain rfl | lt := le.eq_or_lt
  · linarith
  obtain rfl | lt' := le'.eq_or_lt
  · simp
  have := (T.convexOn_h0 D u).secant_mono_aux1 trivial trivial lt lt'
  simp only [e le_rfl, e le, e (le.trans le')] at this
  linarith

theorem bezout_aux (h : D.Below w) (hN : N ≠ 0) (le : w + N.size ≤ w') (hu : 0 < u) (many : (4 / u).log ≤ D.s.logCard) (ξ)
    {c δ : I.K} {p : I.P} (deep : 0 < c → ξ + c.log ≤ δ ∧ p ∉ D.s) :
    u / 2 * T.rk.gap (T.gen.β w') (N • T.gen.β w ⊔ T.piece D.B w' ξ u) +
      c * T.loss p none δ (N • .id _) (T.gen.β w) (T.piece D.B w' ξ u) ≤ T.h1 D.B w u - T.h1 D.B w' u := by
  obtain ⟨H, ht, a⟩ := T.coker_le_h1_sub h le ξ u deep
  linarith [T.reward_le_of_smul_le h hN le hu many le_sup_left (sup_le (smul_β_le le) (T.piece_le_β ..)) ht]

theorem bezout (h : D.Below w) (hN : N ≠ 0) (le : w + N.size ≤ w') (hu : 0 < u) (many : (4 / u).log ≤ D.s.logCard) (ξ) :
    T.rk.gap (T.gen.β w') (N • T.gen.β w ⊔ T.piece D.B w' ξ u) ≤ (T.h1 D.B w u - T.h1 D.B w' u) * (2 / u) := by
  rw [← mul_div_assoc, le_div_iff₀ hu]
  linarith [T.bezout_aux (c := 0) (δ := 0) (p := .const I 2 Nat.prime_two) h hN le hu many ξ (by simp)]

theorem bezout_at {p : I.P} {ξ δ Δ : I.K} (h : D.Below w) (hN : N ≠ 0) (le : w + N.size ≤ w') (hu : 0 < u)
    (many : (4 / u).log ≤ D.s.logCard) (hp : p ∉ D.s) (pos : 0 < Δ) (deep : ξ + Δ.log ≤ δ) :
    (T.marking₂ p none δ).gap (T.loc.β w') (N • T.loc.β w ⊔ T.hat (T.piece D.B w' ξ u)) ≤
      (T.h1 D.B w u - T.h1 D.B w' u) * (Δ⁻¹ + 2 / u) := by
  have a : T.loss p none δ (N • .id _) (T.gen.β w) (T.piece D.B w' ξ u) ≤ (T.h1 D.B w u - T.h1 D.B w' u) * Δ⁻¹ := by
    rw [le_mul_inv_iff₀ pos]
    linarith [T.bezout_aux h hN le hu many ξ fun _ => ⟨deep, hp⟩,
      mul_nonneg hu.le (T.rk.gap_nonneg (T.gen.β w') (N • T.gen.β w ⊔ T.piece D.B w' ξ u))]
  have b := (T.gap_hat_le p none δ ..).trans (T.bezout h hN le hu many ξ)
  simp only [T.loss_eq_sup, T.hat_beta, ← Noise.smul_def] at a b
  exact (Rank.gap_triangle ..).trans ((add_le_add b a).trans_eq (by ring))

end Theory
end FiniteCoverTheory.DivisibilityMarkings
