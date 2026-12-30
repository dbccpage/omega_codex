import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.Basic

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

variable {I : Index} {X : Primes} {N : I.Z} {w w' u ξ H : I.K}

theorem Model.multiples_le_sup {M : Model I} {A B C a b : I.Z} (hN : N ≠ 0) (hw : N.size ≤ w) (hA : A ∣ N) (hB : B ∣ N)
    (e : a * A + b * B = C) : C • M.β (w - C.size) ≤ A • M.β (w - A.size) ⊔ B • M.β (w - B.size) := fun x hx => by
  have mem : x ∈ M.β w := M.smul_β_le (by simp) hx
  obtain ⟨y, hy, rfl⟩ := Noise.mem_smul.1 hx
  obtain ⟨c, -, z, hz, k⟩ := M.divide hN (M.smul_mem (N := a * A) hy le_rfl)
  replace hz := M.β_mono hw hz
  refine Noise.mem_sup.2 ⟨z, (M.mem_smul_β (ne_zero_of_dvd_ne_zero hN hA)).2 ⟨hz, ?_⟩, C • y - z,
    (M.mem_smul_β (ne_zero_of_dvd_ne_zero hN hB)).2 ⟨sub_mem mem hz, ?_⟩, by simp⟩
  · obtain ⟨d, rfl⟩ := hA
    exact ⟨a • y - d • c, by linear_combination (norm := module) -k⟩
  · obtain ⟨d, rfl⟩ := hB
    exact ⟨b • y + d • c, by rw [← e]; linear_combination (norm := module) k⟩

theorem PrimeSet.mean_size_gcd {s : PrimeSet I} (h : ¬s.IsSparsePrimeSet) (hN : N ≠ 0) : (s.family.mean fun p => (N.gcd (p.pow 1)).size) ≤ 0 := by
  let g (i : I) (k : ℕ) := (N.out i).natAbs.gcd (k ^ ⌊(1 : I.K).out i * I.U i⌋₊)
  have a := s.is_mean (f := fun p => (N.gcd (p.pow 1)).size) (r := fun i k => Real.log (g i k) / I.U i) fun p _ =>
    (Z.is_size _).congr <| by
      filter_upwards [N.out_gcd (p.pow 1), p.out_pow 1] with i a b
      simp [a, b, g, Int.gcd, Int.natAbs_pow]
  have tiny : I.Tiny fun i => ((s.set i).card : ℝ)⁻¹ := by_contra fun k => h (by simpa [PrimeSet.IsSparsePrimeSet] using tame_inv k)
  refine a.le (is_zero_iff.2 (N.is_size.tame.mul_tiny tiny)) ?_
  filter_upwards [Z.ne_zero_iff.1 hN] with i ne
  have pos := Int.natAbs_pos.2 ne
  have dvd : ∏ k ∈ s.set i, g i k ∣ (N.out i).natAbs := Finset.prod_dvd_of_isRelPrime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.1 <|
      (Nat.coprime_pow_primes _ _ (s.prime i p hp) (s.prime i q hq) ne).gcd_both _ _) fun _ _ => Nat.gcd_dvd_left ..
  rw [← Finset.sum_div, ← Real.log_prod fun k _ => Nat.cast_ne_zero.2 (Nat.gcd_pos_of_pos_left _ pos).ne', ← Nat.cast_prod,
    div_eq_mul_inv, ← Real.log_abs (N.out i), ← Int.cast_abs, ← Nat.cast_natAbs]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.log_le_log
    (Nat.cast_pos.2 (Nat.pos_of_dvd_of_pos dvd pos)) (Nat.cast_le.2 (Nat.le_of_dvd pos dvd))) (I.U_pos i).le) (by positivity)

def Div.modulo (D : Div I X) (few : D.s.IsSparsePrimeSet) (N : I.Z) : Marking X Unit (int I) :=
  { D.B with
    mark _ _ := ⟨fun _ => 0, fun _ => .id _, fun p => N.gcd (p.pow 1), 0, 1, le_rfl, zero_le_one, by fun_prop, by fun_prop,
      by fun_prop, fun p => ((p.isPow_pow 1).gcd N).ne_zero, by simp, by simp⟩
    split _ := .inr fun _ => rfl
    few := .inl fun _ => few }

namespace Theory
variable (T : Theory I X) {D : Div I X} {Y : T.gen.Noise (int I)}

theorem gain_modulo (few) (N ξ) (hY : Y ≤ T.gen.β w) : T.gain (D.modulo few N) ξ Y = -D.s.family.mean fun p =>
    (T.marking₂ p none (ξ - D.s.logCard)).gap (T.hat Y) (N.gcd (p.pow 1) • T.loc.β (w - (N.gcd (p.pow 1)).size)) := by
  have fit (p γ δ) : T.fit ((D.modulo few N).mark () γ) p γ δ Y =
      T.rk.dim Y - (T.marking₂ p γ δ).gap (T.hat Y) (N.gcd (p.pow 1) • T.loc.β (w - (N.gcd (p.pow 1)).size)) := by
    rw [Rank.gap_eq, T.dim_hat, sub_sub_cancel]
    refine T.meanRankEq _ _ fun x => ?_
    rw [Noise.mem_inf, mem_smul_β ((p.isPow_pow 1).gcd N).ne_zero]
    exact and_congr_right fun h => by simp [Div.modulo, T.mem_O_zero, T.hat_le_β hY h]
  have term (γ) : T.term ((D.modulo few N).mark () γ) ((D.modulo few N).primes ()) γ ξ Y = -D.s.family.mean fun p =>
      (T.marking₂ p γ (ξ - D.s.logCard)).gap (T.hat Y) (N.gcd (p.pow 1) • T.loc.β (w - (N.gcd (p.pow 1)).size)) := by
    simp only [Pretheory.term, fit]
    rw [Family.mean_sub _]
    simp [Div.modulo]
  simp only [T.gain_eq, Finset.univ_unique, Finset.sum_singleton, term, Finset.sum_neg_distrib]
  rw [← Family.mean_finset_sum _ _]
  simp only [← T.gap_none]
  rw [Family.mean_const_mul _ _]
  field_simp

theorem multiples_le_piece (few : D.s.IsSparsePrimeSet) (hu : 1 < D.s.card.val * u) {p} (hp : p ∈ D.s) {A : I.Z}
    (h : ∀ q ∈ D.s, q ≠ p → N.gcd (q.pow 1) ∣ A) : A • T.gen.β (w - A.size) ≤ T.piece (D.modulo few N) w ξ u := by
  have box : T.gen.box (D.modulo few N).width w = T.gen.β w := box_zero
  set C := A • T.gen.β (w - A.size)
  set K := T.piece (D.modulo few N) w ξ u
  have hC : C ≤ T.gen.β w := smul_β_le (by simp)
  obtain ⟨H₁, H₂, h₁, h₂, a⟩ := T.degree_split (D.modulo few N).maps_id (Y := C) ((Pretheory.Ht.β _).smul A) (T.ht_piece (D.modulo few N) w ξ u)
  simp only [Noise.map_id, Noise.pull_id, Index.K.log_one, add_zero, one_mul] at h₂ a
  have b := T.le_h0 (D.modulo few N) u (sup_le (box ▸ hC) (T.piece_le _ w ξ u)) h₂
  let f (Y : T.gen.Noise (int I)) (q : I.P) :=
    (T.marking₂ q none (ξ - D.s.logCard)).gap (T.hat Y) (N.gcd (q.pow 1) • T.loc.β (w - (N.gcd (q.pow 1)).size))
  have hf (Y) : Internal (f Y) := by unfold f; fun_prop
  have c : D.s.card.val * (T.gain (D.modulo few N) ξ (C ⊓ K) - T.gain (D.modulo few N) ξ C) ≤ T.rk.gap C K := by
    obtain ⟨e, k, he, -, mem, left, right, sum⟩ := D.s.exists_list few
    rw [T.gain_modulo few N ξ hC, T.gain_modulo few N ξ (inf_le_left.trans hC), neg_sub_neg, ← Family.mean_sub _ (hf _) (hf _),
      sum _ (by fun_prop), Index.N.sum_eq_single _ (right p hp).1 fun j hj ne => ?_]
    · refine sub_le_iff_le_add.2 ((Rank.gap_triangle _ _ (T.hat (C ⊓ K)) _).trans (add_le_add ((T.gap_hat_le ..).trans ?_) le_rfl))
      simp [Rank.gap_inf]
    · have (Y) (le : Y ≤ C) : f Y (e j) = 0 := Rank.gap_of_le _ fun x hx => by
        obtain ⟨d, hd⟩ := h _ (mem j) fun eq => ne (by rw [← eq, left j hj])
        refine (mem_smul_β (((e j).isPow_pow 1).gcd N).ne_zero).2 ⟨T.hat_le_β (le.trans hC) hx, ?_⟩
        obtain ⟨y, -, rfl⟩ := Noise.mem_smul.1 (T.hat_smul _ A ▸ T.hat_mono le hx)
        exact ⟨d • y, by rw [smul_smul, ← hd]⟩
      rw [this _ le_rfl, this _ inf_le_left, sub_self]
  have : u * T.rk.gap C K ≤ T.gain (D.modulo few N) ξ (C ⊓ K) - T.gain (D.modulo few N) ξ C := by
    unfold Pretheory.height at a
    unfold Rank.gap
    linarith [h₁.nonneg]
  exact T.le_iff_gap.2 (by nlinarith [mul_le_mul_of_nonneg_left this D.s.card.val_nonneg])

theorem β_le_piece_modulo (few : D.s.IsSparsePrimeSet) (hu : 1 < D.s.card.val * u) (hN : N ≠ 0) (hw : N.size ≤ w) :
    T.gen.β w ≤ T.piece (D.modulo few N) w ξ u := by
  obtain ⟨e, k, he, -, mem, -, right, -⟩ := D.s.exists_list few
  let B (j : I.N) := Z.prod j fun i => (e i).pow 1
  let f (j : I.N) := T.rk.gap (N.gcd (B j) • T.gen.β (w - (N.gcd (B j)).size)) (T.piece (D.modulo few N) w ξ u)
  have last : f D.s.card = 0 := T.rk.gap_of_le <| T.multiples_le_piece few hu (mem 0) fun q hq _ =>
    Z.dvd_gcd (Z.gcd_dvd_left ..) <| (Z.gcd_dvd_right ..).trans <| by
      simpa only [(right q hq).2] using Z.dvd_prod (f := fun i => (e i).pow 1) _ (right q hq).1
  have step (j) (_ : j < D.s.card) : f j + 0 ≤ f (j + 1) := by
    have c := T.multiples_le_piece (N := N) (w := w) (ξ := ξ) few hu (mem j) (A := (e j).rest N) fun q _ ne =>
      (((q.isPow_pow 1).gcd N).isCoprime_of_ne ((e j).isPow_part N) ne).dvd_of_dvd_mul_left
        (((e j).part_mul_rest N).symm ▸ Z.gcd_dvd_left ..)
    obtain ⟨a, b, e₁, -⟩ := N.bezout (B j)
    obtain ⟨a', b', e₂⟩ := ((e j).isPow_pow 1).isCoprime ((e j).not_dvd_rest hN)
    obtain ⟨d, e₃⟩ := N.gcd_dvd_right (B (j + 1))
    have e₄ : B (j + 1) = B j * (e j).pow 1 := Z.prod_succ j
    have := T.gen.multiples_le_sup (a := b * a' * d) (b := a * (e j).part N + b * b' * B j) (C := N.gcd (B j)) hN hw
      (N.gcd_dvd_left (B (j + 1))) (Dvd.intro_left _ ((e j).part_mul_rest N))
      (by linear_combination e₁ + a * (e j).part_mul_rest N + b * B j * e₂ + b * a' * (e₄ - e₃))
    simpa only [T.rk.gap_of_le c, add_zero] using (T.rk.gap_mono this le_rfl).trans (T.rk.gap_sup_le _ _ (T.piece (D.modulo few N) w ξ u))
  have := D.s.card.add_mul_le f step (by unfold f B; fun_prop)
  rw [last, mul_zero, add_zero] at this
  refine le_trans (fun x hx => ?_) (T.le_iff_gap.2 this)
  obtain ⟨d, hd⟩ := N.gcd_dvd_right (B 0)
  exact (mem_smul_β (ne_zero_of_dvd_ne_zero hN (Z.gcd_dvd_left ..))).2 ⟨hx, d • x, by rw [smul_smul, ← hd]; simp [B]⟩

theorem reward_le_of_smul_le (h : D.Below w) (hN : N ≠ 0) (le : w + N.size ≤ w') (hu : 0 < u) (many : (4 / u).log ≤ D.s.logCard)
    (ge : N • T.gen.β w ≤ Y) (hY : Y ≤ T.gen.β w') (ht : T.Ht ξ Y H) :
    T.reward D.s 1 w' (ξ - D.s.logCard) Y ≤ H + u / 2 * T.rk.gap (T.gen.β w') Y := by
  refine (Family.mean_mono _ (g := fun p => (T.marking₂ p none (ξ - D.s.logCard)).coker w' (N.gcd (p.pow 1)) (T.hat Y))
    fun p hp => ?_).trans ?_
  · obtain ⟨a, b, e, -⟩ := N.bezout (p.pow 1)
    refine (Rank.coker_le_gcd _ (t := w) (p.pow_ne_zero 1) ?_ (T.hat_le_β hY) ((add_comm ..).trans e)).trans ?_
    · simpa [p.size_pow] using h p (by simpa using hp)
    · rw [Rank.gap_of_le _ (by simpa using T.smul_hat_le ge), add_zero]
  by_cases few : D.s.IsSparsePrimeSet
  · rw [D.s.logCard_eq few, K.log_le_log_iff (by positivity) (by simpa using D.s.card_pos few), div_le_iff₀ hu] at many
    have box : T.gen.box (D.modulo few N).width w' = T.gen.β w' := box_zero
    have a := T.height_nonneg (D.modulo few N) w' ξ (u / 2)
    have b := T.le_h0 (D.modulo few N) (u / 2) (box ▸ hY) ht
    rw [Pretheory.height, ((T.piece_le _ w' ξ (u / 2)).trans box.le).antisymm
      (T.β_le_piece_modulo few (by linarith) hN (by linarith [h.pos]))] at a
    refine le_trans (b := T.gain (D.modulo few N) ξ Y - T.gain (D.modulo few N) ξ (T.gen.β w')) (le_of_eq ?_) ?_
    · rw [T.gain_modulo few N ξ hY, T.gain_modulo few N ξ le_rfl, neg_sub_neg, ← Family.mean_sub _]
      refine Family.mean_congr _ fun p _ => ?_
      rw [eq_sub_iff_add_eq, Rank.coker, sup_comm, ← Rank.gap_sup, sup_eq_left.2 (T.hat_le_β hY), T.hat_beta]
    · rw [T.rk.gap_of_ge hY]
      linarith
  · refine ((Family.mean_mono _ fun p _ => Rank.coker_le_size _ _ _ ((p.isPow_pow 1).gcd N).ne_zero).trans
      (PrimeSet.mean_size_gcd few hN)).trans ?_
    exact add_nonneg ht.nonneg (mul_nonneg (by positivity) (T.rk.gap_nonneg ..))

end Theory
end FiniteCoverTheory.DivisibilityMarkings
