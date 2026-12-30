import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.ShortAnnihilators

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

variable {I : Index} {X : Primes}

def Model.Noise.widen {M : Model I} (K : M.Noise (int I)) (v : I.Z) (n : I.N) : M.Noise (int I) :=
  .iSup (n + 1) fun j => v.npow j • K

theorem Model.Noise.widen_le {M : Model I} {K : M.Noise (int I)} {w} (h : K ≤ M.β w) (v : I.Z) (n : I.N) :
    K.widen v n ≤ M.β (w + n.val * v.size) :=
  Noise.iSup_le fun j lt => (Noise.smul_mono h).trans (smul_β_le (by grw [Z.size_npow, N.lt_add_one_iff.1 lt]; simp))

theorem Model.Rank.gap_widen {M : Model I} (r : M.Rank) {K : M.Noise (int I)} {v : I.Z} {w} (hv : v ≠ 0) (le : v.size ≤ w)
    (h : M.β w ≤ v • M.β w ⊔ K) (n : I.N) : r.gap (M.β (w + n.val * v.size)) (K.widen v n) ≤ r.gap (M.β w) K := by
  have mem (j : I.N) : v.npow j • K ≤ K.widen v j := Noise.le_iSup (fun j => v.npow j • K) (lt_add_one j)
  have := n.le_add_mul (fun j => r.gap (M.β (w + j.val * v.size)) (v.npow j • M.β w ⊔ K.widen v j)) (c := 0) (fun j _ => ?_)
    (by unfold Noise.widen; fun_prop)
  · simp only [N.val_zero, zero_mul, add_zero, Z.npow_zero, one_smul, mul_zero, r.gap_of_le le_sup_left] at this
    grw [r.gap_triangle _ (v.npow n • M.β w ⊔ K.widen v n), this, gap_sup_le, gap_self, ← mem, gap_smul_le]
    simp
  have up : K.widen v j ≤ K.widen v (j + 1) := le_sup_left.trans (Noise.iSup_succ (by fun_prop)).ge
  grw [β_le_smul_sup (w := w + (j + 1).val * v.size) (w' := w) (t := w + j.val * v.size) (Z.npow_ne_zero hv (j + 1)) (by simp)
    (by simp; linarith), gap_sup_le, r.gap_of_le le_sup_left, zero_add, add_zero]
  refine r.gap_mono le_rfl (sup_le ((Noise.smul_mono h).trans ?_) (le_sup_of_le_right up))
  rw [Noise.smul_sup, smul_smul, Z.npow_succ]
  exact sup_le_sup_left ((mem j).trans up) _

namespace Theory
variable (T : Theory I X) {D : Div I X} {Q w w' t u u' : I.K}

structure _root_.FiniteCoverTheory.DivisibilityMarkings.Div.Within (D : Div I X) (Q : I.K) : Prop where
  large : ∀ p ∈ D.s, p.log.Large
  below : D.Below Q

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Div.Within.big (h : D.Within Q) : Q.Large := let ⟨p, k⟩ := D.s.exists_mem; (h.large p k).mono (h.below p k)

theorem exists_wide (h : D.Within Q) (hw : Q ^ 10 ≤ w) (hu : Q⁻¹ ≤ u) (ht : t ∈ Set.Icc 0 (w - Q ^ 8)) (n : I.N) (ξ : I.K) :
    ∃ Y ≤ T.gen.β (w + n.val * t), T.rk.gap (T.gen.β (w + n.val * t)) Y ≤ T.corank D.B w ξ u ∧
      (∀ u' > u, Y ≤ T.piece D.B (w + n.val * t) ξ u') ∧ ∃ Z, T.Spans ξ ((n.val + 1) * T.height D.B w ξ u) Y Z ∧
      ∀ (p δ w' u') (π : I.Z), π ≠ 0 → π.size ≤ w → w + π.size ≤ w' → u < u' →
        (T.marking₂ p none δ).coker w' π (T.hat (T.piece D.B w' ξ u')) ≤ (T.marking₂ p none δ).coker (w + n.val * t) π Z := by
  have big := h.big
  have Q₀ := big.pos
  have Q₁ := big.mul_pow_le 4 (show 8 < 10 by simp)
  have Q₂ := big.mul_pow_le 2 (show 1 < 10 by simp)
  have Q₃ := big.mul_pow_le 8 (show 5 < 8 by simp)
  have Q₄ := pow_pos Q₀ 8
  push_cast at Q₁ Q₂ Q₃
  obtain ⟨q, good, small⟩ := X.exists_small I
  obtain ⟨_, k⟩ := T.exists_kills (D := D) (R := 2 * Q) (μ := 2 * Q ^ 2) (u₀ := Q⁻¹ / 2) (w₀ := w / 2) (b := Q ^ 8) (big.mono (by linarith)) good
    (fun k => (small _ (h.large q k)).false) (by positivity) ⟨by positivity, by linarith [inv_le_one_of_one_le₀ big.one_le]⟩
    (fun ξ => by
      have := (le_add_of_nonneg_left (T.h1_nonneg ..)).trans (T.h1_add_corank_le (w := w / 2) h.below (by linarith) ξ (Q⁻¹ / 2))
      exact ((le_div_iff₀' (by positivity)).2 this).trans_eq (by field_simp)) (by grw [small Q big]; linarith) (by linarith)
  obtain ⟨v, v₀, rfl, onto⟩ := k.generates ht.1
  specialize onto w ξ u (by linarith) (by linarith [ht.2]) (by linear_combination hu)
  have size {j} (lt : j < n + 1) : (v.npow j).size ≤ n.val * v.size := by grw [Z.size_npow, N.lt_add_one_iff.1 lt]; simp
  refine ⟨_, Noise.widen_le (T.piece_le_β D w ξ u) v n, ?_, fun u' lt => Noise.iSup_le fun j k => T.smul_piece_le _ _ (by grw [size k]) lt,
    _, by simpa [Noise.widen] using Pretheory.Spans.multiples (T.ht_piece D.B w ξ u) (n + 1) v.npow, fun p δ w' u' π π₀ _ le lt => ?_⟩
  · rw [← gap_piece]
    exact T.rk.gap_widen v₀ (by linarith [ht.2]) (onto.trans (by gcongr; simp)) n
  refine Rank.coker_le_of_mod _ π₀ (by linarith [mul_nonneg n.val_nonneg ht.1]) (T.hat_le_β (T.piece_le_β ..)) fun y hy => ?_
  have : y ∈ π • T.loc.β (w + n.val * v.size) ⊔ T.hat (T.piece D.B w' ξ u') := Noise.iSup_le (fun j k => ?_) (by fun_prop) hy
  · obtain ⟨_, k, z, hz, rfl⟩ := Noise.mem_sup.1 this
    obtain ⟨c, -, rfl⟩ := Noise.mem_smul.1 k
    exact ⟨c, by simpa⟩
  refine Noise.smul_le_iff.2 fun x hx => ?_
  rw [← (v.npow j).quo_add_rem π, add_smul, mul_smul]
  exact Noise.add_mem_sup (Noise.smul_mem_smul _ (smul_mem (T.hat_le_β (T.piece_le_β ..) hx)
    (add_le_add le_rfl (Z.size_quo_le (mul_nonneg n.val_nonneg ht.1) (by linarith [size k, π.size_nonneg])))))
    (T.smul_hat_le (T.smul_piece_le _ _ (by linarith [Z.size_rem_le (v.npow j) π₀]) lt) (Noise.smul_mem_smul _ hx))

theorem corank_le (h : D.Within Q) (hw : Q ^ 10 ≤ w) (hu : Q⁻¹ ≤ u) (le : w ≤ w') (lt : u < u') (ξ ξ') :
    T.corank D.B w' ξ' u' ≤ T.corank D.B w ξ u := by
  have big := h.big
  have Q₁ := big.mul_pow_le 2 (show 8 < 10 by simp)
  push_cast at Q₁
  set n := (w' - w + 1).ceil
  have n₁ : _ ≤ n.val := K.le_ceil _
  have n₀ : 0 < n.val := by linarith
  obtain ⟨Y, -, a, b, -⟩ := T.exists_wide (t := (w' - w) / n.val) h hw hu ⟨div_nonneg (by linarith) n₀.le,
    ((div_le_one n₀).2 (by linarith)).trans (by linarith [one_le_pow₀ (n := 8) big.one_le])⟩ n ξ
  rw [mul_div_cancel₀ _ n₀.ne', add_sub_cancel] at a b
  obtain ⟨v, c, d⟩ := exists_between lt
  grw [T.corank_anti _ _ ξ ξ' d, ← gap_piece, ← b v c, a]

theorem gap_npow_le {p : I.P} {N : I.Z} {n : I.N} {b ξ δ δ' e : I.K} (pos : 0 < n) (hb : N.size ≤ b) (hw : w + n.val * b ≤ w') (lt : u < u')
    (hδ : δ' ≤ δ + n.val.log) (h : ∀ w₁ u₁, w ≤ w₁ → w₁ + b ≤ w' → u < u₁ → u₁ < u' →
      (T.marking₂ p none δ).gap (N • T.loc.β w₁) (T.hat (T.piece D.B (w₁ + b) ξ u₁)) ≤ e) :
    (T.marking₂ p none δ').gap (N.npow n • T.loc.β w) (T.hat (T.piece D.B w' ξ u')) ≤ e := by
  have n₀ := Index.N.val_pos.2 pos
  have b₀ := N.size_nonneg.trans hb
  obtain ⟨g, g₀, hg⟩ := exists_pos_mul_lt (sub_pos.2 lt) n.val
  have := T.gap_product p none δ n N.npow (fun _ => N) (fun j => T.gen.β (w + j.val * b))
    (fun j => T.piece D.B (w + j.val * b) ξ (u + j.val * g)) fun j _ => ⟨by rw [Z.npow_succ, mul_comm],
      smul_β_le (by simpa using mul_le_mul_of_nonneg_left hb j.val_nonneg), T.piece_le_β ..,
      T.smul_piece_le _ _ (by push_cast; linarith) (by push_cast; linarith)⟩
  replace this := le_of_mul_le_mul_left (this.trans (n.sum_le (a := e) fun j k => ?_)) n₀
  · refine (T.image_mono _ _ _ _ hδ).trans (le_trans (Rank.gap_mono _ (by simp) ?_) this)
    exact T.hat_mono (T.piece_mono _ _ hw (by linarith))
  have j₀ := j.val_nonneg
  have j₁ := Index.N.val_add_one_le k
  simpa [add_mul, add_assoc] using h (w + j.val * b) (u + (j.val + 1) * g) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)

end Theory
end FiniteCoverTheory.DivisibilityMarkings
