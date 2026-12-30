import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDivisorRoot
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.DenominatorBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.VanishingSupports

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Boundary
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Grand.GradedComplexes
open Grand.Limit (Divisors IsConvex)
open Hecke (Killed)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {Y : X.Over} {h v : Deg H} {E : Y.Cx H} {C : ℝ}
  {σ : Stability (Y.Cx H)}

variable (h E C σ) in
structure OnShares (τ : Y.Cx H → ℝ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  add ⦃I J T⦄ : IsExt I J T → IsShare σ E I h C (lastPiecesConstCost C) (Y.all.rich H) → IsShare σ E T h C (lastPiecesConstCost C) (Y.all.rich H) → τ J = τ I + τ T
  le ⦃I⦄ : IsShare σ E I h C (lastPiecesConstCost C) (Y.all.rich H) → |τ I| ≤ c * size h I

set_option maxHeartbeats 800000 in
theorem abs_le_of_parts (F : IsFrame (Y.all.rich H) h C σ) (nef : h ∈ (Y.all.rich H).nef) (reg : Regular (Y.all.rich H) h E) {S : ℕ → Deg H} {m K : ℕ} (pos : 0 < K)
    (zero : S 0 = 0) (mono : Monotone (S · |>.1)) (kills : Killed (S (m + 1)) E) (small : Dom (Y.all.rich H) ((80 * C)⁻¹ • h) (S (m + 1)))
    (tiny : ∀ i ≤ m + 1, Dom (Y.all.rich H) ((80 * C)⁻¹ • h) ((K : ℝ)⁻¹ • S i)) {δ θ a b c : ℝ} (mδ : δ ∈ Set.Icc 0 (20 * C)⁻¹) (mθ : θ ∈ Set.Icc 0 1) (v0 : 0 ≤ v.1)
    (narrow : Dom (Y.all.rich H) (δ • h) (K • v)) (eff : X.Effective (θ • h.1 - (((K : ℝ)⁻¹ • (S (m + 1) - S m)).1 - v.1)⁺)) {τ} (t : OnShares h E C σ τ c)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (each : ∀ i < m, ∀ ⦃I⦄, IsShare σ E I h C (lastPiecesConstCost C) (Y.all.rich H) → σ.Between (-(Real.pi / 4)) (1 / 4) I →
      Killed ((K : ℝ)⁻¹ • (S (i + 1) - S i)) I → |τ I| ≤ a * size h I + b) :
    |τ E| ≤ 290 * C ^ 4 * a * size h E + 11 * lastPiecesConstCost C * cost d 1 * C ^ 3 * (c * (1 + cost d 3)) * (along h (K • v) E + δ * size h E) +
      (K * (m + 1) : ℕ) * (b + c * (1 + cost d 3) * cost d 1 * lastPiecesConstCost C * gauge h θ E) := by
  have C1 := F.one_le; have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d 3; have c0 := t.nonneg; have g0 : 0 ≤ gauge h θ E := gauge_nonneg mθ.1
  have s0 : 0 < lastPiecesConstCost C := by unfold lastPiecesConstCost; positivity
  let D (j : ℕ) : Deg H := (K : ℝ)⁻¹ • ((j / (m + 1)) • S (m + 1) + S (j % (m + 1)))
  have step (j) : D (j + 1) - D j = (K : ℝ)⁻¹ • (S (j % (m + 1) + 1) - S (j % (m + 1))) := by
    obtain e | l := (Nat.le_of_lt_add_one (j.mod_lt m.add_one_pos)).eq_or_lt
    · have z : (j + 1) % (m + 1) = 0 := Nat.succ_mod_succ_eq_zero_iff.2 e
      simp only [D, z, Nat.succ_div_of_mod_eq_zero z, e, zero]; module
    have z : (j + 1) % (m + 1) = j % (m + 1) + 1 := by rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [D, z, Nat.succ_div_of_mod_ne_zero (z ▸ Nat.add_one_ne_zero _)]; module
  have gap (i) : 0 ≤ (S (i + 1) - S i).1 := sub_nonneg.2 (mono i.le_succ)
  have up (j) : 0 ≤ (D (j + 1) - D j).1 := step j ▸ smul_nonneg (by positivity : 0 ≤ (K : ℝ)⁻¹) (gap _)
  have prod {D : ℕ → Deg H} (z : D 0 = 0) (up : ∀ j, 0 ≤ (D (j + 1) - D j).1) (n) :
      0 ≤ (D n).1 ∧ ∏ j ∈ range n, (Y.all.cox H).form (D (j + 1) - D j) = (Y.all.cox H).form (D n) := by
    induction n with
    | zero => simp [z, Tests.Cox.form_zero]
    | succ n ih => exact ⟨ih.1.trans (sub_nonneg.1 (up n)), by rw [prod_range_succ, ih.2, ← (Y.all.cox H).form_add ih.1 (up n), add_sub_cancel]⟩
  have power : (Y.all.cox H).form v ^ K = (Y.all.cox H).form (K • v) := by simpa [add_smul] using (prod (D := (· • v)) (by simp) (by simpa [add_smul, add_mul]) K).2
  have dom {j} (l : j ≤ K * (m + 1)) : Dom (Y.all.rich H) (((80 * C)⁻¹ + (80 * C)⁻¹) • h) (D j) := by
    have := small.smul (x := (K : ℝ)⁻¹ * (j / (m + 1) : ℕ)) (by positivity)
    rw [smul_smul, mul_smul _ _ (S _), Nat.cast_smul_eq_nsmul] at this
    simp only [D, add_smul, smul_add]
    exact (this.of_le nef (mul_le_of_le_one_left (by positivity) (inv_mul_le_one_of_le₀ (mod_cast Nat.div_le_of_le_mul (by linarith)) K.cast_nonneg))).add
      (tiny _ (j.mod_lt m.add_one_pos).le)
  have one {x g} (l : 1 ≤ x) (k : Dom (Y.all.rich H) (x⁻¹ • h) g) : Dom (Y.all.rich H) h g := one_smul ℝ h ▸ k.of_le nef (inv_le_one_of_one_le₀ l)
  rw [← Hecke.loss_form (W := K • v) (nsmul_nonneg v0 K), ← power]
  refine F.alternate nef (F.narrow reg) pos mδ (by rwa [Tests.Cox.form_g]) (y := fun j => (Y.all.cox H).form (D (j + 1) - D j)) (d := D) (fun _ => Tests.Cox.form_g ..)
    (fun i j l top => ?_) ?_ (w := fun j => if j % (m + 1) = m then c * (1 + cost d 3) else 0) a0 (by positivity) (fun j => by dsimp; positivity) ?_ t.add
    (fun I s => (t.le s).trans (mul_le_mul_of_nonneg_right (by nlinarith) (size_nonneg ..))) fun j _ I s angles (k : Killed _ I) => ?_
  · have := (dom top).add (dom (l.trans top)).neg
    rw [← add_smul, ← sub_eq_add_neg] at this
    exact this.of_le nef (le_of_eq (by ring))
  · rwa [(prod (by simp [D, zero]) up _).2, show D (K * (m + 1)) = S (m + 1) by simp [D, zero, ← Nat.cast_smul_eq_nsmul ℝ, pos.ne']]
  · have := Nat.count_modEq_card (K * (m + 1)) m.add_one_pos m
    simp [Nat.count_eq_card_filter_range, Nat.ModEq] at this
    simp [← sum_filter, this]
  have := size_nonneg h I
  have p := up j
  rw [step] at k p
  split_ifs with e
  swap
  · grw [each _ ((Nat.le_of_lt_add_one (j.mod_lt m.add_one_pos)).lt_of_ne e) s angles k]
    simp only [zero_mul, add_zero, add_le_add_iff_left, le_add_iff_nonneg_right]; positivity
  rw [e] at k p
  have thin : thinAt h θ I ≤ lastPiecesConstCost C * gauge h θ E := thin_le_of (by positivity) fun x u n => by
    grw [s.3 x mθ.1 mθ.2 (.refl ((Y.all.rich H).nef.smul_mem mθ.1 nef)), loss_le_thin u n]; rfl
  have dw := (tiny _ le_rfl).add (tiny m m.le_succ).neg
  have dv := narrow.smul (x := (K : ℝ)⁻¹) (by positivity)
  rw [← add_smul, ← sub_eq_add_neg, ← smul_sub (K : ℝ)⁻¹ (S (m + 1)) (S m)] at dw
  rw [smul_smul, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)] at dv
  grw [t.le s, ← mul_nonneg a0 this, size_le_loss k, Hecke.loss_form p, Hecke.loss_form v0, along_le_of_effective nef p v0
    (one (x := 40 * C) (by linarith) (dw.of_le nef (le_of_eq (by ring))))
    (one (x := 20 * C) (by linarith) (dv.of_le nef ((mul_le_of_le_one_left mδ.1 K.cast_inv_le_one).trans mδ.2))) mθ.1 mθ.2 eff, thin]
  linarith

end FormsAsCovers.Summit.Boundary
