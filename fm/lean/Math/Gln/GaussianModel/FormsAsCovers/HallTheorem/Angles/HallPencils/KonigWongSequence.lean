import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.HallQuiver

namespace FormsAsCovers.Hall.Angles

open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Finset
open Tuples (img pre mem_img mem_pre img_le_iff)
open Tuples.Stable (matMap)

variable {N : Lin} [Ranked N] {𝓛 : AddSubgroup (Op N)} {d e e' ε : ℝ} {C C' : N.Sub Unit} {M M' W W' : Op N} {P : Class N}

theorem le_rk_null {μ : Type} [Fintype μ] [DecidableEq μ] {E X : μ → μ → Op N} (u : IsUnits E) (c : ∀ i j p q, Commute (E i j) (X p q)) :
    Fintype.card μ * (1 - ‖∑ p, ∑ q, E p q * X p q‖) ≤ rk (Op.null X) := by
  let f := matMap fun q o => E o q
  have inv : Function.LeftInverse f f := fun v => funext fun o => by
    simp [f, ← Op.mul_apply, u.mul, DFunLike.ite_apply]; rw [← Op.sum_apply, u.sum]; rfl
  rw [← Op.rk_ker, ← Nat.card_eq_fintype_card, ← rk_pow, ← f.rk_image_eq _ inv.injective]
  refine rk_mono (Lin.Map.image_le_iff.2 fun v m => Lin.Map.mem_preimage.2 (Op.mem_null.2 fun p => ?_))
  simp only [f, Tuples.Stable.matMap_apply, map_sum, ← Op.mul_apply]; rw [sum_comm]
  refine sum_eq_zero fun o _ => ?_
  rw [← Op.sum_apply, show ∑ q, X p q * E o q = E o p * ∑ p, ∑ q, E p q * X p q by simp [mul_sum, u.mul', ← (c ..).eq], Op.mul_apply,
    Op.mem_ker.1 (Lin.Sub.mem_pow.1 m o), map_zero]

variable (𝓛 d) in
def Reached (C : N.Sub Unit) (e : ℝ) : Prop := ∃ (μ : Type) (_ : Fintype μ) (X : μ → μ → 𝓛) (r : μ → 𝓛),
  rk (Op.null fun p q => (X p q).1) ≤ d * Fintype.card μ + e ∧ ∀ c ∈ C, ∃ v ∈ Op.null fun p q => (X p q).1, ∑ q, (r q).1 (v q) = c ()

theorem Reached.bot : Reached 𝓛 d ⊥ 0 := ⟨Empty, inferInstance, 0, 0, (rk_le_card _).trans (by simp), by simp⟩

theorem Reached.sup (h : Reached 𝓛 d C e) (h' : Reached 𝓛 d C' e') : Reached 𝓛 d (C ⊔ C') (e + e') := by
  obtain ⟨μ, _, X, r, l, h⟩ := h
  obtain ⟨ν, _, Y, s, l', h'⟩ := h'
  have k : Op.null (fun p q => (Matrix.fromBlocks (.of X) 0 0 (.of Y) p q).1) = (Op.null fun p q => (X p q).1).prod (Op.null fun p q => (Y p q).1) := by ext; simp
  refine ⟨μ ⊕ ν, inferInstance, Matrix.fromBlocks (.of X) 0 0 (.of Y), Sum.elim r s, ?_, fun _ i => ?_⟩ <;> rw [k]
  · simp; linarith
  obtain ⟨a, m, b, n, rfl⟩ := Lin.Sub.mem_sup.1 i
  obtain ⟨v, m, p⟩ := h a m
  obtain ⟨w, n, q⟩ := h' b n
  exact ⟨Sum.elim v w, Lin.Sub.mem_prod.2 ⟨m, n⟩, by simp [p, q]⟩

theorem Reached.finsetSup {α : Type} {s : Finset α} {C : α → N.Sub Unit} (h : ∀ a ∈ s, Reached 𝓛 d (C a) e) : Reached 𝓛 d (s.sup C) (#s * e) := by
  induction s using Finset.cons_induction with
  | empty => simpa using .bot
  | cons a s n k => rw [sup_cons, card_cons]; convert (h a (by simp)).sup (k fun b m => h b (by simp [m])) using 1; push_cast; ring

theorem Reached.mono (h : Reached 𝓛 d C e) (l : e ≤ e') : Reached 𝓛 d C e' := let ⟨μ, i, X, r, a, b⟩ := h; ⟨μ, i, X, r, by linarith, b⟩

theorem Reached.step (h : Reached 𝓛 d C e) (M M' : 𝓛) : Reached 𝓛 d (img M'.1 (pre M.1 C)) (e + (1 - ‖M.1‖ - d) - exc C M.1.range) := by
  obtain ⟨μ, _, X, r, l, h⟩ := h
  let Y (p q : Option μ) : 𝓛 := p.elim (q.elim M (-r)) fun p => q.elim 0 (X p)
  have k (v) : v ∈ Op.null (fun p q => (Y p q).1) ↔ M.1 (v none) = ∑ q, (r q).1 (v q) ∧ (fun q : μ => v q) ∈ Op.null fun p q => (X p q).1 := by
    simp [Y, Option.forall, add_neg_eq_zero]
  refine ⟨Option μ, inferInstance, Y, (·.elim M' 0), ?_, fun c m => ?_⟩
  · generalize Op.null (fun p q => (Y p q).1) = B at *
    generalize Op.null (fun p q => (X p q).1) = A at *
    let f := matMap fun (_ : Unit) q => (r q).1
    have h₁ : rk (B ⊓ Lin.Sub.ker (.pull some)) ≤ rk M.1.ker := by
      rw [← rk_map_eq (f := .pull fun _ : Unit => none) (by simp +contextual [funext_iff, Option.forall])]
      exact rk_mono (map_le_iff.2 fun v => by simp +contextual [k, funext_iff])
    have h₂ : B.map (.pull some) ≤ A ⊓ f.preimage M.1.range := map_le_iff.2 fun v m => by simpa [f] using ⟨((k v).1 m).2, _, ((k v).1 m).1⟩
    have h₃ : exc C M.1.range ≤ exc A (f.preimage M.1.range) := le_trans
      (excess_mono₃ (fun c m => Lin.Map.mem_image.2 ((h c m).imp fun _ => .imp_right fun e => funext fun _ => e)) (f.gc.l_u_le _)) (f.excess_image_le₄ ..)
    rw [Op.rk_ker] at h₁; rw [excess_eq_rank_sub_rank_inf₂ A] at h₃; rw [Fintype.card_option]; push_cast
    linarith [rk_exact (.pull some) B, rk_mono h₂]
  obtain ⟨x, m, p⟩ := mem_img.1 m
  obtain ⟨v, m, q⟩ := h _ (mem_pre.1 m)
  exact ⟨(·.elim x v), (k _).2 ⟨q.symm, m⟩, by simpa⟩

variable (𝓛 P) in
def Follows (W : Op N) : Prop := ∀ δ > 0, ∃ n, ∀ K, P K → ∃ E : Finset 𝓛, #E ≤ n ∧ exc (img W K) (E.sup (img ·.1 K)) ≤ δ

theorem Follows.zero : Follows 𝓛 P 0 := fun _ p => ⟨0, fun _ _ => ⟨∅, by simpa using p.le⟩⟩

theorem Follows.add (h : Follows 𝓛 P W) (h' : Follows 𝓛 P W') : Follows 𝓛 P (W + W') := fun δ p => by
  classical
  obtain ⟨n, h⟩ := h _ (half_pos p)
  obtain ⟨n', h'⟩ := h' _ (half_pos p)
  refine ⟨n + n', fun K m => ?_⟩
  obtain ⟨E, a, b⟩ := h K m
  obtain ⟨E', a', b'⟩ := h' K m
  exact ⟨E ∪ E', (card_union_le ..).trans (by lia), (excess_mono₃ Tuples.img_add_le sup_union.ge).trans ((excess_sup_sup ..).trans (by linarith))⟩

omit [Ranked N] in
theorem img_mem (h : P M.graph) (c : P C) : P (img M C) := P.map (P.inf h (P.comap c))

omit [Ranked N] in
theorem sup_img_mem {α : Type} {M : α → Op N} (h : ∀ a, P (M a).graph) (c : P C) (E : Finset α) : P (E.sup fun a => img (M a) C) :=
  sup_induction P.bot (fun _ a _ b => P.sup a b) fun a _ => img_mem (h a) c

theorem Follows.norm_le (h : Follows 𝓛 P W) (mem : ∀ M : 𝓛, P M.1.graph)
    (flat : ∀ (μ : Type) [Fintype μ] [Nonempty μ] (X : μ → μ → 𝓛), ∃ M : 𝓛, Fintype.card μ * (1 - ‖M.1‖) ≤ rk (Op.null fun p q => (X p q).1)) (pos : 0 < ε) :
    ∃ M : 𝓛, ‖W‖ ≤ ‖M.1‖ + ε := by
  by_contra! big
  let m := ⨆ M : 𝓛, ‖M.1‖
  have le (M : 𝓛) : ‖M.1‖ ≤ m := le_ciSup (f := fun M : 𝓛 => ‖M.1‖) ⟨1, Set.forall_mem_range.2 fun _ => rk_le_one _⟩ M
  replace big : m ≤ ‖W‖ - ε := ciSup_le fun M => by linarith [big M]
  have nonneg {C e} : Reached 𝓛 (1 - m) C e → 0 ≤ e := fun ⟨μ, _, X, _, l, _⟩ => by
    cases isEmpty_or_nonempty μ
    · simpa using (rk_nonneg _).trans l
    obtain ⟨M, k⟩ := flat μ X
    linarith [mul_le_mul_of_nonneg_left (le M) (Fintype.card μ).cast_nonneg]
  obtain ⟨n, h⟩ := h (ε / 3) (by positivity)
  have grow (t : ℕ) : ∀ e > 0, ∃ C, P C ∧ Reached 𝓛 (1 - m) C e ∧ t * (ε / 3) ≤ rk C := by
    induction t with
    | zero => exact fun e p => ⟨⊥, P.bot, Reached.bot.mono p.le, by simp⟩
    | succ t k =>
      intro e p
      obtain ⟨η, η0, small, less⟩ : ∃ η > 0, n * η ≤ e ∧ η ≤ ε / 3 :=
        let ⟨η, a, b⟩ := exists_pos_mul_lt p n; ⟨min η (ε / 3), by positivity, le_trans (by gcongr; simp) b.le, by simp⟩
      obtain ⟨C, c, r, l⟩ := k _ (half_pos η0)
      obtain ⟨M, near⟩ := exists_lt_of_lt_ciSup (sub_lt_self m (half_pos η0))
      have c : P (pre M.1 C) := P.map (P.inf (mem M) (P.comap c))
      obtain ⟨E, few, span⟩ := h _ c
      refine ⟨_, sup_img_mem mem c E, (Reached.finsetSup (e := η) fun M' _ => (r.step M M').mono (by linarith [exc_nonneg C M.1.range])).mono
        (le_trans (by gcongr) small), ?_⟩
      have h₁ := Tuples.Stable.exc_img_eq_exc_pre M.1 ⊤ C
      rw [Tuples.img_top, excess_swap₂, excess_of_ge₂ le_top] at h₁
      have h₂ := rk_mono (inf_le_right (a := pre M.1 C) (b := W.ker))
      simp at h₁ h₂ ⊢
      linarith [nonneg (r.step M 0), Tuples.Stable.rk_img W (pre M.1 C), rk_le_rk_add_excess (img W (pre M.1 C)) (E.sup (img ·.1 (pre M.1 C))), le M]
  obtain ⟨t, l⟩ := exists_lt_nsmul (show 0 < ε / 3 by positivity) 1
  obtain ⟨C, -, -, k⟩ := grow t 1 one_pos
  rw [nsmul_eq_mul] at l; linarith [rk_le_one C]

end FormsAsCovers.Hall.Angles
