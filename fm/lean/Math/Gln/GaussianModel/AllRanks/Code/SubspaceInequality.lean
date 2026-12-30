import Gln.GaussianModel.AllRanks.Code.FlagSplitting
import Gln.GaussianModel.Ramanujan.Pigeonhole.SlotInequality

noncomputable section
namespace Grand.Code
open GaussianFoundations RamanujanBound RamanujanBound.Pigeon Lin.Sub Finset Function
open scoped BigOperators

variable {L : Lin} [Tensor L] {ι c β : Type} [Fintype ι] [Fintype c]

structure Follows [LinearOrder β] (G : Grading L ι) (key : ι → β) : Prop where
  lower {X : L.Sub ι} {x} (p) : x ∈ X → (∀ q ≠ p, key q ≤ key p → x q = 0) → (fun _ => x p) ∈ G.piece p X
  upper {X : L.Sub ι} {w p} : w ∈ G.piece p X → ∃ x ∈ X, (∀ q, key q < key p → x q = 0) ∧ (fun _ => x p) = w
  pair {f : ι → ℝ} : (∀ p q, key p ≤ key q → f p ≤ f q) → ∀ y : GaussianFoundations.Flag _, y.pair (obs f) = ∑ p, f p * G.level y p

variable (L) in
theorem exists_follows [LinearOrder β] (key : ι → β) : ∃ G : Grading L ι, Follows G key := by
  obtain ⟨_, mono⟩ : ∃ _ : LinearOrder ι, Monotone key :=
    ⟨.lift' (fun p => toLex (key p, Fintype.equivFin ι p)) fun _ => by simp, fun _ _ h => Prod.Lex.monotone_fst _ _ h⟩
  refine ⟨gradingOfOrder, fun p m h => ⟨_, ⟨m, mem_axes.2 fun q n => h q (by grind) (mono (by grind))⟩, by simp⟩,
    fun ⟨x, m, e⟩ => ⟨x, m.1, fun q l => mem_axes.1 m.2 q (mono.reflect_lt l).not_ge, by simpa using e⟩, fun {f} h y => ?_⟩
  rw [← gradingOfOrder.grades.pair_eq y (obs f) fun a b => ?_]; simp [Grading.level]
  have := sum_pieceAt (y a) {i | b ≤ f i} fun p q l => by simpa using (le_trans · (h p q (mono l)))
  simp only [observable_apply, Grading.piece_axes, apply_ite]; simpa [sum_filter] using! this

def graded (G : Grading L ι) (y : GaussianFoundations.Flag (L.Sub ι)) : GaussianFoundations.Flag (L.Sub ι) := diagFlag fun p => y.map (G.piece p)

@[simp] theorem mean_graded (G : Grading L ι) (y) : (graded G y).mean = y.mean := (mean_diagFlag _).trans (G.sum_level y)

theorem pair_diagFlag [Complete L] (t t' : ι → GaussianFoundations.Flag (L.Sub Unit)) : (diagFlag t).pair (diagFlag t') = ∑ p, (t p).pair (t' p) := by
  have := (diagFlag t).norm_add_sq (diagFlag t')
  simp only [diagFlag_add, norm_diagFlag] at this
  simp only [Flag.norm_add_sq, sum_add_distrib, ← mul_sum] at this; linarith

theorem d2_graded [Complete L] (G : Grading L ι) (y z) : (graded G y).d2 (graded G z) ≤ y.d2 z :=
  le_of_sq_le_sq (le_trans (by simp [graded, Flag.d2_sq, norm_diagFlag, pair_diagFlag, sum_add_distrib, mul_sum]) (G.grades.d2_sq_le y z)) (by simp)

def columns {L : Lin} [Finite β] (X : β → L.Sub c) : L.Sub (c × β) := (Lin.Sub.pi X).reindex (.prodComm ..)

@[simp] theorem mem_columns {L : Lin} [Finite β] {X : β → L.Sub c} {x} : x ∈ columns X ↔ ∀ b, (fun v => x (v, b)) ∈ X b := by simp [columns]
@[simp] theorem rk_columns [Fintype β] (X : β → L.Sub c) : rk (columns X) = ∑ b, rk (X b) := by simp [columns]

variable {K : ℝ} {n : ℕ} (H : HardFlag L K n) (i : H.σ)

variable (c) in
abbrev Big := (H.σ → c) × H.α

abbrev cell (p : Big c H) : c := p.1 (H.π p.2 i)
abbrev setCell (p : Big c H) (v : c) : Big c H := (update p.1 (H.π p.2 i) v, p.2)

def inSlot (X : H.σ → L.Sub c) : L.Sub (Big c H) := inter fun p : Big c H => (X (H.π p.2 i)).comap (.pull (setCell H i p))

theorem exists_rest [Nonempty c] : ∃ (β : Type) (_ : Fintype β) (e : c × β ≃ Big c H) (tag : β → H.σ), (∀ p, cell H i (e p) = p.1) ∧
    (∀ p, H.π (e p).2 i = tag p.2) ∧ ∀ X : H.σ → L.Sub c, inSlot H i X = (columns fun b => X (tag b)).reindex e := by
  classical
  inhabit c
  refine ⟨{p : Big c H // cell H i p = default}, inferInstance, ⟨fun p => setCell H i p.2 p.1, fun p => (cell H i p, ⟨setCell H i p default, by simp [cell]⟩),
    fun ⟨v, p, h⟩ => by simp [cell, setCell, ← h], fun _ => by simp [setCell]⟩, fun p => H.π p.1.2 i, by simp [cell], fun _ => rfl, fun X => ?_⟩
  ext x; simp only [inSlot, Lin.Sub.mem_inter, mem_comap, Mat.pull_app, mem_reindex, mem_columns]
  exact ⟨fun h b => h b, fun h p => by simpa [setCell] using h ⟨setCell H i p default, by simp [cell]⟩⟩

variable {H i} {X : H.σ → L.Sub c}

theorem mem_inSlot {x} : x ∈ inSlot H i X ↔ ∀ p : Big c H, (fun v => x (setCell H i p v)) ∈ X (H.π p.2 i) := by simp [inSlot]
theorem inSlot_mem (P : Class L) (h : ∀ j, P (X j)) : P (inSlot H i X) := P.inter fun _ => P.comap (h _)

theorem splits_inSlot {k} (n : k ≠ i) : Splits (cell H k) (inSlot H i X) := fun B x m => mem_inSlot.2 fun p => by
  by_cases h : p.1 (H.π p.2 k) ∈ B <;> simp [cell, n, h, mem_inSlot.1 m p]

variable [Nonempty c]

theorem rk_inSlot : rk (inSlot H i X) = ∑ p : Big c H, rk (X (H.π p.2 i)) / Fintype.card c := by
  obtain ⟨β, _, e, tag, -, t, h⟩ := exists_rest (c := c) H i
  rw [h, ← e.sum_comp]; simp [t, Fintype.sum_prod_type_right, mul_div_cancel₀]

@[simp] theorem inSlot_bot : inSlot H i (fun _ => (⊥ : L.Sub c)) = ⊥ := rk_eq_zero.1 (rk_inSlot.trans (by simp))

theorem rankExcess_along_cell_le_card_div {U} (s : Scale L U c) {r : ℝ} (h : ∀ j, exc (spread s.u (X j)) (X j) ≤ Fintype.card c / r) :
    exc (s.along (cell H i) (inSlot H i X)) (inSlot H i X) ≤ Nat.card (Big c H) / r := by
  have : s.along (cell H i) (inSlot H i X) ≤ inSlot H i fun j => spread s.u (X j) := spread_le.2
    ⟨fun x m => mem_inSlot.2 fun p => le_spread (mem_inSlot.1 m p), fun v x m => mem_inSlot.2 fun p => by
      simpa [cell] using mem_spread (u := s.u) (mem_inSlot.1 m p) v⟩
  grw [excess_of_ge₂ le_spread, this, rk_inSlot, rk_inSlot, ← sum_sub_distrib]
  refine (sum_le_card_nsmul _ _ r⁻¹ fun p _ => ?_).trans (by simp [div_eq_mul_inv])
  grw [← sub_div, ← excess_of_ge₂ le_spread, h, div_div_cancel_left' (by simp)]

variable (c H) in
omit [Nonempty c] in
theorem exists_orders [DecidableEq c] (f : H.α → ℝ) : ∃ (G : (H.σ → H.σ → c → ℝ) → Grading L (Big c H)) (g : (c → ℝ) → Grading L c),
    (∀ o (y : GaussianFoundations.Flag _), y.pair (obs fun p => f p.2) = ∑ p, f p.2 * (G o).level y p) ∧
    (∀ w X, (obs w).meanOn X = ∑ v, w v * rk ((g w).piece v X)) ∧
    (∀ o i X p, (G o).piece p (inSlot H i X) ≤ (g (o i (H.π p.2 i))).piece (cell H i p) (X (H.π p.2 i))) ∧
    ∀ o o' (X : L.Sub _) v v' a, (∀ x ∈ X, (fun p => if p.1 = v' then x (v, p.2) else 0) ∈ X) → (G o).piece (v, a) X ≤ (G o').piece (v', a) X := by
  let key {α : Type} [Fintype α] (f : α → ℝ) (a : α) : ℝ ×ₗ ℕ := toLex (f a, Fintype.equivFin α a)
  have inj {α : Type} [Fintype α] (f : α → ℝ) : Injective (key f) := fun _ => by simp [key, Fin.val_inj]
  choose G h using fun o : H.σ → H.σ → c → ℝ => exists_follows L fun p : Big c H => toLex (key f p.2, ∑ i, key (o i (H.π p.2 i)) (cell H i p))
  choose g k using fun w : c → ℝ => exists_follows L (key w)
  refine ⟨G, g, fun o => (h o).pair fun _ _ l => Prod.Lex.monotone_fst _ _ (Prod.Lex.monotone_fst _ _ l), fun w X => ?_,
    fun o i X p w u => ?_, fun o o' X v v' a row w u => ?_⟩
  · rw [← Flag.pair_ind, Flag.pair_comm, (k w).pair (f := w) fun _ _ l => Prod.Lex.monotone_fst _ _ l]; simp [Grading.level]
  · obtain ⟨x, m, z, rfl⟩ := (h o).upper u
    refine (congrArg (fun p => (fun _ => x p) ∈ _) (show setCell H i p (cell H i p) = p by simp [setCell])).mp ((k _).lower _ (mem_inSlot.1 m p) fun v n l => z _ ?_)
    refine Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, by simpa [cell] using l.lt_of_ne ((inj _).ne n)⟩⟩)
    by_cases e : j = i <;> simp [cell, e]; exact l
  · obtain ⟨x, m, z, rfl⟩ := (h o).upper u
    simpa using (h o').lower (v', a) (row x m) fun q n l => ite_eq_right_iff.2 fun e => z _ (Prod.Lex.toLex_lt_toLex.2
      (.inl ((Prod.Lex.monotone_fst _ _ l).lt_of_ne ((inj f).ne fun k => n (Prod.ext e k)))))

structure Layout (H : HardFlag L K n) (T V : Set Site) (S : H.σ → Set Site) : Prop where
  uniform : H.IsUniform
  lies (t) : On T (H.ν t)
  countable : V.Countable
  flag : T ⊆ V
  tags (j) : S j ⊆ V
  pairwise : Pairwise fun i j => Disjoint (S i) (S j)
  disjoint (j) : Disjoint T (S j)

open Classical in
def weight (ω : Big c H → ℝ) (i j : H.σ) (v : c) : ℝ := ∑ p with (H.π p.2 i, cell H i p) = (j, v), ω p

omit [Nonempty c] in
theorem sum_weight (ω : Big c H → ℝ) (i) (f : H.σ → c → ℝ) : ∑ j, ∑ v, weight ω i j v * f j v = ∑ p, f (H.π p.2 i) (cell H i p) * ω p := by
  classical
  rw [← sum_fiberwise univ fun p : Big c H => (H.π p.2 i, cell H i p), Fintype.sum_prod_type]; simp only [weight, sum_mul]
  congr! 3 with j _ v _ p m; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_filter.1 m).2; exact mul_comm ..

namespace Layout
variable [Complete L] {T V : Set Site} {S : H.σ → Set Site} (h : Layout H T V S) {y z : GaussianFoundations.Flag (L.Sub (Big c H))} {X : H.σ → H.σ → L.Sub c}
include h

theorem sum_le (oy : y.In (On T ·)) (oz : z.In (On V ·)) (e : z.mean = y.mean) (o : ∀ i j, On (S j ∪ Vᶜ) (X i j)) (G : Grading L (Big c H))
    (g : H.σ → H.σ → Grading L c) (fits : ∀ i p, G.piece p (inSlot H i (X i)) ≤ (g i (H.π p.2 i)).piece (cell H i p) (X i (H.π p.2 i))) :
    ∑ i, z.meanOn (inSlot H i (X i)) ≤ ∑ i, ∑ p, rk ((g i (H.π p.2 i)).piece (cell H i p) (X i (H.π p.2 i))) * G.level y p +
      z.d2 y * √(Fintype.card (Big c H) * Fintype.card H.σ) := by
  have := sum_slots_le (y := graded G y) (z := graded G z) h.uniform h.countable h.flag h.tags h.pairwise h.disjoint
    (fun t => diag_mem _ fun _ => G.mem _ _ (oy t)) (fun t => diag_mem _ fun _ => G.mem _ _ (oz t)) (by simpa)
    (fun i j v => (g i j).piece v (X i j)) fun i j v => (g i j).mem _ _ (o i j)
  refine (sum_le_sum fun i _ => ?_).trans (this.trans (add_le_add ((G.pair_obs_le_sum_level ..).trans_eq ?_) (by grw [d2_graded])))
  · have eq (p) := eq_of_le_of_rk_le (fits i p) ((sum_eq_sum_iff_of_le fun p _ => rk_mono (fits i p)).1 (by
      have a := G.grades.rk_eq (inSlot H i (X i))
      simp only [one_mul] at a; rw [a, rk_inSlot, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]; congr! 1 with a
      dsimp only [cell]; rw [← Fintype.card_mul_expect, ← Fintype.card_mul_expect, expect_eval fun v => rk ((g i (H.π a i)).piece v (X i (H.π a i)))]
      simp [expect_eq_sum_div_card _ fun v : c => _, ← (g i (H.π a i)).grades.rk_eq (X i (H.π a i))]) p (mem_univ _)).ge
    simpa only [← eq, ← Flag.pair_ind, ← diagFlag_ind, graded, pair_diagFlag, one_mul] using G.grades.meanOn_le z (inSlot H i (X i))
  · simp only [Grading.level, graded, map_diagFlag, sum_mul]; exact sum_comm

theorem sum_le_rep (oz : z.In (On V ·)) (e : z.mean = (rep (H.σ → c) H.ν).mean) (o : ∀ i j, On (S j ∪ Vᶜ) (X i j)) :
    ∑ i, z.meanOn (inSlot H i (X i)) ≤ (rep (H.σ → c) H.ν).pair (obs fun p => ∑ i, rk (X i (H.π p.2 i)) / Fintype.card c) +
      z.d2 (rep _ H.ν) * √(Fintype.card (Big c H) * Fintype.card H.σ) := by
  classical
  inhabit c
  obtain ⟨G, g, pair, -, fits, same⟩ := exists_orders c H fun a => ∑ i, rk (X i (H.π a i)) / Fintype.card c
  refine (h.sum_le (fun t => (On T).right (h.lies t)) oz e o (G 0) (fun _ _ => g 0) fun _ _ => fits ..).trans (add_le_add (le_of_eq ?_) le_rfl)
  have row (p : Prop) [Decidable p] {X : L.Sub H.α} {x} (m : x ∈ X) : (fun a => if p then x a else 0) ∈ X := by by_cases h : p <;> simp [h, m]
  obtain ⟨w, k⟩ : ∃ w : H.α → ℝ, ∀ p, (G 0).level (rep _ H.ν) p = w p.2 := ⟨fun a => (G 0).level (rep _ H.ν) (default, a), fun p =>
    congrArg Flag.mean (GaussianFoundations.Flag.ext fun t => by
      apply le_antisymm <;> exact same _ _ _ _ _ _ fun x m => mem_right.2 fun v => by simpa only using row _ (mem_right.1 m _))⟩
  simp only [pair 0, sum_mul]; rw [sum_comm (s := univ (α := Big c H))]; simp only [k, Fintype.sum_prod_type_right, ← sum_mul]; congr! 3 with i _ a
  dsimp only [cell]; rw [← Fintype.card_mul_expect, expect_eval fun v => rk ((g 0).piece v (X i (H.π a i)))]
  simp [expect_eq_sum_div_card, ← (g 0).grades.rk_eq (X i (H.π a i))]

theorem exists_levels (oy : y.In (On T ·)) (s : y.In (Splits Prod.fst)) (f : H.α → ℝ) :
    ∃ G : Grading L (Big c H), y.pair (obs fun p => f p.2) = ∑ p, f p.2 * G.level y p ∧ ∀ (z : GaussianFoundations.Flag _) (X : H.σ → H.σ → L.Sub c),
      z.In (On V ·) → z.mean = y.mean → (∀ i j, On (S j ∪ Vᶜ) (X i j)) → ∑ i, z.meanOn (inSlot H i (X i)) ≤
        ∑ i, ∑ j, (obs (weight (G.level y) i j)).meanOn (X i j) + z.d2 y * √(Fintype.card (Big c H) * Fintype.card H.σ) := by
  classical
  obtain ⟨G, g, pair, mean, fits, same⟩ := exists_orders c H f
  refine ⟨G 0, pair 0 y, fun z X oz e o => (h.sum_le oy oz e o (G (weight ((G 0).level y))) (fun i j => g (weight ((G 0).level y) i j))
    fun _ _ => fits ..).trans_eq ?_⟩
  have k (o p) : (G o).level y p = (G 0).level y p := congrArg Flag.mean (GaussianFoundations.Flag.ext fun t => by
    apply le_antisymm <;> refine same _ _ _ _ _ _ fun x m => ?_ <;> convert s t {p.1} x m using 2 with q <;> by_cases e : p.1 = q.1 <;> simp [e, eq_comm])
  simp only [mean, sum_weight, k (weight _)]

end Layout
end Grand.Code
