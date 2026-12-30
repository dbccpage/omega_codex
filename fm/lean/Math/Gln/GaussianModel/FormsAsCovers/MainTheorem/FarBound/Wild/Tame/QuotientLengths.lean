import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.Charts

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Tame

open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational Filter Finset Transport Robustness.Ranks Robustness.Hodge Tests.Filtration
open Grand.Limit (Divisors IsConvex)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {P : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange Y}
  {S : GrMod (Y.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)} {c h k u o : Deg H} {η ρ ε : ℝ} {𝒞 : Set (Deg H)}
  {Γ N : GrMod (𝕋.base.flat.all.deg H) (Spaces 𝕋.base.flat.Cᵐᵒᵖ)} {W : Deg H → Spaces 𝕋.base.flat.Cᵐᵒᵖ} {φ : ∀ c, Γ.obj c ⟶ W c} {G : Deg H → Deg H → ℝ → Prop}

variable (S o φ ε) in
structure Agrees (p : Γ ⟶ N) (b : Deg H) : Prop where
  le : len (N.obj b) ≤ len (S.obj (b + o)) + ε
  onto : len (S.obj (b + o)) - rank (φ b) ≤ ε
  blocks {α β : Type} [Fintype α] [Fintype β] {a} (x : α → β → _) : blockMatrixRank (fun i j => Γ.act a b (x i j) ≫ φ b) ≤ blockMatrixRank (N.act a b <| x · ·) + Fintype.card β * ε

theorem card_idx (p) : (Fintype.card (Idx d p) : ℝ) ≤ 2 ^ (d + 1) := mod_cast (Fintype.card_subtype_le _).trans (by simp)

theorem blockMatrixRank_coef {R : Type} [Ring R] [BigLength R] (𝔸 : Axes (Y.all.deg H) d) (M : GrMod _ (Spaces R)) (p q a b) :
    blockMatrixRank (fun (T : Idx d p) (U : Idx d q) => M.act a b (Koszul.coef 𝔸.cen U.1 T.1).1) = Line.deltaRank 𝔸 M p q a b := by rw [Line.deltaRank, Line.matRank, blockMatrixRank]

theorem defect_succ_eq {R : Type} [Ring R] [BigLength R] (𝔸 : Axes (Y.all.deg H) d) (M : GrMod _ (Spaces R)) (c) : koszulHomologyLength₃ 𝔸 M (c + 𝔸.h) =
    letI δ (j : ℕ) := Line.deltaRank 𝔸 M (j - 1) j (c + j • 𝔸.h) (c + j • 𝔸.h + 𝔸.h)
    ∑ j ∈ range (d + 2), (Fintype.card (Idx d j) * len (M.obj (c + (j + 1) • 𝔸.h)) - δ (j + 1) - δ j) := (Line.flaw_eq_sum_ranks ..).trans <| sum_congr rfl fun j _ => by
  beta_reduce
  rw [show c + 𝔸.h + j • 𝔸.h - 𝔸.h = c + j • 𝔸.h by module, show c + 𝔸.h + j • 𝔸.h = c + (j + 1) • 𝔸.h by module, show c + j • 𝔸.h + 𝔸.h = c + (j + 1) • 𝔸.h by module,
    Nat.cast_succ, add_sub_cancel_right (j : ℤ)]

theorem Agrees.rank_le {p : Γ ⟶ N} {b} (g : Agrees S o ε φ p b) (a s) : rank (Γ.act a b s ≫ φ b) ≤ rank (N.act a b s) + ε := by
  simpa [blockMatrixRank_unit] using g.blocks (a := a) fun _ _ : Unit => s

theorem Agrees.ge {p : Γ ⟶ N} {b} (g : Agrees S o ε φ p b) : len (S.obj (b + o)) ≤ len (N.obj b) + 2 * ε := by
  have := g.rank_le b 1
  simp only [GrMod.act_one, Category.id_comp, rank_id] at this; linarith [g.onto]

section
variable {i j l : ℕ} {x y z s t v : ℝ} (pos : 0 < η) (small : (d + 5) * η ≤ ε) (few : j ≤ d + 2) (card : (i : ℝ) ≤ 2 ^ (d + 1))
include pos small few card

private theorem chain (card' : (l : ℝ) ≤ 2 ^ (d + 1)) (a : v ≤ ε) (b : x ≤ y + i * (j * η)) (c : y ≤ z + i * (v + l * (5 * η)) + η) (e : z ≤ s + l * ε) :
    x ≤ s + 5 * (2 ^ (d + 1)) ^ 2 * ε := by
  have le {x : ℝ} (l : x ≤ d + 5) : x * η ≤ ε := (mul_le_mul_of_nonneg_right l pos.le).trans small
  have p : 0 ≤ ε := small.trans' (by positivity); have one : (1 : ℝ) ≤ 2 ^ (d + 1) := one_le_pow₀ one_le_two
  grw [b, c, e, a, le (x := 5) (by simp), le (x := j) (by norm_cast; omega), card, card']
  nlinarith [mul_le_mul_of_nonneg_right one p, le (x := 1) (by norm_cast; omega)]

private theorem term_le (a : y ≤ z + j * η) (b : x ≤ y + ε) {s' t'} (c : s' ≤ s + 5 * (2 ^ (d + 1)) ^ 2 * ε) (e : t' ≤ t + 5 * (2 ^ (d + 1)) ^ 2 * ε) :
    i * x - s - t ≤ i * z - s' - t' + 12 * (2 ^ (d + 1)) ^ 2 * ε := by
  have p : 0 ≤ ε := small.trans' (by positivity)
  grw [b, a, show (j : ℝ) ≤ d + 5 by norm_cast; omega, small]
  linarith [mul_le_mul_of_nonneg_right (card.trans (le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero)) p]

end

namespace IsReady
variable (w : IsReady S k u o ρ η) (cov : IsCover S Γ u o 𝒞 η G φ) (zero : 0 ∈ 𝒞)
include w cov

omit cov in
theorem delta_le {𝔸 : Axes (𝕋.base.flat.all.deg H) d} {𝔹 : Axes (Y.all.deg H) d} {p : Γ ⟶ N} {a q r} {j : ℕ} (e : 𝔹.h = 𝔸.h + u) (few : DominatedByMultiple X k 1 a) (l : j ≤ d + 2)
    (small : (d + 5) * η ≤ ε) (onto : len (S.obj (a + o)) - rank (φ a) ≤ ε) (near : Agrees S o ε φ p (a + 𝔸.h))
    (le : Line.deltaRank 𝔹 S q r (a + o) (a + 𝔸.h + o + u) ≤ blockMatrixRank (fun (T : Idx d q) (U : Idx d r) => Γ.act a _ (Koszul.coef 𝔸.cen U.1 T.1).1 ≫ φ (a + 𝔸.h)) +
      Fintype.card (Idx d q) * (len (S.obj (a + o)) - rank (φ a) + Fintype.card (Idx d r) * (5 * η)) + η) :
    Line.deltaRank 𝔹 S q r (a + o + j • u) (a + 𝔸.h + o + u + j • u) ≤ Line.deltaRank 𝔸 N q r a (a + 𝔸.h) + 5 * (2 ^ (d + 1)) ^ 2 * ε := by
  have s := (w.shift (b := a + 𝔸.h + o + u) (x := fun (T : Idx d q) (U : Idx d r) => (Koszul.coef 𝔹.cen U.1 T.1).1)
    (by rw [gap_eq, add_sub_cancel_left, ← e]; exact fun _ _ => coef_mem ..) (few.add w.origin) l).2
  exact chain w.pos.1 small l (card_idx q) (card_idx r) onto s le (near.blocks _)

theorem exists_defect_quotient_le (am : IsAmple (Y.all.rich H) h) (f : DominatedByMultiple X k 1 h) (small : (d + 5) * η ≤ ε) : ∃ 𝔸 : Axes (𝕋.base.flat.all.deg H) d, 𝔸.h = h ∧ ∀ ⦃N⦄ ⦃p : Γ ⟶ N⦄ ⦃c⦄,
    (∀ j ≤ d + 3, c + j • h ∈ 𝒞 ∧ DominatedByMultiple X k 1 (c + j • h) ∧ len (S.obj (c + j • h + o)) - rank (φ (c + j • h)) ≤ ε ∧ Agrees S o ε φ p (c + j • h + h)) →
    koszulHomologyLength₃ 𝔸 N (c + h) ≤ (2 * flawCostConstant d (d + 1) + (d + 2) * (12 * (2 ^ (d + 1)) ^ 2)) * ε := by
  obtain ⟨𝔸, 𝔹, rfl, late, ranks⟩ := cov.exists_axes w.pos.1 am w.big.convex w.weak w.big.nonneg
  refine ⟨𝔸, rfl, fun N p c rows => ?_⟩
  have η0 := w.pos.1; have d0 := d.cast_nonneg (α := ℝ); have ε0 : η ≤ ε := by nlinarith
  choose z coef using exists_coef (d := d)
  have step (j : ℕ) : c + j • 𝔸.h + 𝔸.h = c + (j + 1) • 𝔸.h := by module
  obtain ⟨n, e, ranks⟩ := (late.and <| (Set.finite_Iio (d + 3)).eventually_all.2 fun j l => ranks (b := c + j • 𝔸.h + 𝔸.h) (rows j (le_of_lt l)).1
    (by rw [step]; exact (rows (j + 1) l).1) (add_sub_cancel_left ..) fun (T : Idx d (j - 1)) (U : Idx d j) => z U T).exists
  have back {Y : X.Over} (𝔸 : Axes (Y.all.deg H) d) (U T) : ∑ i, z U T i • 𝔸.x i = (Koszul.coef 𝔸.cen U T).1 := (coef U T 𝔸.cen).symm
  simp only [back, blockMatrixRank_coef] at ranks
  have old := w.chart_koszulDefect_le (c := c + o + (𝔹 n).h) (j := 1 + 1 + (1 + 1)) am f e (by simpa only [e.1, zero_smul, add_zero] using ((rows 0 (by simp)).2.1.add w.origin).add (f.add w.step))
  rw [defect_succ_eq] at old ⊢
  refine (sum_le_sum fun j m => ?_).trans (sum_add_distrib.trans_le ((add_le_add old (sum_const (12 * (2 ^ (d + 1)) ^ 2 * ε)).le).trans (by grw [ε0]; simp; linarith)))
  rw [mem_range] at m
  have delta (j : ℕ) (l : j ≤ d + 2) := have r := rows j (by omega); w.delta_le e.1 r.2.1 l small r.2.2.1 r.2.2.2 (ranks j (Nat.lt_succ_of_le l))
  have a := (w.shift (α := Empty) (β := Empty) (b := 0) (x := 0) (j := j + 1) (·.elim) ((rows (j + 1) (by omega)).2.1.add w.origin) m).1
  have b := (rows j (by omega)).2.2.2.le
  have x (j : ℕ) : c + o + j • (𝔹 n).h + (𝔹 n).h = c + j • 𝔸.h + 𝔸.h + o + u + j • u := by rw [e.1]; module
  have y (j : ℕ) : c + o + j • (𝔹 n).h = c + j • 𝔸.h + o + j • u := by rw [e.1]; module
  rw [step] at b; beta_reduce; rw [x, x, y, y]
  exact term_le η0 small m (card_idx j) a b (delta (j + 1) m) (delta j m.le)

def rowCost (d n : ℕ) : ℝ := 2 * flawCostConstant d (d + 1) + 13 * d + 15 + 48 * (n + 1) ^ 2

include zero in
theorem exists_agrees {T D : Finset (Deg H)} (few : #T ≤ n ∧ #D ≤ n) (rows : ∀ b ∈ T, b ∈ 𝒞 ∧ IsAmple (Y.all.rich H) b ∧ DominatedByMultiple X k 1 b ∧ ∀ z ∈ D, b + -z ∈ 𝒞)
    (kill : ∀ z ∈ D, 0 ≤ z.1 ∧ ∀ a, rank (S.act a (a + z) (Y.all.of z 1)) ≤ 0) :
    ∃ (N : _) (p : Γ ⟶ N), Epi p ∧ (∀ z ∈ D, ∀ a, N.act a (a + z) (𝕋.base.flat.all.of z 1) = 0) ∧ ∀ b ∈ T, Agrees S o (rowCost d n * η) φ p b := by
  classical
  have η0 := w.pos.1; have := mul_nonneg (flawCostConstant d (d + 1)).cast_nonneg η0.le; have := mul_nonneg d.cast_nonneg η0.le; have := mul_nonneg n.cast_nonneg η0.le
  let y (z : D) : Axes.Form (𝕋.base.flat.all.deg H) := ⟨z, _, of_mem _ 1, of_central (x := 1) (𝕋.base.flat.all.one (kill z z.2).1)⟩
  obtain ⟨N, p, _, z, near⟩ := exists_quotient φ (𝒞 := T) (D := univ.image y) (η := 24 * η) ⟨few.1, card_image_le.trans (by simpa using few.2)⟩ (by positivity)
    (fun a i b j => cov.stable (rows a i).1 (rows b j).1) <| forall_mem_image.2 fun z _ b m => by
      obtain ⟨z0, l⟩ := kill z z.2
      have e := cov.kill ((rows b m).2.2.2 z z.2) (rows b m).1 (by simpa)
      rw [sub_add_cancel_left, neg_neg, add_comm z.1, ← mul_one (1 : Y.Ring), of_mul (Y.all.one w.big.nonneg) (Y.all.one z0) rfl, S.act_mul _ _ (of_mem z.1 1) (add_comm ..)] at e
      exact e.trans ((add_le_add ((rank_comp_le_left ..).trans (l _)) le_rfl).trans (by linarith))
  refine ⟨N, p, ‹_›, fun g m a => zero_of_epi_comp (p.app a) (z (y ⟨g, m⟩) (mem_image_of_mem _ (mem_univ _)) a), fun b m => ?_⟩
  obtain ⟨i, am, f, -⟩ := rows b m
  unfold rowCost
  refine ⟨by nlinarith [(near b m).1, cov.le i], by nlinarith [w.onto cov zero i am f], fun x => ((near b m).2 _).trans (add_le_add ?_ (by gcongr _ * ?_; nlinarith))⟩
  simpa only [p.comm] using comp_blockMatrixRank_le _ _

end IsReady

end FormsAsCovers.Summit.Far.Tame
