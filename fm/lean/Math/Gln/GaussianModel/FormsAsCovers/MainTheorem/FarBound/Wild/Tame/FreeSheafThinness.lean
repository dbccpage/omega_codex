import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.QuotientLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.FineSheafApproximation

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Tame

open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational Finset Transport Transport.Frame Robustness.Ranks Robustness.Hodge
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open FormsAsCovers.Language.Thick (coh)

variable {P : Type} [Divisors P] {d k : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {u : Deg H} {r : ℝ}

theorem add_pow_le_linear {x y θ : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (m : θ ∈ Set.Icc 0 1) (d : ℕ) : (x + θ * y) ^ d - x ^ d ≤ θ * (x + y) ^ d := by
  have := (convexOn_pow d).2 p (add_nonneg p q) (sub_nonneg.2 m.2) m.1 (sub_add_cancel ..)
  rw [show (1 - θ) • x + θ • (x + y) = x + θ * y by simp; ring] at this
  simp only [smul_eq_mul] at this; linarith [mul_nonneg m.1 (pow_nonneg p d)]

set_option maxHeartbeats 400000 in
theorem free_le (𝕋 : Summit.Near.EvenSiteBaseChange Y) (pos : 0 < r) (big : X.IsBig u) (one : 1 ≤ k) :
    letI F := (tw _ _ u).obj (Free.sheaf 𝕋.base pos H).cx; letI Λ := (d + 1) * (r * X.vol u * ((d + 2) * k) ^ d)
    size (k • u) F ≤ Λ ∧ ∀ θ ∈ Set.Icc 0 1, thinAt (k • u) θ F ≤ θ * Λ := by
  obtain ⟨(j : free 𝕋 u pos ⟶ _), iso⟩ := exists_toCoh (Free.sheaf 𝕋.base pos H) (hasRows 𝕋 pos) u
  generalize (tw _ _ u).obj (Free.sheaf 𝕋.base pos H).cx = F at *
  have row {a} (x : ℝ) (p : 0 ≤ x := by positivity) (e : a + u = x • u := by module) :
      isoError (j.app a) = 0 ∧ irreg F a = 0 ∧ len ((free 𝕋 u pos).obj a) = r * X.vol u * x ^ d ∧ len ((coh 0 F).obj a) = r * X.vol u * x ^ d := by
    have c : IsConvex (a + u).1 := e ▸ Divisors.smul_mem p big.convex; have := (iso a c).1
    have l : len ((free 𝕋 u pos).obj a) = r * X.vol u * x ^ d :=
      ((Rate.Fast.len_toSpaces (hasRows 𝕋 pos) (a + u)).trans (Free.dim_module c)).trans (by rw [e, Submodule.coe_smul, X.vol_smul big.convex p]; ring)
    exact ⟨by linarith [isoError_eq (j.app a), rank_of_mono (j.app a), rank_of_epi (j.app a)], (iso a c).2, l, (rank_of_epi (j.app a)).symm.trans ((rank_of_mono _).trans l)⟩
  have := big.pos
  have le {n} (m : n ∈ range (d + 1)) : n * k + 1 + k ≤ (d + 2) * (k : ℝ) := by norm_cast; nlinarith [mem_range.1 m]
  refine ⟨(size_eq_sum ..).trans_le ((sum_le_card_nsmul _ _ _ fun n m => ?_).trans_eq (by rw [card_range, nsmul_eq_mul, Nat.cast_succ])), fun θ t => ?_⟩
  · obtain ⟨-, z, -, e⟩ := row (a := n • k • u) (n * k + 1)
    rw [sub_eq_zero.1 z, e]; gcongr; linarith [le m, k.cast_nonneg (α := ℝ)]
  have := t.1
  refine thin_le_units (by positivity) fun s m i => (sum_le_card_nsmul _ _ (r * X.vol u * (θ * ((d + 2) * k) ^ d)) fun n l => ?_).trans_eq (by simp; ring)
  obtain ⟨⟨a₁, a₂, a₃, a₄⟩, b₁, b₂, b₃, b₄⟩ := And.intro (row (a := n • k • u) (n * k + 1)) (row (a := n • k • u + θ • k • u) (n * k + 1 + θ * k))
  have e := rank_unit (u := u) (pos := pos) (Summit.Model.Over.mem_step m (n • k • u)) (i.map _)
  have f := (abs_le.1 (miss_near j (n • k • u) (n • k • u + θ • k • u) (𝕋.base.flat.all.of (θ • k • u) s))).1
  rw [add_sub_cancel_left] at e; rw [miss, miss, e, a₁, b₁, a₃, b₃, b₄] at f
  grw [lossAt_le_irreg, isoError_eq, a₂, b₂, a₄, b₄, ← le l, ← add_pow_le_linear (by positivity) k.cast_nonneg t]; linarith

structure IsSet {𝕋 : Summit.Near.EvenSiteBaseChange Y} {n} (R : Summit.Model.Matrices Y.all 𝕋.base.C n) (S : GrMod (Y.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)) (D : Set (P → ℝ)) (k u : Deg H)
    (ρ η m : ℝ) : Prop extends IsReady S k u 0 ρ η where
  shows : Shows R S
  large : X.IsBig H ∧ ∃ δ > (0 : ℝ), δ • H.1 ≤ u
  fills : ∃ (j : _) (v : Fin j → Fin (n (0 - u - u)) → _), FillsBy R v 0 ρ η
  size ⦃a⦄ : DominatedByMultiple X k 1 a → len (S.obj a) ≤ m
  kill (z : Deg H) : z.1 ∈ D → ∀ a, rank (S.act a (a + z) (Y.all.of z 1)) ≤ 0

def IsInitialRayRow (ℛ : Finset (Deg H)) (h : Deg H) (J : ℕ) (b : Deg H) : Prop := ∃ c ∈ ℛ, ∃ j ≤ J, c + j • h + h = b

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_rays (B J n : ℕ) : ∃ C ≥ 1, ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃H⦄ ⦃𝕋 : Summit.Near.EvenSiteBaseChange Y⦄ ⦃ν R S⦄ ⦃D : Finset (P → ℝ)⦄ ⦃h u : Deg H⦄ ⦃ρ η m r ℛ⦄,
    IsSet (𝕋 := 𝕋) (n := ν) R S D ((B + (J + d + 5)) • h) u ρ η m → IsAmple (Y.all.rich H) h → AreSmall Y D h → #ℛ ≤ n ∧ #D ≤ n →
    (∀ c ∈ ℛ, (c = 0 ∨ c - h ∈ (Y.all.rich H).nef) ∧ B • h - c ∈ (Y.all.rich H).nef) → ∀ pos : 0 < r, m < r * X.vol u * ρ →
    ∃ (M : _) (p : free 𝕋 u pos ⟶ M) (𝔸 : Axes _ d), Epi p ∧ 𝔸.h = h ∧ (∀ z : Deg H, z.1 ∈ D → ∀ a, M.act a (a + z) (𝕋.base.flat.all.of z 1) = 0) ∧ ∀ b, IsInitialRayRow ℛ h J b →
      koszulHomologyLength₃ 𝔸 M b ≤ C * η ∧ |len (M.obj b) - len (S.obj b)| ≤ C * η ∧ ∀ a x, IsInitialRayRow ℛ h J a → IsConvex (b - a).1 → FillsOdd R a (b + u) x →
        ∀ s ∈ 𝕋.base.flat.all.sec ↑(b - a), IsUnit s → miss M a b (𝕋.base.flat.all.of (b - a) s) ≤ x + C * η := by
  classical
  obtain ⟨E, hE⟩ : ∃ E, IsReady.rowCost d (n * (J + d + 5)) = E := ⟨_, rfl⟩
  obtain ⟨A, A0, hA⟩ : ∃ A ≥ (0 : ℝ), 2 * flawCostConstant d (d + 1) + (d + 2) * (12 * (2 ^ (d + 1)) ^ 2) = A := ⟨_, by positivity, rfl⟩
  have big : d + 8 ≤ E := by rw [← hE, IsReady.rowCost, ← sub_nonneg]; ring_nf; positivity
  have d0 := d.cast_nonneg (α := ℝ)
  refine ⟨(A + 4) * E, by nlinarith, fun P _ X Y H 𝕋 ν R S D h u ρ η m r ℛ w am small few rays pos lt => ?_⟩
  let Z := D.preimage (Subtype.val : Deg H → _) Subtype.val_injective.injOn
  let T := {b ∈ image₂ (fun c (j : ℕ) => c + j • h) ℛ (range (J + d + 5)) | b - h ∈ (Y.all.rich H).nef}
  let 𝒞 := insert 0 (T ∪ image₂ (· + -·) T Z)
  have z0 {z : Deg H} (i : z ∈ Z) := mem_preimage.1 i
  have ample {b} (i : b ∈ T) : IsAmple (Y.all.rich H) b := by simpa using am.add (mem_filter.1 i).2
  have top {b} (i : b ∈ T) : (B + (J + d + 4)) • h - b ∈ (Y.all.rich H).nef := by
    obtain ⟨c, k, j, l, rfl⟩ := mem_image₂.1 (mem_filter.1 i).1
    convert add_mem (rays c k).2 (nef_sub am.nef (mem_range_succ_iff.1 l)) using 1; module
  have shift {b z} (i : b ∈ T) (k : Dom (Y.all.rich H) h z) : b + z ∈ (Y.all.rich H).nef ∧ DominatedByMultiple X ((B + (J + d + 5)) • h) 1 (b + z) :=
    have : b + z ∈ (Y.all.rich H).nef := by convert add_mem (mem_filter.1 i).2 k.1 using 1; abel
    ⟨this, Dom.of_nef (A := Y.all.rich H) this (by convert add_mem (top i) k.2 using 1; module)⟩
  have all : ∀ b ∈ 𝒞, b ∈ (Y.all.rich H).nef ∧ DominatedByMultiple X ((B + (J + d + 5)) • h) 1 b := (forall_mem_insert ..).2 ⟨⟨zero_mem _, w.origin⟩,
    forall_mem_union.2 ⟨fun b i => add_zero b ▸ shift i (.zero am.nef), forall_mem_image₂.2 fun b i z j => shift i (small.dom (z0 j)).neg⟩⟩
  have zero : 0 ∈ 𝒞 := mem_insert_self ..
  have sub {b} (i : b ∈ T) : b ∈ 𝒞 := mem_insert_of_mem (mem_union_left _ i)
  obtain ⟨_, v, fills⟩ := w.fills
  obtain ⟨g, ⟨F⟩⟩ := exists_maps w.large.1 w.large.2 w.big.pos (by abel) 𝒞.finite_toSet zero (fun c i => Divisors.add_mem (all c i).1 w.big.convex) fills pos w.pos.1
    (((w.shows.rk_one 0).trans_le (w.size (all 0 zero).2)).trans_lt lt)
  have bij {j a} (f : DominatedByMultiple X ((B + (J + d + 5)) • h) j a) (l : j ≤ 3 := by omega) := (w.wide f (by ring_nf; omega)).1
  have cov := F.isCover (w.shows.moved _ _) w.big w.pos.2 w.pos.1 (bij ((w.origin.sub w.step).sub w.step))
    (fun c i => ⟨bij ((all c i).2.add w.origin), bij (((all c i).2.add w.origin).add w.step)⟩) w.large.1 w.large.2 zero
  generalize F.hom = φ at cov
  obtain ⟨M, p, _, kill, near⟩ := w.exists_agrees cov zero (T := T) (D := Z) (n := n * (J + d + 5))
    ⟨by grw [card_filter_le, card_image₂_le, few.1, card_range], (card_le_card_of_injOn _ (fun _ => z0) Subtype.val_injective.injOn).trans (by nlinarith [few.2])⟩
    (fun b i => ⟨sub i, ample i, (all b (sub i)).2, fun z j => mem_insert_of_mem (mem_union_right _ (mem_image₂_of_mem i j))⟩) fun z i => ⟨(small _ (z0 i)).1, w.kill z (z0 i)⟩
  rw [hE] at near
  have η0 := w.pos.1; have le := mul_le_mul_of_nonneg_right big η0.le; have := mul_nonneg d0 η0.le; have := mul_nonneg A0 (show 0 ≤ E * η by linarith)
  obtain ⟨𝔸, e, reg⟩ := w.exists_defect_quotient_le cov am (.of_nef am.nef (by simpa using! nef_sub am.nef (show 1 ≤ B + (J + d + 5) by omega))) (ε := E * η) (by linarith)
  have mem {c j} (i : c ∈ ℛ) (l : j ≤ J + d + 4) (ne : c = 0 → j ≠ 0) : c + j • h ∈ T := mem_filter.2 ⟨mem_image₂_of_mem i (mem_range_succ_iff.2 l), by
    obtain rfl | k := (rays c i).1
    exacts [by simpa using nef_sub am.nef (Nat.pos_of_ne_zero (ne rfl)), by convert add_mem k (nsmul_mem am.nef j) using 1; abel]⟩
  have next {c j} (i : c ∈ ℛ) (l : j ≤ J + d + 3) : c + j • h + h ∈ T := by convert mem i (Nat.succ_le_succ l) nofun using 1; rw [succ_nsmul, add_assoc]
  have on {b} : IsInitialRayRow ℛ h J b → b ∈ T := fun ⟨c, i, j, l, e⟩ => e ▸ next i (by omega)
  refine ⟨M, p, 𝔸, ‹_›, e, fun z i => kill z (mem_preimage.2 i), fun b o => ?_⟩
  have up := (near b (on o)).le; have down := (near b (on o)).ge
  rw [add_zero] at up down
  refine ⟨?_, abs_le.2 (by constructor <;> linarith), fun a x k convex f s m i => ?_⟩
  · obtain ⟨c, i, j, l, rfl⟩ := o
    refine (reg (p := p) fun t k => ?_).trans (by rw [hA]; linarith)
    rw [add_assoc c, ← add_nsmul]
    by_cases ne : c = 0 → j + t ≠ 0
    · have m := mem i (by omega) ne; exact ⟨sub m, (all _ (sub m)).2, (near _ m).onto, near _ (next i (by omega))⟩
    have := near _ (next (j := j + t) i (by omega))
    rw [show c + (j + t) • h = 0 by simp [(Classical.not_imp.1 ne).1, not_not.1 (Classical.not_imp.1 ne).2]] at this ⊢
    exact ⟨zero, (all 0 zero).2, by linarith [cov.onto], this⟩
  have u₁ := cov.unit (r := x) (sub (on k)) (sub (on o)) convex (by rw [add_zero, add_zero]; exact f.moved g) s m i
  have u₂ := w.eqn (all b (sub (on o))).2 (by ring_nf; omega)
  grw [(near a (on k)).onto, (near b (on o)).rank_le, add_zero] at u₁
  rw [isoError_eq] at u₂; rw [miss]; linarith [rank_le_tgt (S.act b (b + u) (Y.all.of u 1))]

end FormsAsCovers.Summit.Far.Tame
