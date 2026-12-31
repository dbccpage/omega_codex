import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.DeformedHeart
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Subobjects.InfiniteSumsIntersections

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Class
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing Real Robustness.Ranks Filter Topology
open Hall.Angles (Piece)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {s : Class D} {t : D → ℝ} {C X Y Z : D}

abbrev Quot.piece (Q : s.Quot Y) : Piece s.σ (-(7 / 4)) (1 / 5) Y := ⟨Q.tri, Q.sub.1.2, Q.has.1.1⟩

theorem Quot.has_cone {Q S : s.Quot Y} {u} {c : S.N ⟶ C} (e : u ≫ S.i = Q.i) (k : IsTri u c) : s.Has C :=
  let ⟨_, _, o, _⟩ := k.exists_octahedron S.tri (e ▸ Q.tri)
  (S.sub.gap k.isExt Q.sub.unit Q.sub.1.2 (o.isExt.above₁ Q.has.1.1 S.has.1.1)).2

theorem Quot.cancel (Q : s.Quot Y) (low : s.σ.below (1 / 5) X) {a b : X ⟶ Q.N} (e : a ≫ Q.i = b ≫ Q.i) : a = b :=
  have := pi_gt_three
  Q.tri.cancel_left (low.perp (Q.has.1.1.shift (-1) (θ := 1))) e

namespace IsTest
variable (h : s.IsTest t)
include h

theorem ν_le_of_low (k : IsExt X C Z) (c : s.Has C) (z : s.σ.below (-(7 / 4)) Z) : s.ν t C ≤ 8000 * s.σ.mass X := by
  grw [h.ν_le_hi c, hi_ext s.σ k (-(7 / 4)) (-(17 / 10)), s.σ.mass_hi_eq_zero.2 z, s.σ.mass_hi_le]; linarith

theorem exists_sup (y : s.Has Y) (Q : ℕ → s.Quot Y) (up : ∀ n, (Q n).i ≫ (Q (n + 1)).q = 0) :
    ∃ S : s.Quot Y, (Q 0).i ≫ S.q = 0 ∧ ∀ ε > 0, ∀ᶠ n in atTop, s.ν t (Q n).M ≤ s.ν t S.M + ε := by
  have := pi_gt_three
  obtain ⟨ρ, _, a, bd, key⟩ := Piece.exists_gauge s.σ Y (b := -(7 / 4)) (t := 1 / 5) (by norm_num) (by linarith)
  choose u e using fun k => (Q (k + 1)).tri.lift _ (up k)
  replace key n := key (Q n).piece (Q (n + 1)).piece _ (e n)
  obtain ⟨L, i, -, near, d⟩ := s.complete.colimit _ u (Piece.bounded (Q · |>.piece))
    (Straightening.summable_steps (r := fun n => ρ (Q n).piece) (fun n => (key n).1) fun n => (bd _).2) fun n => (key n).2
  obtain ⟨f, d⟩ := d Y (fun n => (Q n).i) e
  obtain ⟨S, p, _, _, fac, k, low, -⟩ := exists_image f (s.closed fun ε p => let ⟨n, _, _, k, l⟩ := (near ε p).exists; ⟨_, _, (Q n).sub.unit, .inl k.isExt, l⟩)
    (s.σ.below_of_approx fun ε p => let ⟨n, k⟩ := (near ε p).exists; ⟨_, (Q n).sub.1.2.mono, .inl ⟨_, k⟩⟩) y
  refine ⟨S, by simp [← d, ← fac, S.tri.zero], fun ε _ => (near (ε / 8000) (by positivity)).mono fun n ⟨_, _, a, l⟩ => ?_⟩
  obtain ⟨_, _, b⟩ := IsTri.cone (i n ≫ p)
  obtain ⟨_, _, o, -⟩ := a.exists_octahedron k b
  have c := Quot.has_cone (Q := Q n) (by rw [Category.assoc, fac, d]) b
  linarith [h.ν_le_of_low o.isExt c low, h.ν_add b.isExt (Q n).sub.2 S.sub.2 c.2, h.ν_quot y S, h.ν_quot y (Q n)]

theorem exists_inf (y : s.Has Y) (Q : ℕ → s.Quot Y) (down : ∀ n, (Q (n + 1)).i ≫ (Q n).q = 0) : ∃ S : s.Quot Y,
    (∀ {N} (k : N ⟶ Y), s.σ.below (1 / 5) N → (k ≫ S.q = 0 ↔ ∀ n, k ≫ (Q n).q = 0)) ∧ ∀ x, (∀ n, x ≤ s.ν t (Q n).M) → x ≤ s.ν t S.M := by
  have := pi_gt_three
  obtain ⟨ρ, a, _, bd, key⟩ := Piece.exists_gauge s.σ Y (b := -(7 / 4)) (t := 1 / 5) (by norm_num) (by linarith)
  choose u e using fun k => (Q k).tri.lift _ (down k)
  replace key n := key (Q (n + 1)).piece (Q n).piece _ (e n)
  have m := Straightening.summable_steps (r := fun n => -ρ (Q n).piece) (c := -a) (fun n => neg_le_neg (key n).1) fun n => neg_le_neg (bd _).1
  obtain ⟨L, i, comm, near, lift⟩ := s.complete.limit _ u (Piece.bounded (Q · |>.piece)) m fun n => (key n).2.mono (by linarith)
  obtain ⟨f, d⟩ : ∃ f, ∀ n, i n ≫ (Q n).i = f := ⟨_, fun n => n.rec rfl fun n k => by rw [← e, reassoc_of% comm, k]⟩
  obtain ⟨S, p, W, _, fac, k, low, least⟩ := exists_image f (s.closed fun ε p => let ⟨n, _, _, k, l⟩ := (near ε p).exists; ⟨_, _, (Q n).sub.unit, .inr k.isExt, l⟩)
    (s.σ.below_of_approx fun ε p => let ⟨n, k⟩ := (near ε p).exists; ⟨_, (Q n).sub.1.2.mono, .inr ⟨_, k⟩⟩) y
  replace least n := least (Q n).q (Q n).has.1.1 (by simp [← d n, (Q n).tri.zero])
  refine ⟨S, fun g b => ⟨fun z n => S.trans z (least n), fun z => ?_⟩, fun x le => le_of_forall_pos_le_add fun ε _ => ?_⟩
  · choose v hv using fun n => (Q n).tri.lift g (z n)
    obtain ⟨w, hw⟩ := lift _ v fun n => (Q n).cancel b (by rw [Category.assoc, e, hv, hv])
    rw [← hv 0, ← hw, Category.assoc w, d]; simp [← fac, S.tri.zero]
  obtain ⟨n, _, _, a, l⟩ := (near (ε / 2) (by positivity)).exists
  obtain ⟨v, hv⟩ := (Q n).tri.lift _ (least n)
  obtain ⟨_, _, b⟩ := IsTri.cone v
  rw [(Q n).cancel (a := i n) (b := p ≫ v) (s.σ.below_of_approx fun ε p => let ⟨n, k⟩ := (near ε p).exists; ⟨_, (Q n).sub.1.2.mono, .inr ⟨_, k⟩⟩)
    (by rw [d, Category.assoc, hv, fac])] at a
  obtain ⟨_, _, o, -⟩ := k.exists_octahedron b a
  have c := Quot.has_cone hv b
  linarith [s.σ.mass_cuts ⟨o.isExt, low, c.1.1⟩, neg_le_of_abs_le (h.abs_ν_le c.2), h.ν_add b.isExt S.sub.2 (Q n).sub.2 c.2, h.ν_quot y S, h.ν_quot y (Q n), le n,
    s.σ.mass_nonneg W]

variable {f : X ⟶ Y} (x : s.Has X) (y : s.Has Y)
include x y

theorem exists_meet (g : Y ⟶ Y) {Q S : s.Quot Y} (a : f ≫ Q.q = 0) (b : f ≫ S.q = 0) :
    ∃ J : s.Quot Y, (∀ {N} (k : N ⟶ Y), s.σ.below (1 / 5) N → (k ≫ J.q = 0 ↔ k ≫ Q.q = 0 ∧ k ≫ g ≫ S.q = 0)) ∧
      s.ν t Q.M + s.ν t S.M ≤ s.ν t J.M + s.corank t f := by
  obtain ⟨J, M, le, j, m⟩ := h.exists_pair y y g Q S
  exact ⟨J, j, by grw [le, h.le_corank M (S.trans b ((m _ M.has.1.1).1 M.tri.zero).1)]⟩

theorem exists_all (Q : ℕ → s.Quot Y) (z : ∀ n, f ≫ (Q n).q = 0) {ε : ℝ} (pos : 0 ≤ ε) (good : ∀ n, s.corank t f - ε * 2⁻¹ ^ n ≤ s.ν t (Q n).M) :
    ∃ S : s.Quot Y, (∀ {N} (k : N ⟶ Y), s.σ.below (1 / 5) N → (k ≫ S.q = 0 ↔ ∀ n, k ≫ (Q n).q = 0)) ∧ s.corank t f - 2 * ε ≤ s.ν t S.M := by
  choose! next iff le using fun n (J : s.Quot Y) a => h.exists_meet x y (𝟙 _) (Q := J) a (z (n + 1))
  simp only [Category.id_comp] at iff
  let J (n : ℕ) : s.Quot Y := n.rec (Q 0) next
  have key n : (∀ {N} (k : N ⟶ Y), s.σ.below (1 / 5) N → (∀ n, k ≫ (Q n).q = 0) → k ≫ (J n).q = 0) ∧ s.corank t f - 2 * ε + ε * 2⁻¹ ^ n ≤ s.ν t (J n).M := by
    induction n with
    | zero => exact ⟨fun _ _ z => z 0, (good 0).trans' (by linarith)⟩
    | succ n ih =>
      have a := ih.1 f x.1.2 z
      exact ⟨fun k b z => (iff n _ a k b).2 ⟨ih.1 k b z, z _⟩, by have := good (n + 1); rw [pow_succ] at *; change _ ≤ s.ν t (next n (J n)).M; linarith [le n _ a, ih.2]⟩
  replace iff n {N} (k : N ⟶ Y) b := (iff n _ ((key n).1 f x.1.2 z) k b).1
  obtain ⟨S, e, l⟩ := h.exists_inf y J fun n => (iff n _ (J (n + 1)).sub.1.2 (J (n + 1)).tri.zero).1
  exact ⟨S, fun k b => (e k b).trans ⟨fun z n => n.casesOn (z 0) fun n => (iff n k b (z (n + 1))).2, fun z n => (key n).1 k b z⟩,
    l _ fun n => (key n).2.trans' (le_add_of_nonneg_right (by positivity))⟩

variable (f) in
theorem exists_best : ∃ Q : s.Quot Y, f ≫ Q.q = 0 ∧ s.corank t f ≤ s.ν t Q.M ∧ ∀ g : Y ⟶ Y, f ≫ g ≫ Q.q = 0 → Q.i ≫ g ≫ Q.q = 0 := by
  let O := {Q : s.Quot Y | f ≫ Q.q = 0 ∧ s.corank t f ≤ s.ν t Q.M}
  have ne : O.Nonempty := by
    have near (n : ℕ) : ∃ Q : s.Quot Y, f ≫ Q.q = 0 ∧ s.corank t f - 2⁻¹ ^ n < s.ν t Q.M := by
      by_contra! l; exact (corank_le y l).not_gt (sub_lt_self _ (by positivity))
    choose Q z good using near
    choose J iff le using fun n => h.exists_all x y (Q <| n + ·) (fun _ => z _) (ε := 2⁻¹ ^ n) (by positivity) fun k => pow_add (2⁻¹ : ℝ) .. ▸ (good _).le
    obtain ⟨S, a, b⟩ := h.exists_sup y J fun n => (iff _ _ (J n).sub.1.2).2 fun k => by
      rw [Nat.add_assoc]; exact (iff n _ (J n).sub.1.2).1 (J n).tri.zero _
    refine ⟨S, (J 0).trans ((iff 0 f x.1.2).2 fun _ => z _) a, le_of_forall_pos_le_add fun ε p => le_of_tendsto ?_ ((b ε p).mono fun n => (le n).trans)⟩
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul 2).const_sub (s.corank t f)
  have pos {C} (c : s.Has C) := mass_le_proj (θ := -1) c.1.mono
  have bdd : BddBelow ((s.σ.proj (-1) ·.N) '' O) := ⟨0, Set.forall_mem_image.2 fun Q _ => by linarith [pos Q.sub, s.σ.mass_nonneg Q.N]⟩
  obtain ⟨_, -, lim, m⟩ := exists_seq_tendsto_sInf (ne.image _) bdd
  choose Q m e using m
  obtain ⟨S, iff, le⟩ := h.exists_all x y Q (m · |>.1) le_rfl (by simpa using (m · |>.2))
  have z := (iff f x.1.2).2 (m · |>.1)
  refine ⟨S, z, by linarith, fun g o => ?_⟩
  obtain ⟨J, j, l⟩ := h.exists_meet x y g z z
  have sub := (j _ J.sub.1.2).1 J.tri.zero
  obtain ⟨u, hu⟩ := S.tri.lift _ sub.1
  obtain ⟨C, _, k⟩ := IsTri.cone u
  have least : s.σ.proj (-1) S.N ≤ s.σ.proj (-1) J.N := (ge_of_tendsto' lim fun n => by
    obtain ⟨u, hu⟩ := (Q n).tri.lift _ ((iff _ S.sub.1.2).1 S.tri.zero n)
    obtain ⟨C, _, k⟩ := IsTri.cone u
    linarith [e n, s.σ.proj_additive (-1) k.isExt, pos (Quot.has_cone hu k), s.σ.mass_nonneg C]).trans
      (csInf_le bdd ⟨J, ⟨(j f x.1.2).2 ⟨z, o⟩, by linarith⟩, rfl⟩)
  have := k.isIso_left.2 (s.σ.mass_eq_zero.1 (by linarith [s.σ.proj_additive (-1) k.isExt, pos (Quot.has_cone hu k), s.σ.mass_nonneg C]))
  exact zero_of_epi_comp u (by rw [reassoc_of% hu, sub.2])

end IsTest
end FormsAsCovers.Summit.Far.Lift.Class
