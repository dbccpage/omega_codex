import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.NullSets

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology
variable {d : ℕ} {P : Type} [Meets d P] {Q : (P → ℝ) → Prop} {F G : P → P} {u : P → ℝ} {x x' y y' : Graph.Cycle P} {χ : ℝ}

inductive Pulls (Q : (P → ℝ) → Prop) (F : P → P) : Graph.Cycle P → Graph.Cycle P → Prop
  | one : Pulls Q F 1 1
  | cons {u : P → ℝ} {x y : Graph.Cycle P} : Q u → Pulls Q F x y → Pulls Q F (cl u * x) (cl (u ∘ F) * y)

namespace Pulls

protected theorem mul (a : Pulls Q F x y) (b : Pulls Q F x' y') : Pulls Q F (x * x') (y * y') := by
  induction a with
  | one => simpa
  | cons q _ ih => simpa only [mul_assoc] using ih.cons q

protected theorem pow (q : Q u) : ∀ j : ℕ, Pulls Q F (cl u ^ j) (cl (u ∘ F) ^ j)
  | 0 => by simpa using one
  | j + 1 => by simpa only [pow_succ'] using (Pulls.pow q j).cons q

protected theorem prod {j : ℕ} {u : Fin j → P → ℝ} (q : ∀ i, Q (u i)) : Pulls Q F (∏ i, cl (u i)) (∏ i, cl (u i ∘ F)) := by
  induction j with
  | zero => exact one
  | succ j ih => simpa only [Fin.prod_univ_succ] using (ih fun i => q i.succ).cons (q 0)

theorem exists_prod (a : Pulls Q F x y) : ∃ (j : ℕ) (u : Fin j → P → ℝ), (∀ i, Q (u i)) ∧ ∏ i, cl (u i) = x ∧ ∏ i, cl (u i ∘ F) = y := by
  induction a with
  | one => exact ⟨0, Fin.elim0, by simp⟩
  | @cons v _ _ q _ ih =>
    obtain ⟨j, u, h, rfl, rfl⟩ := ih
    exact ⟨_, Fin.cons v u, Fin.cases q h, Fin.prod_univ_succ _, Fin.prod_univ_succ _⟩

theorem nef (a : Pulls Q F x y) (h : ∀ u, Q u → IsConvex u ∧ IsConvex (u ∘ F)) : Nef x ∧ Nef y := by
  induction a with
  | one => exact ⟨.one, .one⟩
  | cons q _ ih => exact ⟨ih.1.cons (h _ q).1, ih.2.cons (h _ q).2⟩

end Pulls

structure Scales (F : P → P) (χ : ℝ) : Prop where
  pos : 0 < χ
  poly {u : P → ℝ} : Graph.IsPoly u → Graph.IsPoly (u ∘ F)
  convex {u : P → ℝ} : IsConvex u → IsConvex (u ∘ F)
  deg_eq {x y : Graph.Cycle P} : Pulls IsDivisor F x y → deg y = χ * deg x

theorem exists_bound_one (n : Nef x) : ∃ C, ∀ {D : P → ℝ} {a : ℝ}, 0 < a → IsDivisor D → (∀ p, |D p| ≤ a * weak p) → |deg (cl D * x)| ≤ C * a := by
  cases n with
  | one =>
    obtain rfl | ne := eq_or_ne d 0; swap
    · exact ⟨0, fun {D} _ _ _ _ => by simpa using Meets.graded ![D] (by simpa)⟩
    refine (Meets.bound P).imp fun C h D a pos div l => ?_
    have key (s : ℝ) (e : |s| = 1) := h (fun p => s * a⁻¹ * D p) ![] (div.const_mul _) (by simp)
      (fun p => by simpa [e, abs_of_pos pos, inv_mul_le_iff₀ pos] using l p) (by simp)
    rw [← inv_mul_le_iff₀' pos, ← abs_of_pos (inv_pos.2 pos), ← abs_mul, abs_le']
    simp only [cl_mul] at key
    exact ⟨by simpa using key 1, by simpa using key (-1)⟩
  | cons c n =>
    obtain ⟨⟨C, -, b⟩, M, z, l⟩ := And.intro (exists_bound_two n) c.isDivisor.le_weak
    exact ⟨_, fun p a k => b p z a c k l⟩

theorem scales_of_poly (pos : 0 < χ) (poly : ∀ {u : P → ℝ}, Graph.IsPoly u → Graph.IsPoly (u ∘ F))
    (convex : ∀ {u : P → ℝ}, IsConvex u → IsConvex (u ∘ F)) {C} (le : ∀ p, weak (F p) ≤ C * weak p)
    (h : ∀ {x y}, Pulls Graph.IsPoly F x y → deg y = χ * deg x) : Scales F χ := by
  have pC : 0 < C := (Divisors.nonempty P).elim fun p => pos_of_mul_pos_left ((weak_pos _).trans_le (le p)) (weak_pos p).le
  have key {x y} (a : Pulls IsConvex F x y) : ∀ {x' y'}, Pulls Graph.IsPoly F x' y' → deg (y * y') = χ * deg (x * x') := by
    induction a with
    | one => simpa using @h
    | @cons H x y c a ih =>
      intro x' y' b
      obtain ⟨⟨n₁, n₂⟩, n₃, n₄⟩ := And.intro (a.nef fun _ c => ⟨c, convex c⟩) (b.nef fun _ c => ⟨c.convex, convex c.convex⟩)
      obtain ⟨⟨A, l⟩, B, l'⟩ := And.intro (exists_bound_one (n₁.mul n₃)) (exists_bound_one (n₂.mul n₄))
      refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_zero_of_small (C := B * C + χ * A) fun ε pε _ => ?_))
      obtain ⟨K, k, near⟩ := Meets.dense c ε pε
      replace l := abs_le.1 (l (D := H - K) pε (c.isDivisor.sub k.convex.isDivisor) near)
      replace l' := abs_le.1 <| l' (D := H ∘ F - K ∘ F) (mul_pos pε pC) ((convex c).isDivisor.sub (convex k.convex).isDivisor) fun p =>
        (near (F p)).trans (by grw [le, mul_assoc])
      have e := ih (b.cons k)
      rw [mul_left_comm y, mul_left_comm x] at e
      simp only [map_sub, sub_mul, e] at l l'
      rw [mul_assoc, mul_assoc, abs_le]
      constructor <;> nlinarith
  have all {x y} (a : Pulls IsDivisor F x y) : ∀ {x' y'}, Pulls IsConvex F x' y' → deg (y * y') = χ * deg (x * x') := by
    induction a with
    | one => exact fun b => by simpa using key b .one
    | @cons u x y c a ih =>
      intro x' y' b
      obtain ⟨H, c⟩ := c
      have e := ih (b.cons (u := H + u) c.convex_add)
      simp only [Pi.add_comp, map_add, add_mul, mul_add, ih (b.cons c.convex), add_right_inj] at e
      rwa [mul_left_comm y, mul_left_comm x, ← mul_assoc, ← mul_assoc] at e
  exact ⟨pos, poly, convex, fun a => by simpa using all a .one⟩

namespace Scales
variable (s : Scales F χ)
include s

theorem dominates {H} (h : Dominates H u) : Dominates (H ∘ F) (u ∘ F) := ⟨s.convex h.1, s.convex h.2⟩

theorem divisor : IsDivisor u → IsDivisor (u ∘ F) | ⟨_, h⟩ => ⟨_, s.dominates h⟩

theorem exists_pulls (n : Nef x) : ∃ y, Nef y ∧ Pulls IsDivisor F x y := by
  induction n with
  | one => exact ⟨_, .one, .one⟩
  | cons c _ ih => obtain ⟨_, n, a⟩ := ih; exact ⟨_, n.cons (s.convex c), a.cons c.isDivisor⟩

theorem tendsto {χ'} (t : Scales G χ') (inv : G ∘ F = id) : Tendsto F (almost P) (almost P) := by
  intro S m H q
  obtain ⟨D, div, pos, mono, le, top⟩ := m _ fun i => t.poly (q i)
  have p := inv_pos.2 s.pos
  refine ⟨fun k => χ⁻¹ • D k ∘ F, fun k => (s.divisor (div k)).const_mul _, fun k _ => mul_nonneg p.le (pos k _),
    fun _ _ l _ => mul_le_mul_of_nonneg_left (mono l _) p.le, fun k => ?_, fun _ m => (top _ m).const_mul_atTop p⟩
  have e := s.deg_eq ((Pulls.prod fun i => (t.poly (q i)).convex.isDivisor).cons (div k))
  simp only [Function.comp_assoc, inv, Function.comp_id] at e
  simpa [e, s.pos.ne'] using le k

end Scales
end FormsAsCovers.Infinity.Phase
