import Gln.GaussianModel.AllRanks.Limit.TameClasses

namespace Grand.Label
open Limit
variable {n : ℕ} {P 𝕜 : Type} [Classes n P] [RCLike 𝕜] {ι A : Type*} {R : ι → ℝ}

theorem mul_prod_congr {M : Type*} [CommMonoid M] {c : M} {s : Finset A} {x y : A → M} (h : ∀ a ∈ s, c * x a = c * y a) :
    c * ∏ a ∈ s, x a = c * ∏ a ∈ s, y a := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons, ← mul_assoc, h a (by simp), mul_right_comm, ih fun b hb => h b (by simp [hb]), mul_right_comm, mul_assoc]

theorem mul_pow_congr {M : Type*} [CommMonoid M] {c x y : M} (h : c * x = c * y) (k : ℕ) : c * x ^ k = c * y ^ k := by
  simpa using mul_prod_congr (s := Finset.range k) fun _ _ => h

def LivesOn (c : Class P) (Z : Set P) : Prop := ∀ l : List (P → ℝ), (∀ p ∈ Z, ∃ u ∈ l, u p = 0) → c * (l.map cls).prod = 0

namespace LivesOn
variable {c c' : Class P} {Z Z' : Set P} {u v : P → 𝕜}

protected theorem univ (c : Class P) : LivesOn c .univ := fun l h => by
  rw [← Fin.prod_univ_fun_getElem, prod_cls_eq_zero fun p => ?_, mul_zero]
  exact List.exists_mem_iff_get.1 (h p trivial)

theorem mono (h : LivesOn c Z) (s : Z ⊆ Z') : LivesOn c Z' := fun l e => h l fun p hp => e p (s hp)

protected theorem add (h : LivesOn c Z) (h' : LivesOn c' Z) : LivesOn (c + c') Z := fun l e => by rw [add_mul, h l e, h' l e, add_zero]

theorem mul_left (h : LivesOn c Z) (x : Class P) : LivesOn (x * c) Z := fun l e => by rw [mul_assoc, h l e, mul_zero]

theorem mul_right (h : LivesOn c Z) (x : Class P) : LivesOn (c * x) Z := mul_comm x c ▸ h.mul_left x

protected theorem smul (h : LivesOn c Z) (a : ℂ) : LivesOn (a • c) Z := Algebra.smul_def a c ▸ h.mul_left _

theorem mul_cls (h : LivesOn c Z) (u : P → 𝕜) : LivesOn (c * cls u) {p ∈ Z | u p ≠ 0} := by
  have key (v : P → ℝ) (z : ∀ p, u p = 0 → v p = 0) : LivesOn (c * cls v) {p ∈ Z | u p ≠ 0} := fun l e =>
    (mul_assoc ..).trans <| h (v :: l) fun p hp => (List.exists_mem_cons_iff _ _ _).2 ((em (u p = 0)).imp (z p) fun a => e p ⟨hp, a⟩)
  by_cases t : Tame u
  · rw [t.cls_parts, mul_add, mul_smul_comm]
    exact (key _ (by simp +contextual)).add ((key _ (by simp +contextual)).smul _)
  · simp [cls_of_not_tame t, LivesOn]

theorem mul_eq_zero (h : LivesOn c Z) (e : ∀ p ∈ Z, u p = 0) : c * cls u = 0 := by
  simpa using h.mul_cls u [] fun p hp => (hp.2 (e p hp.1)).elim

protected theorem congr (h : LivesOn c Z) (hu : Tame u) (hv : Tame v) (e : ∀ p ∈ Z, u p = v p) : c * cls u = c * cls v := by
  rw [← sub_eq_zero, ← mul_sub, ← cls_sub hu hv]
  exact h.mul_eq_zero fun p hp => sub_eq_zero.2 (e p hp)

theorem prod_eq_zero [Fintype A] {u : A → P → ℝ} (h : LivesOn c Z) (e : ∀ p ∈ Z, ∃ a, u a p = 0) : c * ∏ a, cls (u a) = 0 := by
  simpa using h (Finset.univ.toList.map u) (by simpa using e)

variable {c : ι → Class P} {Z : ι → Set P}

theorem negligible_prod [Fintype A] {u : A → ι → P → ℝ} {S : A → ι → Set P} (h : ∀ i, LivesOn (c i) (Z i)) (hc : Bounded R c)
    (t : ∀ a, BoundedTame R (u a)) (small : ∀ a, NegligibleOn R (S a) (u a)) (cover : ∀ i, ∀ p ∈ Z i, ∃ a, p ∈ S a i) :
    Negligible R fun i => c i * ∏ a, cls (u a i) := by
  choose ε hε pos le using fun a => (small a).exists_pos
  let v (a i p) := u a i p - clip (ε a i * majorant p) (u a i p)
  have tv (a) : BoundedTame R (v a) := (t a).sub ((tame_majorant.bounded.mul (hε a).bounded).clip (t a))
  have near (a) : Negligible R fun i => cls (u a i) - cls (v a i) := (t a).negligible_cls_sub (tv a)
    ⟨ε a, hε a, fun i p => by simpa [v] using abs_clip_le (mul_pos (pos a i) (majorant_pos p)).le⟩
  have all (s : Finset A) : Negligible R fun i => ∏ a ∈ s, cls (u a i) - ∏ a ∈ s, cls (v a i) := by
    induction s using Finset.cons_induction with
    | empty => simpa using Negligible.zero
    | cons a s _ ih =>
      refine (((t a).cls.mul_negligible ih).add ((near a).mul_bounded (.prod (s := s) fun b _ => (tv b).cls))).congr fun i => ?_
      simp only [Finset.prod_cons]; ring
  refine (hc.mul_negligible (all .univ)).congr fun i => ?_
  rw [mul_sub, (h i).prod_eq_zero (u := (v · i)) fun p hp => (cover i p hp).imp fun a m => sub_eq_zero.2 (clamp_eq_self_of_abs_le (le a i p m)).symm, sub_zero]

theorem negligible {u : ι → P → ℝ} (h : ∀ i, LivesOn (c i) (Z i)) (hc : Bounded R c) (t : BoundedTame R u) (small : NegligibleOn R Z u) :
    Negligible R fun i => c i * cls (u i) := by
  simpa using negligible_prod (A := Unit) h hc (fun _ => t) (fun _ => small) fun _ _ hp => ⟨(), hp⟩

end LivesOn

theorem livesOn_cls (u : P → 𝕜) : LivesOn (cls u) {p | u p ≠ 0} := by simpa using (LivesOn.univ 1).mul_cls u

theorem eq_zero_of_negligible {E : Type*} [NormedAddCommGroup E] {x : E} (h : Negligible Nat.cast fun _ : ℕ => x) : x = 0 := by
  obtain ⟨M, h⟩ := h 1
  by_contra z
  obtain ⟨j, hj⟩ := exists_lt_nsmul (norm_pos_iff.2 z) M
  exact hj.not_ge (le_trans (by rw [nsmul_eq_mul, pow_one]; gcongr; exact le_big _) (h j))

end Grand.Label
