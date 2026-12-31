import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.NonabelianProPQuotient

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open Polynomial
variable {k : Type} [Field k] [CharZero k] {S : Finset k}
def bG (S : Finset k) : Prop := ∃ f : ℚ[X], f.natDegree ≠ 0 ∧ ∀ z : k, z ∈ S ∨ aeval z f.derivative = 0 → aeval z (f * (f - 1)) = 0
theorem belyi_of_comp_polynomial {T : Finset k} (h : ℚ[X]) (d : h.natDegree ≠ 0) (e : ∀ z : k, z ∈ S ∨ aeval z h.derivative = 0 → aeval z h ∈ T) : bG T → bG S := fun ⟨f, a, b⟩ =>
  ⟨f.comp h, by rw [natDegree_comp]; exact mul_ne_zero a d, fun z o => by
    rw [derivative_comp, map_mul, mul_eq_zero, ← or_assoc, aeval_comp] at o
    simpa [aeval_comp] using b _ (o.imp_left (e z))⟩
open Classical in
theorem belyi_image_rat (T : Finset ℚ) : bG (T.image (algebraMap ℚ k)) := by
  induction n : T.card using Nat.strong_induction_on generalizing T with | _ n i
  subst n
  by_cases t : ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a < c ∧ c < b
  · obtain ⟨a, u, b, v, c, w, l, r⟩ := t
    obtain ⟨m, n, e⟩ : ∃ m n : ℕ, (m + 1) * (c - b) + (n + 1) * (c - a) = 0 := by
      have q := div_pos (sub_pos.2 l) (sub_pos.2 r)
      obtain ⟨⟨m, x⟩, n, y⟩ := And.intro (Int.eq_succ_of_zero_lt (Rat.num_pos.2 q)) (Nat.exists_eq_add_one_of_ne_zero ((c - a) / (b - c)).den_nz)
      have := ((c - a) / (b - c)).mul_den_eq_num
      rw [x, y, div_mul_eq_mul_div, div_eq_iff (sub_pos.2 r).ne'] at this
      exact ⟨m, n, by push_cast at this; linarith⟩
    refine belyi_of_comp_polynomial ((X - C a) ^ (m + 1) * (X - C b) ^ (n + 1)) (by rw [((monic_X_sub_C a).pow _).natDegree_mul ((monic_X_sub_C b).pow _)]; simp) (fun z o => ?_) (i _ (Finset.card_image_le.lt_of_ne fun o =>
      (l.trans r).ne (Finset.card_image_iff.1 o u v (by simp))) (T.image (aeval · ((X - C a) ^ (m + 1) * (X - C b) ^ (n + 1)))) rfl)
    obtain ⟨y, q, rfl⟩ : ∃ y ∈ T, algebraMap ℚ k y = z := o.elim Finset.mem_image.1 fun o => by
      have : (z - a) ^ m * (z - b) ^ n * ((m + 1 + n + 1 : ℕ) * (z - c)) = 0 := by
        have := congrArg (algebraMap ℚ k) e
        simp [derivative_pow] at o this ⊢
        simpa using show (z - a) ^ m * (z - b) ^ n * ((m + 1 + n + 1) * (z - c)) = 0 by linear_combination o - (z - a) ^ m * (z - b) ^ n * this
      simp only [mul_eq_zero, pow_eq_zero_iff', sub_eq_zero, Nat.cast_eq_zero] at this
      obtain (e | e) | e | e := this
      exacts [⟨a, u, e.1.symm⟩, ⟨b, v, e.1.symm⟩, by omega, ⟨c, w, e.symm⟩]
    rw [aeval_algebraMap_apply]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ q)
  obtain ⟨a, b, n, e⟩ : ∃ a b, b - a ≠ 0 ∧ ∀ c ∈ T, c = a ∨ c = b := T.eq_empty_or_nonempty.elim (fun e => ⟨0, 1, by simp [e]⟩) fun o => by
    have : ∀ c ∈ T, c = T.min' o ∨ c = T.max' o := fun c m => by_contra fun n => t ⟨_, T.min'_mem o, _, T.max'_mem o, c, m, (T.min'_le c m).lt_of_ne' (n <| .inl ·), (T.le_max' c m).lt_of_ne (n <| .inr ·)⟩
    exact (eq_or_ne (T.max' o) (T.min' o)).elim (fun e => ⟨T.min' o, T.min' o + 1, by simp, fun c m => .inl (by simpa [e] using this c m)⟩) fun e => ⟨_, _, sub_ne_zero.2 e, this⟩
  refine ⟨C (b - a)⁻¹ * (X - C a), by rw [natDegree_C_mul (inv_ne_zero n)]; simp, fun z o => ?_⟩
  obtain ⟨c, m, rfl⟩ := Finset.mem_image.1 (o.resolve_right (by simpa [sub_eq_zero] using n))
  rw [aeval_algebraMap_apply]
  obtain rfl | rfl := e c m <;> simp [n]
theorem belyi_of_rat_or_root (m : ℚ[X]) (m0 : m ≠ 0) (h : ∀ z ∈ S, z ∈ Set.range (algebraMap ℚ k) ∨ aeval z m = 0) : bG S := by
  classical
  induction n : m.natDegree using Nat.strong_induction_on generalizing m S with | _ n i
  subst n
  by_cases d : m.natDegree = 0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 d
    obtain ⟨T, -, rfl⟩ := Finset.subset_set_image_iff.1 (show (S : Set k) ⊆ algebraMap ℚ k '' .univ from fun z u => by simpa using (h z u).resolve_right (by simpa using m0))
    convert belyi_image_rat (k := k) T
  have e : m.derivative ≠ 0 := mt natDegree_eq_zero_of_derivative_eq_zero d
  have := (AdjoinRoot.powerBasis e).finite
  refine belyi_of_comp_polynomial (T := (S ∪ (m.derivative.aroots k).toFinset).image (aeval · m)) m d (fun z o => Finset.mem_image_of_mem _ (by simpa [e] using o)) (i _ ((minpoly.natDegree_le (AdjoinRoot.mk m.derivative m)).trans_lt
    ((AdjoinRoot.powerBasis e).finrank.trans_lt (natDegree_derivative_lt d))) _ (minpoly.ne_zero_of_finite ℚ _) (Finset.forall_mem_image.2 fun z o => ?_) rfl)
  obtain o | o := Finset.mem_union.1 o
  · exact .inl ((h z o).elim (fun ⟨c, e⟩ => ⟨_, e ▸ (aeval_algebraMap_apply k c m).symm⟩) fun e => ⟨0, by simp [e]⟩)
  refine .inr (.trans (aeval_comp ..).symm (aeval_eq_zero_of_dvd_aeval_eq_zero (AdjoinRoot.mk_eq_zero.1 ?_) (mem_aroots.1 (Multiset.mem_toFinset.1 o)).2))
  rw [← AdjoinRoot.aeval_eq, aeval_comp, AdjoinRoot.aeval_eq, minpoly.aeval]
theorem belyi_of_isAlgebraic (h : ∀ z ∈ S, IsAlgebraic ℚ z) : bG S := belyi_of_rat_or_root (∏ z ∈ S, minpoly ℚ z) (Finset.prod_ne_zero_iff.2 fun z m => minpoly.ne_zero (h z m).isIntegral) fun z m =>
  .inr (by rw [map_prod]; exact Finset.prod_eq_zero m (minpoly.aeval ..))
end ProPGrothendieck.ProSigmaFreeGroups
