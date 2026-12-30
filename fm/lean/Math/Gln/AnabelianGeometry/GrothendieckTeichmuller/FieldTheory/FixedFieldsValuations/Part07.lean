import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private theorem crit_comp {f g : ℚ[X]} {Z W V : Set Qb} (hf : Crit f Z W) (hg : Crit g W V) :
    Crit (g.comp f) Z V := by
  refine ⟨by rw [natDegree_comp]; exact Nat.mul_pos hg.1 hf.1, fun z hz => ?_⟩
  rw [aeval_comp]
  rw [derivative_comp, map_mul, mul_eq_zero, aeval_comp] at hz
  rcases hz with hz | hz | hz
  · exact hg.2 _ (Or.inl (hf.2 _ (Or.inl hz)))
  · exact hg.2 _ (Or.inl (hf.2 _ (Or.inr hz)))
  · exact hg.2 _ (Or.inr hz)

private theorem exists_nat_succ_combination_eq_zero_of_lt_of_lt {a c b : ℚ} (h1 : a < c) (h2 : c < b) :
    ∃ m n : ℕ, ((m : ℚ) + 1) * (c - b) + ((n : ℚ) + 1) * (c - a) = 0 := by
  have hq : 0 < (b - c) / (c - a) := div_pos (by linarith) (by linarith)
  have h3 : c - a ≠ 0 := by linarith
  have h4 : (b - c) / (c - a) * (c - a) = b - c := div_mul_cancel₀ _ h3
  generalize (b - c) / (c - a) = q at hq h4
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero q.den_nz
  have hn : 0 < q.num := Rat.num_pos.2 hq
  obtain ⟨n, hn'⟩ : ∃ n : ℕ, q.num = (n : ℤ) + 1 := ⟨(q.num - 1).toNat, by omega⟩
  have h5 := Rat.mul_den_eq_num q
  rw [hm, hn'] at h5
  push_cast at h5
  exact ⟨m, n, by linear_combination ((m : ℚ) + 1) * h4 - (c - a) * h5⟩

private theorem exists_poly_identifying_critical_points {a c b : ℚ} (h1 : a < c) (h2 : c < b) :
    ∃ f : ℚ[X], 0 < f.natDegree ∧ f.eval a = f.eval b ∧ ∀ z : Qb, aeval z (derivative f) = 0 →
      z = algebraMap ℚ Qb a ∨ z = algebraMap ℚ Qb c ∨ z = algebraMap ℚ Qb b := by
  obtain ⟨m, n, h⟩ := exists_nat_succ_combination_eq_zero_of_lt_of_lt h1 h2
  refine ⟨(X - C a) ^ (m + 1) * (X - C b) ^ (n + 1), ?_, by simp, fun z hz => ?_⟩
  · rw [((monic_X_sub_C a).pow _).natDegree_mul ((monic_X_sub_C b).pow _)]
    simp
  · have h' := congrArg (algebraMap ℚ Qb) h
    simp only [derivative_mul, derivative_X_sub_C_pow, map_add, map_mul, map_sub, map_pow, map_natCast,
      map_one, map_zero, aeval_X, aeval_C, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hz h'
    generalize algebraMap ℚ Qb a = A at *
    generalize algebraMap ℚ Qb b = B at *
    generalize algebraMap ℚ Qb c = D at *
    have h6 : (z - A) ^ m * (z - B) ^ n * (((m + n + 2 : ℕ) : Qb) * (z - D)) = 0 := by
      push_cast
      linear_combination hz - (z - A) ^ m * (z - B) ^ n * h'
    have h7 : ((m + n + 2 : ℕ) : Qb) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rcases mul_eq_zero.1 h6 with h8 | h8
    · rcases mul_eq_zero.1 h8 with h9 | h9
      · exact Or.inl (sub_eq_zero.1 (eq_zero_of_pow_eq_zero h9))
      · exact Or.inr (Or.inr (sub_eq_zero.1 (eq_zero_of_pow_eq_zero h9)))
    · exact Or.inr (Or.inl (sub_eq_zero.1 ((mul_eq_zero.1 h8).resolve_left h7)))

private theorem exists_belyi_poly_of_two_points {a b : ℚ} (hab : a ≠ b) (S : Finset ℚ) (hS : ∀ x ∈ S, x = a ∨ x = b) :
    ∃ h, Crit h (algebraMap ℚ Qb '' S) {0, 1} := by
  have h0 : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  refine ⟨C (b - a)⁻¹ * (X - C a), ?_, fun z hz => ?_⟩
  · rw [natDegree_C_mul (inv_ne_zero h0), natDegree_X_sub_C]; exact one_pos
  · rcases hz with ⟨x, hx, rfl⟩ | hz
    · rw [aeval_algebraMap_apply, coe_aeval_eq_eval, eval_mul, eval_sub, eval_C, eval_C, eval_X]
      rcases hS x hx with rfl | rfl
      · left; rw [sub_self, mul_zero, map_zero]
      · right; rw [inv_mul_cancel₀ h0, map_one]; rfl
    · rw [derivative_C_mul, derivative_X_sub_C, mul_one, aeval_C, map_eq_zero] at hz
      exact absurd hz (inv_ne_zero h0)

private theorem exists_crit_rat_zero_one (S : Finset ℚ) : ∃ h, Crit h (algebraMap ℚ Qb '' S) {0, 1} := by
  induction hN : S.card using Nat.strong_induction_on generalizing S with
  | _ N ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact exists_belyi_poly_of_two_points (zero_ne_one) _ (by simp)
  have ha := S.min'_mem hne
  have hb := S.max'_mem hne
  have hl := fun x hx => S.min'_le x hx
  have hu := fun x hx => S.le_max' x hx
  by_cases hc : ∀ x ∈ S, x = S.min' hne ∨ x = S.max' hne
  · by_cases he : S.min' hne = S.max' hne
    · refine exists_belyi_poly_of_two_points (a := S.min' hne) (b := S.min' hne + 1) (by simp) S fun x hx => Or.inl ?_
      exact (hc x hx).elim id fun h => h.trans he.symm
    · exact exists_belyi_poly_of_two_points he S hc
  · simp only [not_forall, not_or] at hc
    obtain ⟨c, hc, h1, h2⟩ := hc
    have k1 : S.min' hne < c := lt_of_le_of_ne (hl c hc) (Ne.symm h1)
    have k2 : c < S.max' hne := lt_of_le_of_ne (hu c hc) h2
    obtain ⟨f, hd, he, hz⟩ := exists_poly_identifying_critical_points k1 k2
    have hlt : (S.image fun x => f.eval x).card < N := by
      rw [← hN]
      refine lt_of_le_of_ne Finset.card_image_le fun h => ?_
      exact (k1.trans k2).ne (Finset.card_image_iff.1 h ha hb he)
    obtain ⟨g, hg⟩ := ih _ hlt _ rfl
    refine ⟨g.comp f, crit_comp ⟨hd, fun z h => ?_⟩ hg⟩
    have : z ∈ algebraMap ℚ Qb '' S := by
      rcases h with h | h
      · exact h
      · rcases hz z h with h | h | h
        exacts [⟨_, ha, h.symm⟩, ⟨_, hc, h.symm⟩, ⟨_, hb, h.symm⟩]
    obtain ⟨x, hx, rfl⟩ := this
    refine ⟨f.eval x, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx), ?_⟩
    rw [aeval_algebraMap_apply, coe_aeval_eq_eval]

theorem belyiStep2_holds : BelyiStep2 := by
  intro Z hZ hr
  have hf : (algebraMap ℚ Qb ⁻¹' Z).Finite := hZ.preimage (algebraMap ℚ Qb).injective.injOn
  have := exists_crit_rat_zero_one hf.toFinset
  rwa [Set.Finite.coe_toFinset, Set.image_preimage_eq_of_subset hr] at this

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
