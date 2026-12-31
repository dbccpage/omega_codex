import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fr_ker_gen {P Q : Type} [Group P] [Group Q] {q : P →* Q} (hq : PuncturedLineInertia.Cen p q) :
    ∃ z0 : P, q z0 = 1 ∧ z0 ^ p = 1 ∧ ∀ y : P, q y = 1 → ∃ n : ℕ, y = z0 ^ n := by
  obtain ⟨hPf, -, -, -, hc⟩ := hq
  haveI := hPf
  haveI : Fact (Nat.card q.ker).Prime := ⟨hc ▸ Fact.out⟩
  rcases Subgroup.bot_or_exists_ne_one q.ker with h | ⟨z0, hz0, hne⟩
  · exfalso
    have h1 := hc
    rw [h, Subgroup.card_bot] at h1
    exact (Fact.out : p.Prime).one_lt.ne h1
  refine ⟨z0, hz0, ?_, fun y hy => ?_⟩
  · have h1 : (⟨z0, hz0⟩ : q.ker) ^ Nat.card q.ker = 1 := pow_card_eq_one'
    rw [hc] at h1
    have h2 := congrArg Subtype.val h1
    simpa using h2
  · let H : Subgroup q.ker := Subgroup.zpowers ⟨z0, hz0⟩
    have hH : H = ⊤ := (Subgroup.eq_bot_or_eq_top_of_prime_card H).resolve_left fun h => hne (by
      have h1 : (⟨z0, hz0⟩ : q.ker) ∈ H := Subgroup.mem_zpowers _
      rw [h, Subgroup.mem_bot] at h1
      exact congrArg Subtype.val h1)
    have hy' : (⟨y, hy⟩ : q.ker) ∈ H := hH ▸ Subgroup.mem_top _
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.2 hy'
    refine ⟨n, ?_⟩
    have h2 := congrArg Subtype.val hn
    simpa using h2.symm

open Classical in
theorem fr_div {k M : Type} [Field k] [Field M] [Algebra k M] (R : Finset (Place k M)) (V0 : Place k M)
    (n : Place k M → ℕ) :
    ∃ D : Dv k M, deg D = 0 ∧ ∀ V : Place k M, V ≠ V0 → D V = if V ∈ R then -(n V : ℤ) else 0 := by
  classical
  refine ⟨∑ W ∈ R, (Finsupp.single W (-(n W : ℤ)) + Finsupp.single V0 (n W : ℤ)), ?_, fun V hV => ?_⟩
  · unfold deg
    rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
    refine Finset.sum_eq_zero fun W _ => ?_
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    ring
  · rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hV), add_zero]
    rw [Finset.sum_ite_eq']
    try (split_ifs <;> rfl)

end
end AbsoluteGrothendieck.CurveSurfaceGroup
