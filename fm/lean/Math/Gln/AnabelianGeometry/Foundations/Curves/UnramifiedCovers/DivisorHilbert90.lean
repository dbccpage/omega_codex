import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.DivisorPushforwardFibres

noncomputable section

namespace PadicSections
namespace G

open B K

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

open Classical in
theorem exists_push_sub_eq_of_push_eq_zero (c : UnramifiedGaloisCover.UnramifiedGaloisCover₂ k F F') (τ : F' ≃ₐ[F] F')
    (hτ : ∀ σ, σ ∈ Subgroup.zpowers τ) (E : HDiv k F') (hE : c.push E = 0) :
    ∃ M : HDiv k F', HDiv.push (ConstantPreservingAut₄ τ) M - M = E := by
  suffices H : ∀ n : ℕ, ∀ E : HDiv k F', (∑ V ∈ E.support, (E V).natAbs) ≤ n →
      c.push E = 0 → ∃ M : HDiv k F', HDiv.push (ConstantPreservingAut₄ τ) M - M = E from H _ E le_rfl hE
  intro n
  induction n with
  | zero =>
    intro E hn _
    have h0 : E = 0 := by
      refine Finsupp.ext fun V => ?_
      rw [Finsupp.zero_apply]
      by_contra hV
      have hm := Finsupp.mem_support_iff.2 hV
      have h1 : (E V).natAbs ≤ ∑ V ∈ E.support, (E V).natAbs :=
        Finset.single_le_sum (f := fun V => (E V).natAbs) (fun _ _ => Nat.zero_le _) hm
      exact hV (Int.natAbs_eq_zero.1 (by omega))
    exact ⟨0, by simp [h0]⟩
  | succ n ih =>
    intro E hn hE
    by_cases h0 : E = 0
    · exact ⟨0, by simp [h0]⟩
    obtain ⟨P, hP⟩ : ∃ P, E P ≠ 0 := by
      by_contra h
      push Not at h
      exact h0 (Finsupp.ext fun a => by simpa using h a)
    obtain ⟨P, Q, hPQ, hPp, hQn⟩ : ∃ P Q, c.res P = c.res Q ∧ 0 < E P ∧ E Q < 0 := by
      rcases lt_or_gt_of_ne hP with hn' | hp
      · obtain ⟨Q, hQ, hQE⟩ := exists_neg_of_push_eq_zero c (-E) (by rw [map_neg, hE, neg_zero]) P
          (by simp only [Finsupp.coe_neg, Pi.neg_apply]; omega)
        simp only [Finsupp.coe_neg, Pi.neg_apply] at hQE
        exact ⟨Q, P, hQ, by omega, hn'⟩
      · obtain ⟨Q, hQ, hQE⟩ := exists_neg_of_push_eq_zero c E hE P hp
        exact ⟨P, Q, hQ.symm, hp, hQE⟩
    have hPQne : P ≠ Q := by rintro rfl; omega
    set E' : HDiv k F' := E - Finsupp.single P 1 + Finsupp.single Q 1 with hE'
    have hv : ∀ V, E' V = E V - (if V = P then 1 else 0) + (if V = Q then 1 else 0) := by
      intro V
      simp [E', Finsupp.single_apply, eq_comm]
    have hE'0 : c.push E' = 0 := by
      simp only [E', map_add, map_sub, hE]
      simp [UnramifiedGaloisCover.UnramifiedGaloisCover₂.push, Finsupp.mapDomain_single, hPQ]
    have hsub : E'.support ⊆ E.support := by
      intro V hV
      rw [Finsupp.mem_support_iff] at hV ⊢
      intro hEV
      apply hV
      rw [hv]
      by_cases h1 : V = P
      · subst h1; rw [if_pos rfl, if_neg hPQne]; omega
      · by_cases h2 : V = Q
        · subst h2; rw [if_neg h1, if_pos rfl]; omega
        · rw [if_neg h1, if_neg h2]; omega
    have hlt : ∑ V ∈ E'.support, (E' V).natAbs < ∑ V ∈ E.support, (E V).natAbs := by
      rw [Finset.sum_subset hsub (fun V _ hV => by
        rw [Finsupp.mem_support_iff, not_not] at hV
        rw [hV]; rfl)]
      apply Finset.sum_lt_sum
      · intro V _
        rw [hv]
        by_cases h1 : V = P
        · subst h1; rw [if_pos rfl, if_neg hPQne]; omega
        · by_cases h2 : V = Q
          · subst h2; rw [if_neg h1, if_pos rfl]; omega
          · rw [if_neg h1, if_neg h2]; omega
      · refine ⟨P, Finsupp.mem_support_iff.2 hPp.ne', ?_⟩
        rw [hv, if_pos rfl, if_neg hPQne]
        omega
    obtain ⟨M', hM'⟩ := ih E' (by omega) hE'0
    obtain ⟨j, hj⟩ := exists_iterate_push_eq_of_res_eq c τ hτ P Q hPQ
    obtain ⟨M0, hM0⟩ := exists_push_sub_eq_single_iterate_sub τ Q j
    rw [← hj] at hM0
    refine ⟨M' + M0, ?_⟩
    calc HDiv.push (ConstantPreservingAut₄ τ) (M' + M0) - (M' + M0)
        = (HDiv.push (ConstantPreservingAut₄ τ) M' - M') + (HDiv.push (ConstantPreservingAut₄ τ) M0 - M0) := by
          rw [map_add]; abel
      _ = E' + (Finsupp.single P 1 - Finsupp.single Q 1) := by rw [hM', hM0]
      _ = E := by rw [hE']; abel

theorem UnramifiedGaloisCover.divisorHilbert90_holds : UnramifiedGaloisCover.DivisorHilbert90 := by
  intro k F F' _ _ _ _ _ _ _ _ _ _ c τ hτ E hE
  exact exists_push_sub_eq_of_push_eq_zero c τ hτ E hE

end G
end PadicSections
