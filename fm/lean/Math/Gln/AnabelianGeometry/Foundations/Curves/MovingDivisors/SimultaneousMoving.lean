import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.LinearEquivalence

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem OMoveB_ind (I : Finset ℕ) (GG : ℕ → HDiv k F → Prop) (adm : HPlace k F → Prop)
    [Infinite (HPlace k F)] (hd1 : ∀ V : HPlace k F, V.deg = 1)
    (hA : ∀ i ∈ I, ∀ X : HDiv k F, X.deg = 0 → GG i X → ∀ q, adm q →
      {P | ¬ GG i (X + Finsupp.single P 1 - Finsupp.single q 1)}.Finite) :
    ∀ M : ℕ, ∀ X Q : ℕ → HDiv k F, (∀ i ∈ I, 0 ≤ Q i ∧ (Q i).deg = M ∧
      (∀ V, Q i V ≠ 0 → adm V) ∧ (X i).deg = 0 ∧ GG i (X i)) →
      ∃ Ps : HDiv k F, Ps.deg = M ∧ ∀ i ∈ I, GG i (X i + Ps - Q i) := by
  have h1 := OMoveA_deg_single hd1
  intro M
  induction M with
  | zero =>
    intro X Q h
    refine ⟨0, OMoveA_deg_zero, fun i hi => ?_⟩
    obtain ⟨h0, hdeg, -, -, hG⟩ := h i hi
    rw [OMoveA_eq_zero hd1 (Q i) h0 (by exact_mod_cast hdeg)]
    simpa using hG
  | succ M ih =>
    intro X Q h
    have hq : ∀ i, ∃ q : HPlace k F, i ∈ I → 0 < Q i q := by
      intro i
      by_cases hi : i ∈ I
      · obtain ⟨h0, hdeg, -, -, -⟩ := h i hi
        have hne : Q i ≠ 0 := by
          intro e
          rw [e, OMoveA_deg_zero] at hdeg
          omega
        obtain ⟨q, hq⟩ := Finsupp.ne_iff.1 hne
        exact ⟨q, fun _ => lt_of_le_of_ne (by simpa using Finsupp.le_def.1 h0 q)
          (Ne.symm (by simpa using hq))⟩
      · exact ⟨Classical.arbitrary _, fun h' => absurd h' hi⟩
    choose qf hqf using hq
    have hfin : (⋃ i ∈ (I : Set ℕ),
        {P | ¬ GG i (X i + Finsupp.single P 1 - Finsupp.single (qf i) 1)}).Finite :=
      Set.Finite.biUnion I.finite_toSet fun i hi =>
        hA i hi (X i) (h i hi).2.2.2.1 (h i hi).2.2.2.2 (qf i)
          ((h i hi).2.2.1 _ (ne_of_gt (hqf i hi)))
    obtain ⟨P, hP⟩ := hfin.infinite_compl.nonempty
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not,
      Finset.mem_coe] at hP
    obtain ⟨Ps, hPs, hall⟩ := ih (fun i => X i + Finsupp.single P 1 - Finsupp.single (qf i) 1)
      (fun i => Q i - Finsupp.single (qf i) 1) (by
        intro i hi
        obtain ⟨h0, hdeg, hadm, hX0, hG⟩ := h i hi
        have hqi := hqf i hi
        refine ⟨?_, ?_, ?_, ?_, hP i hi⟩
        · rw [Finsupp.le_def]
          intro V
          by_cases hV : V = qf i
          · subst hV
            simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, Finsupp.coe_zero,
              Pi.zero_apply]
            omega
          · have := Finsupp.le_def.1 h0 V
            have hs : (Finsupp.single (qf i) (1 : ℤ)) V = 0 := by
              classical rw [Finsupp.single_apply, if_neg (Ne.symm hV)]
            simp only [Finsupp.coe_sub, Pi.sub_apply, hs, sub_zero]
            simpa using this
        · rw [OMoveA_deg_sub, hdeg, h1]
          push_cast; ring
        · intro V hV
          by_cases hVq : V = qf i
          · subst hVq; exact hadm _ (ne_of_gt hqi)
          · apply hadm
            simpa [Finsupp.single_apply, Ne.symm hVq] using hV
        · rw [OMoveA_deg_sub, OMoveA_deg_add, hX0, h1, h1]; ring)
    refine ⟨Ps + Finsupp.single P 1, ?_, fun i hi => ?_⟩
    · rw [OMoveA_deg_add, hPs, h1]; push_cast; ring
    · have e : X i + (Ps + Finsupp.single P 1) - Q i =
          (X i + Finsupp.single P 1 - Finsupp.single (qf i) 1) + Ps -
            (Q i - Finsupp.single (qf i) 1) := by abel
      rw [e]
      exact hall i hi

end G
end PadicSections
end
