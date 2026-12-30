import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem FL_mono₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L L' : IntermediateField K Ω} (h : L ≤ L') : C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver L' := by
  unfold Cv.FunctionSubfieldOver
  refine Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono ?_))
  intro a ha
  exact h ha

theorem ptF_mono {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (V : C.CurvePlace₂) {L L' : IntermediateField K Ω} (h : L ≤ L') : C.ptF L V ≤ C.ptF L' V := by
  unfold Cv.ptF
  refine IntermediateField.adjoin.mono _ _ _ (Set.union_subset_union (fun a ha => h ha) ?_)
  rintro a ⟨f, hf, hfV, rfl⟩
  exact ⟨f, FL_mono₂ C h hf, hfV, rfl⟩

theorem induction_adjoin_purely_inseparable_descent {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (k₀ : IntermediateField K Ω)
    (p : ℕ) (Q : IntermediateField K Ω → Prop) (hmono : ∀ L L' : IntermediateField K Ω, L' ≤ L → Q L' → Q L)
    (hstep : ∀ (L₁ L₂ : IntermediateField K Ω) (b : Ω), L₁ ≤ k₀ → b ∈ k₀ → b ^ p ∈ L₁ →
      L₂ ≤ L₁ ⊔ IntermediateField.adjoin K {b} → Q L₂ → Q L₁) :
    ∀ T : Finset Ω, (∀ a ∈ T, a ∈ k₀ ∧ ∃ e : ℕ, a ^ p ^ e ∈ (⊥ : IntermediateField K Ω)) →
      Q (IntermediateField.adjoin K (T : Set Ω)) → Q ⊥ := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ h
    simpa using h
  | insert a T haT ih =>
    intro hT h
    obtain ⟨hak, e, he⟩ := hT a (Finset.mem_insert_self a T)
    have hT' : ∀ b ∈ T, b ∈ k₀ ∧ ∃ e : ℕ, b ^ p ^ e ∈ (⊥ : IntermediateField K Ω) :=
      fun b hb => hT b (Finset.mem_insert_of_mem hb)
    apply ih hT'
    have hLk : IntermediateField.adjoin K (T : Set Ω) ≤ k₀ :=
      IntermediateField.adjoin_le_iff.2 fun b hb => (hT' b hb).1
    have hpow : ∀ i : ℕ, a ^ p ^ i ∈ k₀ := fun i => pow_mem hak _
    have hQ : ∀ i : ℕ, Q (IntermediateField.adjoin K (T : Set Ω) ⊔ IntermediateField.adjoin K {a ^ p ^ i}) := by
      intro i
      induction i with
      | zero =>
        refine hmono _ _ ?_ h
        rw [pow_zero, pow_one]
        refine IntermediateField.adjoin_le_iff.2 ?_
        intro b hb
        rw [Finset.coe_insert] at hb
        rcases hb with rfl | hb
        · exact (le_sup_right : IntermediateField.adjoin K {b} ≤ _) (IntermediateField.mem_adjoin_simple_self K b)
        · exact (le_sup_left : IntermediateField.adjoin K (T : Set Ω) ≤ _) (IntermediateField.subset_adjoin K _ hb)
      | succ i ihi =>
        refine hstep (IntermediateField.adjoin K (T : Set Ω) ⊔ IntermediateField.adjoin K {a ^ p ^ (i + 1)})
          (IntermediateField.adjoin K (T : Set Ω) ⊔ IntermediateField.adjoin K {a ^ p ^ i}) (a ^ p ^ i)
          (sup_le hLk (IntermediateField.adjoin_le_iff.2 ?_)) (hpow i) ?_ ?_ ihi
        · intro b hb
          rw [Set.mem_singleton_iff] at hb
          rw [hb]; exact hpow (i + 1)
        · refine (le_sup_right : IntermediateField.adjoin K {a ^ p ^ (i + 1)} ≤ _) ?_
          rw [← pow_mul, ← pow_succ]
          exact IntermediateField.mem_adjoin_simple_self K _
        · exact sup_le (le_trans le_sup_left le_sup_left) le_sup_right
    refine hmono _ _ (sup_le le_rfl ?_) (hQ e)
    refine IntermediateField.adjoin_le_iff.2 ?_
    intro b hb
    rw [Set.mem_singleton_iff] at hb
    rw [hb]
    exact (bot_le : (⊥ : IntermediateField K Ω) ≤ _) he

theorem chow_rigidity_of_step_of_tower (hStep : ClassDescentDegreePStep) (hApproximatingTowers : ClassOverInseparableTower) : Chw := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hK X hGX hred
  obtain ⟨S, hS, hfl⟩ := hApproximatingTowers p K k Ω hp hU C hC Δ C' hC' Δ' P hP hK X hGX hred
  exact induction_adjoin_purely_inseparable_descent (k0 K k Ω) p (fun L => C.fl X ≤ C'.ptF L P)
    (fun L L' hLL' h => le_trans h (ptF_mono C' P hLL'))
    (hStep p K k Ω hp hU C hC Δ C' hC' Δ' P hP hK X hGX hred) S hS hfl

end PadicSections.G.Mv
