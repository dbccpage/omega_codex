import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.FrobeniusOfSums

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem lift_pow₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (hδ : IsDerivationLiftToFunctions C L D δ) (e : C.F)
    (he : e ∈ C.FunctionSubfieldOver L) (n : ℕ) : δ (e ^ n) = (n : C.F) * e ^ (n - 1) * δ e := by
  have h1 : δ 1 = 0 := (DerivationKernelSubfield (C.FunctionSubfieldOver L) δ hδ.1).one_mem.2
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [pow_succ, (hδ.1 _ ((C.FunctionSubfieldOver L).pow_mem he n) _ he).2.2, ih]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring

theorem sum_smul_mem_and_lift_mem_place {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (hδ : IsDerivationLiftToFunctions C L D δ) (V : C.CurvePlace₂)
    (s : Finset C.F) (ℓ : C.F → L) (hs : ∀ x ∈ s, x ∈ C.FunctionSubfieldOver L ∧ x ∈ V.1 ∧ δ x ∈ V.1) :
    (∑ x ∈ s, ((ℓ x : L) : Ω) • x) ∈ C.FunctionSubfieldOver L ∧ (∑ x ∈ s, ((ℓ x : L) : Ω) • x) ∈ V.1 ∧
      δ (∑ x ∈ s, ((ℓ x : L) : Ω) • x) ∈ V.1 := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨zero_mem _, V.1.zero_mem, by
      rw [(DerivationKernelSubfield (C.FunctionSubfieldOver L) δ hδ.1).zero_mem.2]; exact V.1.zero_mem⟩
  | insert x s hx ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    obtain ⟨x1, x2, x3⟩ := hs x (Finset.mem_insert_self x s)
    rw [Finset.sum_insert hx]
    have hl : algebraMap Ω C.F ((ℓ x : L) : Ω) ∈ C.FunctionSubfieldOver L :=
      Subfield.subset_closure (Or.inr ⟨_, (ℓ x).2, rfl⟩)
    have hm : ((ℓ x : L) : Ω) • x ∈ C.FunctionSubfieldOver L := by
      rw [Algebra.smul_def]; exact (C.FunctionSubfieldOver L).mul_mem hl x1
    refine ⟨(C.FunctionSubfieldOver L).add_mem hm i1, V.1.add_mem _ _ (by
      rw [Algebra.smul_def]; exact V.1.mul_mem _ _ (V.2.1 _) x2) i2, ?_⟩
    rw [(hδ.1 _ hm _ i1).2.1]
    refine V.1.add_mem _ _ ?_ i3
    rw [Algebra.smul_def, (hδ.1 _ hl _ x1).2.2, hδ.2 _ (ℓ x).2]
    exact V.1.add_mem _ _ (V.1.mul_mem _ _ (V.2.1 _) x3) (V.1.mul_mem _ _ x2 (V.2.1 _))

end PadicSections.G.Mv
