import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem forall_mem_support_divisor_add (P : C.CurvePlace₂ → Prop) {A B : C.Dv} (hA : ∀ V ∈ A.support, P V)
    (hB : ∀ V ∈ B.support, P V) : ∀ V ∈ (A + B).support, P V := by
  intro V hV
  rcases Finset.mem_union.1 (Finsupp.support_add hV) with h | h
  exacts [hA V h, hB V h]

theorem forall_mem_support_divisor_neg (P : C.CurvePlace₂ → Prop) {A : C.Dv} (hA : ∀ V ∈ A.support, P V) :
    ∀ V ∈ (-A).support, P V := by
  intro V hV
  rw [Finsupp.support_neg] at hV
  exact hA V hV

theorem forall_mem_support_divisor_sub (P : C.CurvePlace₂ → Prop) {A B : C.Dv} (hA : ∀ V ∈ A.support, P V)
    (hB : ∀ V ∈ B.support, P V) : ∀ V ∈ (A - B).support, P V := by
  rw [sub_eq_add_neg]
  exact forall_mem_support_divisor_add P hA (forall_mem_support_divisor_neg P hB)

theorem forall_mem_support_divisor_single (P : C.CurvePlace₂ → Prop) (W : C.CurvePlace₂) (n : ℤ) (hW : P W) :
    ∀ V ∈ (Finsupp.single W n).support, P V := by
  intro V hV
  have h := Finsupp.support_single_subset hV
  rw [Finset.mem_singleton] at h
  subst h
  exact hW

theorem supp_nInf (P : C.CurvePlace₂ → Prop) (hW : P C.inf) (N : ℤ) :
    ∀ V ∈ (C.nInf N).support, P V := by
  intro V hV
  exact forall_mem_support_divisor_single P C.inf 1 hW V (Finsupp.support_smul hV)

theorem forall_mem_support_sum_pnt (P : C.CurvePlace₂ → Prop) (Q : ℕ → C.CurvePlace₂) (hQ : ∀ i, P (Q i)) (j : ℕ) :
    ∀ V ∈ (∑ i ∈ Finset.range j, C.pnt (Q i)).support, P V := by
  intro V hV
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hV)
  exact forall_mem_support_divisor_single P (Q i) 1 (hQ i) V hi

theorem pt_of_mem_support_of_fx (L : IntermediateField K Ω)
    (hfin : ∀ V : C.CurvePlace₂, {W | ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧ C.gp σ V = W}.Finite →
      ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → C.gp σ V = V)
    (hfix : ∀ V : C.CurvePlace₂, (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → C.gp σ V = V) → C.IsRationalPointOver L V)
    (X : C.Dv) (hX : C.IsGaloisFixedDivisor L X) : ∀ V ∈ X.support, C.IsRationalPointOver L V := by
  intro V hV
  apply hfix V
  apply hfin V
  apply X.support.finite_toSet.subset
  rintro W ⟨σ, hσ, rfl⟩
  have h1 : C.gs σ X = X := hX σ hσ
  have h2 : (C.gs σ X) (C.gp σ V) = X V := B.HDiv.push_apply (C.lift σ) X V
  rw [h1] at h2
  simp only [Finset.mem_coe, Finsupp.mem_support_iff] at hV ⊢
  rw [h2]
  exact hV

end PadicSections.G.ThetaVarieties
