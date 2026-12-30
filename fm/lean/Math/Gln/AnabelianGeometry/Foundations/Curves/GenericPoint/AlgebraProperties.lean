import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FinitelyGeneratedAlgebra

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem exists_large_divisor_containing_functions (hF : IsFunField k F) (gs : Finset F) (T₀ : Finset (HPlace k F)) (g : ℕ) :
    ∃ (P : Finset (HPlace k F)) (M : ℕ), T₀ ⊆ P ∧ P.Nonempty ∧ 2 * g + 1 ≤ M ∧
      (∀ x ∈ gs, x ∈ LSp (∑ Q' ∈ P, Finsupp.single Q' (M : ℤ))) := by
  classical
  obtain ⟨-, hunif, hdiv, -, hinf, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  have : Nonempty (HPlace k F) := by
    haveI := hinf; infer_instance
  let dv : F → HDiv k F := fun x => if h : x = 0 then 0 else (hdiv x h).choose
  have hdv : ∀ x, x ≠ 0 → IsDivOf k F x (dv x) := fun x hx => by
    simp only [dv, dif_neg hx]; exact (hdiv x hx).choose_spec
  let Q0 : HPlace k F := Classical.arbitrary _
  let P : Finset (HPlace k F) := T₀ ∪ {Q0} ∪ gs.biUnion (fun x => (dv x).support)
  let M : ℕ := 2 * g + 1 + ∑ x ∈ gs, ∑ Q ∈ (dv x).support, ((dv x) Q).natAbs
  refine ⟨P, M, fun Q hQ => by simp [P, hQ], ⟨Q0, by simp [P]⟩, by omega, fun x hx => ?_⟩
  rw [mem_riemannRochSpace_iff_inL₃]
  intro V t ht
  by_cases hx0 : x = 0
  · subst hx0; simp
  rw [hdv x hx0 V t ht, sum_single_const_apply]
  apply zpow_le_zpow_of_le_one_of_ne_zero₂ (PadicSections.B.Voc_unif_ne_zero V ht) ht.1.le
  by_cases hV : V ∈ (dv x).support
  · have hVP : V ∈ P := by simp only [P, Finset.mem_union, Finset.mem_biUnion]; exact Or.inr ⟨x, hx, hV⟩
    rw [if_pos hVP]
    have h1 : ((dv x) V).natAbs ≤ ∑ Q ∈ (dv x).support, ((dv x) Q).natAbs :=
      Finset.single_le_sum (f := fun Q => ((dv x) Q).natAbs) (fun _ _ => Nat.zero_le _) hV
    have h2 : ∑ Q ∈ (dv x).support, ((dv x) Q).natAbs ≤
        ∑ x ∈ gs, ∑ Q ∈ (dv x).support, ((dv x) Q).natAbs :=
      Finset.single_le_sum (f := fun x => ∑ Q ∈ (dv x).support, ((dv x) Q).natAbs)
        (fun _ _ => Nat.zero_le _) hx
    have h3' : ((dv x) V).natAbs ≤ M := by simp only [M]; omega
    have h3 : (((dv x) V).natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast h3'
    have h4 : -((dv x) V) ≤ (((dv x) V).natAbs : ℤ) := by omega
    omega
  · rw [Finsupp.notMem_support_iff] at hV
    rw [hV]
    split_ifs <;> omega

end G
end PadicSections

end
