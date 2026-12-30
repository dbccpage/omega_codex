import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Degree
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.EffectiveDivisorsAndClasses

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_effective_linearly_equivalent_of_genus_le (hF : B.IsFunField ka K) {g : ℤ} (hg : B.IsGenus ka K g)
    (hdeg : ∀ V : B.HPlace ka K, V.deg = 1)
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D)
    (D : B.HDiv ka K) (hD : g ≤ D.deg) :
    ∃ E : B.HDiv ka K, 0 ≤ E ∧ E.deg = D.deg ∧ D - E ∈ B.Prin ka K := by
  obtain ⟨hfin, hle⟩ := hg.1 D
  have hpos : 0 < Module.finrank ka (B.LSp D) := by omega
  have hne : B.LSp D ≠ ⊥ := fun h => by rw [h, finrank_bot] at hpos; exact lt_irrefl _ hpos
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hP : dvF ka f ∈ B.Prin ka K := ⟨f, hf0, isDivOf_principalDivisor hd hf0⟩
  refine ⟨dvF ka f + D, (mem_riemannRochSpace_iff_functionDivisor_add_nonneg hu hd hf0 D).1 hf, ?_, ?_⟩
  · rw [deg_add_of_forall_deg_eq_one hdeg, deg_eq_zero_of_principal hF hP, zero_add]
  · have : D - (dvF ka f + D) = -dvF ka f := by abel
    rw [this]
    exact neg_mem hP

theorem exists_eq_sum_single_of_effective (hdeg : ∀ V : B.HPlace ka K, V.deg = 1) :
    ∀ (N : ℕ) (E : B.HDiv ka K), 0 ≤ E → E.deg = N →
      ∃ u : Fin N → B.HPlace ka K, E = ∑ i, Finsupp.single (u i) (1 : ℤ) := by
  intro N
  induction N with
  | zero =>
    intro E hE hdE
    refine ⟨Fin.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [deg_eq_sum_of_forall_deg_eq_one hdeg, Nat.cast_zero] at hdE
    ext V
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun V _ => hE V)).1 hdE
    by_cases hV : V ∈ E.support
    · exact h0 V hV
    · exact Finsupp.notMem_support_iff.1 hV
  | succ N ih =>
    intro E hE hdE
    have hE0 : E ≠ 0 := by
      rintro rfl
      rw [deg_eq_sum_of_forall_deg_eq_one hdeg, Finsupp.sum_zero_index] at hdE
      omega
    obtain ⟨V, hV⟩ := Finsupp.support_nonempty_iff.2 hE0
    have hV1 : 1 ≤ E V := by
      have := hE V
      have h2 := Finsupp.mem_support_iff.1 hV
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    have hE' : 0 ≤ E - Finsupp.single V 1 := by
      intro W
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · have := hE W; simp only [Finsupp.coe_zero, Pi.zero_apply] at this; omega
    have hdE' : (E - Finsupp.single V 1).deg = (N : ℤ) := by
      rw [sub_eq_add_neg, deg_add_of_forall_deg_eq_one hdeg, ← Finsupp.single_neg, deg_single_of_forall_deg_eq_one₂ hdeg, hdE]
      push_cast; ring
    obtain ⟨u, hu⟩ := ih _ hE' hdE'
    refine ⟨Fin.cons V u, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← hu]
    abel

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
