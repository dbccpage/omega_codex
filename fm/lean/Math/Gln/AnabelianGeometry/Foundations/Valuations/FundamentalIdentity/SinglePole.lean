import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.ShiftedOrders
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

namespace PadicSections
namespace G
namespace FundamentalIdentityPole

open B

theorem pole (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (P : HPlace k F) :
    ∃ (u : F) (D : HDiv k F) (m : ℕ), u ≠ 0 ∧ IsDivOf k F u D ∧ 0 < m ∧ D P = -(m : ℤ) ∧
      ∀ V, V ≠ P → 0 ≤ D V := by
  classical
  obtain ⟨⟨g, hg⟩, hunif, hdiv, hL0, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k F hF
  set D0 : HDiv k F := Finsupp.single P ((g : ℤ) + 1) with hD0
  have hdeg0 : D0.deg = (g : ℤ) + 1 := by
    simp only [HDiv.deg, hD0]
    rw [Finsupp.sum_single_index (by simp), hdeg P]; simp
  obtain ⟨hfd, hge⟩ := hg.1 D0
  rw [hdeg0] at hge
  obtain ⟨hfd0, -⟩ := hg.1 0
  have hex : ∃ f ∈ LSp D0, f ∉ LSp (0 : HDiv k F) := by
    by_contra hne
    push Not at hne
    have hle : LSp D0 ≤ LSp (0 : HDiv k F) := fun f hf => hne f hf
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hfL, hf0L⟩ := hex
  have hf0 : f ≠ 0 := by rintro rfl; exact hf0L (Submodule.zero_mem _)
  obtain ⟨H, hH⟩ := hdiv f hf0
  have h1 := (inL_iff_neg_le_divisor hunif hH).1 (mem_riemannRochSpace_iff_inL₃.1 hfL)
  have h2 : ¬ ∀ V, -(0 : HDiv k F) V ≤ H V := fun h =>
    hf0L (mem_riemannRochSpace_iff_inL₃.2 ((inL_iff_neg_le_divisor hunif hH).2 h))
  have hoff : ∀ V, V ≠ P → 0 ≤ H V := by
    intro V hV
    have := h1 V
    simp only [hD0, Finsupp.single_apply, if_neg (Ne.symm hV), neg_zero] at this
    exact this
  have hP : H P < 0 := by
    by_contra hc
    push Not at hc
    apply h2
    intro V
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero]
    by_cases hV : V = P
    · subst hV; exact hc
    · exact hoff V hV
  refine ⟨f, H, (-(H P)).toNat, hf0, hH, by omega, by omega, hoff⟩

end FundamentalIdentityPole
end G
end PadicSections
