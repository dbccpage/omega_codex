import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.CuttingPolynomials
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.PrincipalDegreeZero

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F K₁ : Type} [Field k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]

theorem isDivOf_unique₃ [IsAlgClosed k] (hF : IsFunField k F) {f : F} {D D' : HDiv k F}
    (h1 : IsDivOf k F f D) (h2 : IsDivOf k F f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF V
  exact (zpow_right_strictAnti₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1).injective
    ((h1 V t ht).symm.trans (h2 V t ht))

theorem netMemberAt_isNetMember_and_reduced [IsAlgClosed k] (hF : IsFunField k F) {y g : F} {F₀ : HDiv k F}
    {s : Fin 3 → k} (h : HasReducedMember y g F₀ s) :
    IsNetMember y g F₀ s (NetMemberAt y g F₀ s) ∧ IsReducedEffectiveDivisor₂ (NetMemberAt y g F₀ s) := by
  obtain ⟨-, D, hD, hR⟩ := h
  have hc : ∃ D, IsNetMember y g F₀ s D := ⟨D, hD⟩
  have he : NetMemberAt y g F₀ s = D := by
    unfold NetMemberAt
    rw [dif_pos hc]
    have := isDivOf_unique₃ hF hc.choose_spec hD
    simpa using this
  rw [he]
  exact ⟨hD, hR⟩

theorem netMap_eq_of_isDivOf [IsAlgClosed k] {k' F' : Type} [Field k'] [Field F'] [Algebra k' F']
    (hF : IsFunField k F) (V0 : HPlace k F) {n : ℕ} (mp : WGa k F n →+ Pic k' F') {y g : F}
    {s : Fin 3 → k} {D : HDiv k F} (hD : IsDivOf k F (E3a y g s) D) (h : (D, (0 : HDiv k F)) ∈ WGa k F n) :
    E3t n mp y g s = mp ⟨_, h⟩ := by
  have hne := ne_zero_of_isDivOf₂ hF V0 hD
  have hc : ∃ D : HDiv k F, E3a y g s ≠ 0 ∧ IsDivOf k F (E3a y g s) D := ⟨D, hne, hD⟩
  unfold E3t
  rw [dif_pos hc]
  have := isDivOf_unique₃ hF hc.choose_spec.2 hD
  congr 1
  exact Subtype.ext (by simp [this])

end G
end PadicSections

end
