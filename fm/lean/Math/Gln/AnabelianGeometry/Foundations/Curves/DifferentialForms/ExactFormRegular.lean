import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.LaurentOrder
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.LaurentExpansion

namespace PadicSections
namespace G

open B V

theorem exact_form_regular_of_simple_pole {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (W : HPlace k F) (t : F) (ht : IsUnif W t) (g h : F)
    (hg : O.dd (k := k) g ≠ 0) (hgh : O.dd (k := k) g = h • O.dd (k := k) t)
    (hh : W.1.valuation h ≤ W.1.valuation t ^ (-1 : ℤ)) : W.1.valuation h ≤ 1 := by
  obtain ⟨φ, hE⟩ := laurentExpansion_at_places k F hF W t ht
  obtain ⟨u, hu, hc⟩ := laurentExpansion_auxiliary_holds k F hF W t φ hE g
  have ht0 : O.dd (k := k) t ≠ 0 := by
    intro h0; apply hg; rw [hgh, h0, smul_zero]
  have hhu : h = u := by
    have e : (h - u) • O.dd (k := k) t = 0 := by rw [sub_smul, ← hgh, ← hu, sub_self]
    rcases smul_eq_zero.1 e with e | e
    · exact sub_eq_zero.1 e
    · exact absurd e ht0
  subst hhu
  have h1 := (valuation_le_zpow_iff_coeff_eq_zero₂ hE h (-1)).1 hh
  have h2 : ∀ m : ℤ, m < 0 → (φ h).coeff m = 0 := by
    intro m hm
    rcases lt_or_eq_of_le (show m ≤ -1 by omega) with h3 | h3
    · exact h1 m h3
    · rw [h3, hc]; simp
  have := (valuation_le_zpow_iff_coeff_eq_zero₂ hE h 0).2 h2
  simpa using this

end G
end PadicSections
