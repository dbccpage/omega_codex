import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.CompletenessStatement
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.QuotientLocal
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.AdicComplete
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.Basis
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.MaximalIdeal

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open KummerReductionSourceData

theorem R1c_holds : R1c := by
  intro p _ K _ X hX om _ W0 hW
  have : Finite X.k := hX.1
  have : CharP X.k p := hX.2.1
  obtain ⟨hW1, hR, hnp, hloc⟩ := hW
  obtain ⟨hnW, -, -⟩ := wittRing_norm_le_one_and_isUnit_or_dvd X.k om
  have hn : ∀ x ∈ W0, ‖x‖ ≤ 1 := fun x hx => hnW x (hW1 hx)
  obtain ⟨θ, hθ⟩ := exists_isPrimitiveRoot_card_sub_one X.k
  have hq := two_le_natCard_finiteField X.k
  obtain ⟨f, b, hb⟩ := exists_padicInt_basis_of_pow_eq_one _ _ (by omega) (isPrimitiveRoot_teichmullerMap om hθ).pow_eq_one W0 hR
    (hW1.trans (le_of_eq (wittRing_eq_closure_teichmuller_primitiveRoot X.k om hθ)))
  have hb' : ∀ x : W0, ∃ a : Fin f → ℤ_[p],
      (x : PadicAlgCl p) = ∑ i, ((a i : ℚ_[p]) : PadicAlgCl p) * (b i : PadicAlgCl p) :=
    fun x => (hb x).exists
  exact ⟨isAdicComplete_of_isCompact W0 hn hloc (isCompact_of_padicInt_basis W0 hR f b hb'),
    fun κ hκ => ⟨finite_quotient_span_prime_pow W0 hR f b hb' κ, isLocalRing_quotient_span_prime_pow W0 hnp hloc κ hκ⟩,
    fun κ x => norm_le_norm_prime_pow_iff_dvd W0 hn hloc κ x, f, b, hb⟩

end Hzk
end G
end PadicSections
