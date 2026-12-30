import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ResidueSum
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.BaseChangeIsomorphism

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

theorem constantFieldExtension_properties_holds : ConstantBaseChangeProperties := by
  intro p _ k K _ _ _ _ _ hK S hSf hSP n _ F _ _ ι s h
  have hc := constantBaseChange_places_over_finite_set k K _ F ι s hK h S hSf hSP
  exact ⟨isFunField_of_isConstantBaseChange k K _ F ι s hK h, fun g hg => isGenus_of_isConstantBaseChange hK h hg,
    finite_orbit_of_isConstantBaseChange k K _ F ι s h, fun V f hf => exists_valuation_eq_of_isConstantBaseChange k K _ F ι s hK h V f hf,
    comap_mem_of_isConstantBaseChange k K _ F ι s h, hc.1, hc.2,
    fun om m _ b _ hbS => teichmuller_residue_sum_constant_extension p k K hK S n F ι s h om m b hbS⟩

end ConstantBaseChange
end G
end PadicSections

end
