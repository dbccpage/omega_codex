import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.PrincipalDivisors

namespace AbsoluteGrothendieck.CurvePicardCorrespondences

theorem divisorClassRepresentation_holds : ClassStatement := fun k _ _ X =>
  ⟨exists_divisorClass_rep, fun D => ⟨fun h => ⟨_, (mem_Dz_iff_deg_eq_zero D).2 h, rfl⟩, fun ⟨_, h, _⟩ => (mem_Dz_iff_deg_eq_zero D).1 h⟩,
    fun _ hf => ⟨_, isDiv_dv_of_ne_zero hf⟩, fun _ _ _ _ hx hy => ⟨divisorClass_rep_add hx hy, divisorClass_rep_neg hx, divisorClass_eq_iff_isDiv_sub_of_rep hx hy⟩,
    fun _ _ n hx => rep_zsmul hx n⟩

end AbsoluteGrothendieck.CurvePicardCorrespondences
