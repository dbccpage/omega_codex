import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.Statements

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PadicSections.G

theorem LyndonWordBrackets.tors : LyndonWordBrackets.TorsSt := by
  intro R _ X r hr a ha
  have h1 : r • (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X) a) = 0 := by
    rw [← map_smul, ha, map_zero]
  have h2 : FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X) a = 0 := by
    apply MonoidAlgebra.coeff_injective
    ext w
    have h3 := congrArg (fun f => MonoidAlgebra.coeff f w) h1
    simp only [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply, smul_eq_mul] at h3
    simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact (mem_nonZeroDivisors_iff.mp hr).1 _ h3
  exact (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)).injective
    (by rw [h2, map_zero])

end PadicSections.G
