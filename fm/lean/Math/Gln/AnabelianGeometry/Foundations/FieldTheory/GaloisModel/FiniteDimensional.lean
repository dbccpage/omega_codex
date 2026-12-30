import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.IntermediateFieldEquiv

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

theorem finiteDimensional_of_adjoin_pair_eq_top {k E : Type} [Field k] [Field E] [Algebra k E] (y th : E)
    (hadj : IntermediateField.adjoin k {y, th} = ⊤) [IsGalois (IntermediateField.adjoin k {y}) E] :
    FiniteDimensional (IntermediateField.adjoin k {y}) E := by
  set L := IntermediateField.adjoin k {y}
  have hint : IsIntegral L th := (Algebra.IsAlgebraic.isAlgebraic th).isIntegral
  have htop : IntermediateField.adjoin L {th} = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hadj
  have h1 := IntermediateField.adjoin.finiteDimensional hint
  rw [htop] at h1
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

end Hzk
end G
end PadicSections
