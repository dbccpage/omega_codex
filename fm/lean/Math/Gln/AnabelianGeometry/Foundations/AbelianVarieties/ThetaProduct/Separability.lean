import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.Statements

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductSeparability

open IntermediateField

theorem sep_mono {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {E E' : IntermediateField K Ω}
    (h : E ≤ E') {y : Ω} (hy : IsSeparable E y) : IsSeparable E' y := by
  let _ : Algebra E E' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hy.tower_top E'

theorem p12 : Statements₆.ThetaProductTwelfthClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' m hm X a ha
  show IsSeparable ↥(T.fl (m • X.1) ⊔ T'.fl (m • X.2)) a
  have key : T.fl X.1 ⊔ T'.fl X.2 ≤
      (separableClosure ↥(T.fl (m • X.1) ⊔ T'.fl (m • X.2)) Ω).restrictScalars K := by
    refine sup_le (fun y hy => ?_) (fun y hy => ?_)
    · rw [mem_restrictScalars, mem_separableClosure_iff]
      exact sep_mono le_sup_left (hT.o12 m hm X.1 y hy)
    · rw [mem_restrictScalars, mem_separableClosure_iff]
      exact sep_mono le_sup_right (hT'.o12 m hm X.2 y hy)
  have := key ha
  rw [mem_restrictScalars, mem_separableClosure_iff] at this
  exact this

end ThetaProductSeparability

end PadicSections.G.ThetaVarieties
