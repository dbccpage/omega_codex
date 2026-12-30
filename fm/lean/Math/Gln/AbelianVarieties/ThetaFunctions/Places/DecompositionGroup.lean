import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.Defs

namespace ThetaGeometricPoints

open NumberField Five
variable {K : Fld}

def Emb.dec {w : FinitePrime₄ K} (E : Emb w) : Subgroup (Gal K) where
  carrier := {g | ∀ z, ‖E.e (g.1 z)‖ = ‖E.e z‖}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb z := (ha (b.1 z)).trans (hb z)
  inv_mem' {a} ha z := by
    rw [← ha]
    exact congrArg (fun y => ‖E.e y‖) (a.1.apply_symm_apply z)

abbrev Emb.Ine {w : FinitePrime₄ K} (E : Emb w) (g : Gal K) : Prop := IsFrob E.e 1 g.1

variable [NumberField K]
end ThetaGeometricPoints
