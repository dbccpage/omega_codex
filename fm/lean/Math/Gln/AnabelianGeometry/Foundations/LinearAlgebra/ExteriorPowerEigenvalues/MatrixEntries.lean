import Mathlib

namespace PadicSections
namespace G
namespace ExteriorPowerEntries

open Module Set.powersetCard exteriorPower

theorem ent {F V J : Type} [Field F] [AddCommGroup V] [Module F V] [LinearOrder J] [Fintype J] [DecidableEq J]
    (c : Basis J F V) (n : ℕ) (f : V →ₗ[F] V) (s t : Set.powersetCard J n) :
    LinearMap.toMatrix (c.exteriorPower n) (c.exteriorPower n) (exteriorPower.map n f) s t =
      (Matrix.of fun i j => c.repr (f (c (ofFinEmbEquiv.symm t i))) (ofFinEmbEquiv.symm s j)).det := by
  rw [LinearMap.toMatrix_apply, basis_repr_apply, basis_apply, map_apply_ιMulti_family, ιMulti_family,
    ιMultiDual_apply_ιMulti]
  rfl

end ExteriorPowerEntries
end G
end PadicSections
