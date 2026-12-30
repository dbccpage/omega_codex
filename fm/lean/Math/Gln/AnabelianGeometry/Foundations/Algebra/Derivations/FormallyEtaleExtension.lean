import Mathlib

namespace PadicSections.G

open KaehlerDifferential TensorProduct

theorem exists_derivation_extension_of_formallyEtale (R S T : Type) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    (d : Derivation R S T) : ∃ d' : Derivation R T T, ∀ s, d' (algebraMap S T s) = d s := by
  let f : Ω[S⁄R] →ₗ[S] T := d.liftKaehlerDifferential
  let g : T ⊗[S] Ω[S⁄R] →ₗ[T] T := LinearMap.liftBaseChange T f
  let h : Ω[T⁄R] →ₗ[T] T := g.comp (tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap
  refine ⟨h.compDer (KaehlerDifferential.D R T), fun s => ?_⟩
  simp [h, g, f, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

end PadicSections.G
