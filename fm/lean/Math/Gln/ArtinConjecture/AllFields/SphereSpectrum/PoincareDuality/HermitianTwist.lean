import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.RepresentationSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical TensorProduct
open ArtinSoluble.Z.K hiding ExactAt cob
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch

theorem isSphere_hermTw (p N : ℕ) [Fact p.Prime] [StableData p] [Stable p] (K : Type) {G : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K] [Group G]
    [MulSemiringAction G K] (odd : Odd (Nat.card G)) : IsSphere (OrientedSphereDiagram.hfRep OrientedSphereDiagram.symSemi) (OrientedSphereDiagram.hermTw p N K G) := by
  obtain ⟨θ, h⟩ := OrientedSphereDiagram.exists_lin_herm p N K odd
  exact ⟨h.sp.1, θ, h.sp.3.map (Y := .const p _ (ZMod p)) (fun _ a => a) (fun _ _ _ => rfl) (fun _ => one_mul) fun _ => .id, h.len, h.thom 1⟩

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
