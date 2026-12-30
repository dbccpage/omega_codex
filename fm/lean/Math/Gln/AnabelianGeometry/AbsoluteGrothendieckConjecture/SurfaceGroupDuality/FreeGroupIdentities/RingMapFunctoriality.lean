import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Duality.FormAndCone

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.FreeGroupIdentities
open AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
noncomputable section

def heisenbergMap {R R' : Type} [CommRing R] [CommRing R'] (θ : R →+* R') : TwistedHeisenbergMatrix R →* TwistedHeisenbergMatrix R' where
  toFun A := ⟨Units.map θ.toMonoidHom A.u, θ A.a, θ A.b, θ A.z⟩
  map_one' := by
    apply TwistedHeisenbergMatrix.ext <;> simp [TwistedHeisenbergMatrix.one_def]
  map_mul' A B := by
    apply TwistedHeisenbergMatrix.ext <;> simp [TwistedHeisenbergMatrix.mul_def]

theorem surface_ring_map_functoriality : Map_Cut := by
  intro R R' _ _ θ g n u u' hu a b
  have h : ev u' (θ ∘ a) (θ ∘ b) = heisenbergMap θ (ev u a b) := by
    rw [ev, ev, map_surfaceRelator₅]
    congr 1
    funext s
    apply TwistedHeisenbergMatrix.ext
    · ext
      simp [heisenbergMap, hu]
    · rfl
    · rfl
    · simp [heisenbergMap]
  rw [h]
  exact ⟨rfl, rfl⟩

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.FreeGroupIdentities
