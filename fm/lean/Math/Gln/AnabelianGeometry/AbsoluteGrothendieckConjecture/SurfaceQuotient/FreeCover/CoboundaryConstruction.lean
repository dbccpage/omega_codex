import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FreeCover.FreePresentation

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {κ : Type} {Φ : Type} [Group Φ] (s : κ → Φ) (l l' : Φ → ℤ_[p])

def freeGroupHeisenbergHom : FreeGroup κ →* ProPSurfaceGroupDuality.TwistedHeisenbergMatrix ℤ_[p] :=
  FreeGroup.lift fun j => (⟨1, l' (s j), l (s j), 0⟩ : ProPSurfaceGroupDuality.TwistedHeisenbergMatrix ℤ_[p])

theorem freeGroupHeisenbergHom_u (v : FreeGroup κ) : (freeGroupHeisenbergHom p s l l' v).u = 1 := by
  let U : FreeGroup κ →* ℤ_[p]ˣ := MonoidHom.mk' (fun v => (freeGroupHeisenbergHom p s l l' v).u) (fun v w => by
    rw [map_mul, ProPSurfaceGroupDuality.TwistedHeisenbergMatrix.mul_def])
  have h : U = 1 := FreeGroup.ext_hom _ _ fun j => by
    show (freeGroupHeisenbergHom p s l l' (FreeGroup.of j)).u = 1
    simp [freeGroupHeisenbergHom]
  exact DFunLike.congr_fun h v

theorem freeGroupHeisenbergHom_a (hl' : ∀ y y' : Φ, l' (y * y') = l' y + l' y') (v : FreeGroup κ) :
    (freeGroupHeisenbergHom p s l l' v).a = l' (FreeGroup.lift s v) := by
  let A : FreeGroup κ →* Multiplicative ℤ_[p] :=
    MonoidHom.mk' (fun v => Multiplicative.ofAdd (freeGroupHeisenbergHom p s l l' v).a) (fun v w => by
      rw [map_mul, ProPSurfaceGroupDuality.TwistedHeisenbergMatrix.mul_def]
      simp only [freeGroupHeisenbergHom_u, Units.val_one, one_mul, ofAdd_add])
  let L : FreeGroup κ →* Multiplicative ℤ_[p] :=
    MonoidHom.mk' (fun v => Multiplicative.ofAdd (l' (FreeGroup.lift s v))) (fun v w => by
      rw [map_mul, hl', ofAdd_add])
  have h : A = L := FreeGroup.ext_hom _ _ fun j => by simp [A, L, freeGroupHeisenbergHom]
  exact Multiplicative.ofAdd.injective (DFunLike.congr_fun h v)

theorem freeGroupHeisenbergHom_b (hl : ∀ y y' : Φ, l (y * y') = l y + l y') (v : FreeGroup κ) :
    (freeGroupHeisenbergHom p s l l' v).b = l (FreeGroup.lift s v) := by
  let A : FreeGroup κ →* Multiplicative ℤ_[p] :=
    MonoidHom.mk' (fun v => Multiplicative.ofAdd (freeGroupHeisenbergHom p s l l' v).b) (fun v w => by
      rw [map_mul, ProPSurfaceGroupDuality.TwistedHeisenbergMatrix.mul_def]
      simp only [freeGroupHeisenbergHom_u, inv_one, Units.val_one, one_mul, ofAdd_add])
  let L : FreeGroup κ →* Multiplicative ℤ_[p] :=
    MonoidHom.mk' (fun v => Multiplicative.ofAdd (l (FreeGroup.lift s v))) (fun v w => by
      rw [map_mul, hl, ofAdd_add])
  have h : A = L := FreeGroup.ext_hom _ _ fun j => by simp [A, L, freeGroupHeisenbergHom]
  exact Multiplicative.ofAdd.injective (DFunLike.congr_fun h v)

theorem freeGroupHeisenbergHom_z_mul (hl : ∀ y y' : Φ, l (y * y') = l y + l y') (hl' : ∀ y y' : Φ, l' (y * y') = l' y + l' y')
    (v w : FreeGroup κ) : (freeGroupHeisenbergHom p s l l' (v * w)).z =
      (freeGroupHeisenbergHom p s l l' v).z + (freeGroupHeisenbergHom p s l l' w).z + l (FreeGroup.lift s v) * l' (FreeGroup.lift s w) := by
  rw [map_mul, ProPSurfaceGroupDuality.TwistedHeisenbergMatrix.mul_def]
  simp only [freeGroupHeisenbergHom_u, freeGroupHeisenbergHom_a p s l l' hl', freeGroupHeisenbergHom_b p s l l' hl, Units.val_one, mul_one]
end

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
