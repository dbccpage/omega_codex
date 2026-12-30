import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DiscriminantExponent.Adjugate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.SemilinearStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section

section
variable {G : Type} [Group G] {S : Type} [CommRing S] [IsDomain S] {J : Type} [AddCommGroup J] [Module S J]
  {ι : S ≃+* S}

def semilinearFormAction (θ : G →* (S ≃+* S)) (τ : G →* AddMonoid.End J) (g : G) (l : J → S) : J → S :=
  fun w => θ g (l (τ g⁻¹ w))

theorem endAction_apply_inv_apply (τ : G →* AddMonoid.End J) (g : G) (w : J) : τ g (τ g⁻¹ w) = w := by
  have h := DFunLike.congr_fun (map_mul τ g g⁻¹) w
  rw [mul_inv_cancel, map_one] at h
  exact h.symm

theorem ringEquivAction_apply_inv_apply (θ : G →* (S ≃+* S)) (g : G) (a : S) : θ g (θ g⁻¹ a) = a := by
  have h := DFunLike.congr_fun (map_mul θ g g⁻¹) a
  rw [mul_inv_cancel, map_one] at h
  exact h.symm

theorem formAction_mem_semilinearForms (θ : G →* (S ≃+* S)) (τ : G →* AddMonoid.End J)
    (hτ : ∀ (y : G) (a : S) (m : J), τ y (a • m) = θ y a • τ y m)
    (hθι : ∀ (g : G) (a : S), θ g (ι a) = ι (θ g a)) (g : G) {l : J → S} (hl : l ∈ semilinearFormsSubmodule ι) :
    semilinearFormAction θ τ g l ∈ semilinearFormsSubmodule ι := by
  intro a w w'
  simp only [semilinearFormAction]
  rw [map_add, hτ, hl, map_add, map_mul, hθι, ringEquivAction_apply_inv_apply]

theorem formAction_add (θ : G →* (S ≃+* S)) (τ : G →* AddMonoid.End J) (g : G) (l l' : J → S) :
    semilinearFormAction θ τ g (l + l') = semilinearFormAction θ τ g l + semilinearFormAction θ τ g l' := by
  funext w; simp [semilinearFormAction]

theorem formAction_smul (θ : G →* (S ≃+* S)) (τ : G →* AddMonoid.End J) (g : G) (c : S) (l : J → S) :
    semilinearFormAction θ τ g (c • l) = θ g c • semilinearFormAction θ τ g l := by
  funext w; simp [semilinearFormAction]

theorem formAction_equivariant_form (θ : G →* (S ≃+* S)) (τ : G →* AddMonoid.End J) (b : J → J → S)
    (hbτ : ∀ (g : G) (z w : J), b (τ g z) (τ g w) = θ g (b z w)) (g : G) (z : J) :
    semilinearFormAction θ τ g (b z) = b (τ g z) := by
  funext w
  simp only [semilinearFormAction]
  rw [← hbτ, endAction_apply_inv_apply]

theorem formAction_one (θ : G →* (S ≃+* S)) (τ : G →* AddMonoid.End J) (l : J → S) :
    semilinearFormAction θ τ 1 l = l := by
  funext w; simp [semilinearFormAction]

theorem formAction_mul (θ : G →* (S ≃+* S)) (τ : G →* AddMonoid.End J) (g h : G) (l : J → S) :
    semilinearFormAction θ τ (g * h) l = semilinearFormAction θ τ g (semilinearFormAction θ τ h l) := by
  funext w
  simp only [semilinearFormAction, mul_inv_rev, map_mul]
  rfl

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
