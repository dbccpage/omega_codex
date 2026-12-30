import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IsometricExtension.IsometricSubrings

namespace AbsoluteGrothendieck.WittFrames.IsometricExtension
noncomputable section
open Polynomial

variable {E₁ K : Type} [NormedField E₁] [NormedField K]

theorem alg_cl (hU : Uniqueness₂) [IsUltrametricDist E₁] [CompleteSpace E₁] [IsAlgClosed E₁]
    [IsUltrametricDist K] [IsAlgClosed K] {M : Subring (E₁ × K)} (hM : IsIsometricSubring M)
    (hmax : ∀ H : Subring (E₁ × K), IsIsometricSubring H → M ≤ H → H ≤ M) (D : Subfield E₁)
    (hD : ∀ x : E₁, x ∈ D ↔ ∃ y : K, (x, y) ∈ M) (hcl : IsClosed (D : Set E₁)) :
    IsAlgClosed D := by
  have : CompleteSpace D := completeSpace_coe_iff_isComplete.2 hcl.isComplete
  let ψ : D →+* K := isometricSubfieldHom hM D (fun x hx => (hD x).1 hx)
  letI : Algebra D K := ψ.toAlgebra
  let L := algebraicClosure D E₁
  have : Module.IsTorsionFree D L := by
    set_option synthInstance.maxHeartbeats 400000 in infer_instance
  have : Module.IsTorsionFree D K := by
    set_option synthInstance.maxHeartbeats 400000 in infer_instance
  let b : L →ₐ[D] K := IsAlgClosed.lift
  have hb : ∀ z : L, ‖(z : E₁)‖ = ‖b z‖ := by
    intro z
    refine hU D L E₁ K (L.val : L →+* E₁) (b : L →+* K) (fun x => rfl) (fun x => ?_) z
    show ‖b (algebraMap D L x)‖ = ‖x‖
    rw [b.commutes]
    exact fn_norm hM ((hD x).1 x.2)
  let H' : Subring (E₁ × K) := ((L.val : L →+* E₁).prod (b : L →+* K)).range
  have hiso : IsIsometricSubring H' := by
    rintro _ ⟨z, rfl⟩; exact hb z
  have hle : M ≤ H' := by
    intro p hp
    have hx : p.1 ∈ D := (hD _).2 ⟨p.2, hp⟩
    refine ⟨algebraMap D L ⟨p.1, hx⟩, Prod.ext rfl ?_⟩
    show b (algebraMap D L ⟨p.1, hx⟩) = p.2
    rw [b.commutes]
    exact fn_eq hM hp
  have hL : ∀ z : L, (z : E₁) ∈ D := fun z => (hD _).2 ⟨b z, hmax H' hiso hle ⟨z, rfl⟩⟩
  refine IsAlgClosed.of_exists_root _ fun p _ hirr => ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero E₁ p (degree_pos_of_irreducible hirr).ne'
  have hxL : x ∈ L := mem_algebraicClosure_iff.2 ⟨p, hirr.ne_zero, hx⟩
  have hxD : x ∈ D := hL ⟨x, hxL⟩
  refine ⟨⟨x, hxD⟩, ?_⟩
  have := aeval_algebraMap_apply_eq_algebraMap_eval (A := E₁) (⟨x, hxD⟩ : D) p
  rw [show algebraMap D E₁ ⟨x, hxD⟩ = x from rfl, hx] at this
  exact (map_eq_zero_iff _ (algebraMap D E₁).injective).1 this.symm

end
end AbsoluteGrothendieck.WittFrames.IsometricExtension
