import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Naturality.FreeGroupLift

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
noncomputable section

theorem rel_z {V R : Type} [Group V] [CommRing R] {g n : ℕ} (ψ : V →* Rˣ) (φ φ' z : V → R)
    (h1 : ∀ v w : V, φ (v * w) = φ v + ψ v * φ w)
    (h2 : ∀ v w : V, φ' (v * w) = φ' v + (ψ⁻¹ v : Rˣ) * φ' w)
    (κ : V → V → R) (hκ : κ 1 1 = 0)
    (hz : ∀ v w : V, z (v * w) = z v + z w + φ' v * ψ v * φ w + κ v w)
    (S : Gen g n → V) (hS : surfaceRelator₄ S = 1) (Y2 : FreeGroup (Gen g n) → R)
    (hY2 : ∀ v w : FreeGroup (Gen g n),
      Y2 (v * w) = Y2 v + Y2 w + κ (FreeGroup.lift S v) (FreeGroup.lift S w)) :
    -((ev (ψ ∘ S) (φ ∘ S) (φ' ∘ S)).z + Y2 (surfaceRelator₄ fun j : Gen g n => FreeGroup.of j)) =
      ∑ c : Fin n, (z (S (gx c)) - Y2 (FreeGroup.of (gx c))) := by
  have hz1 : z 1 = 0 := by
    have h := hz 1 1
    rw [mul_one, crossedHom_map_one_eq_zero ψ φ h1, hκ] at h
    linear_combination -h
  have key := sub_freeGroup_surfaceRelator_eq_sum_cusps (fun w => z (FreeGroup.lift S w))
    (fun w => (FreeGroup.lift (fun j => (⟨ψ (S j), φ (S j), φ' (S j), 0⟩ : TwistedHeisenbergMatrix R)) w).z + Y2 w)
    (fun v w => φ' (FreeGroup.lift S v) * ψ (FreeGroup.lift S v) * φ (FreeGroup.lift S w) +
      κ (FreeGroup.lift S v) (FreeGroup.lift S w))
    (fun v w => by simp only [map_mul]; rw [hz]; ring)
    (fun v w => by
      rw [map_mul, TwistedHeisenbergMatrix.mul_def, hY2]
      simp only
      have hv := freeGroup_lift_heisenberg_entries ψ φ φ' h1 h2 S (fun _ => (0 : R)) v
      have hw := freeGroup_lift_heisenberg_entries ψ φ φ' h1 h2 S (fun _ => (0 : R)) w
      beta_reduce at hv hw
      rw [hv.1, hv.2.2, hw.2.1]
      ring)
  have e1 : FreeGroup.lift S (surfaceRelator₄ fun j : Gen g n => FreeGroup.of j) = 1 := by
    rw [map_surfaceRelator₅]
    simpa [Function.comp_def] using hS
  have e2 : FreeGroup.lift (fun j => (⟨ψ (S j), φ (S j), φ' (S j), 0⟩ : TwistedHeisenbergMatrix R))
      (surfaceRelator₄ fun j : Gen g n => FreeGroup.of j) = ev (ψ ∘ S) (φ ∘ S) (φ' ∘ S) := by
    rw [map_surfaceRelator₅]
    simp only [Function.comp_def, FreeGroup.lift_apply_of]
    rfl
  beta_reduce at key
  rw [e1, hz1, e2] at key
  simp only [FreeGroup.lift_apply_of, zero_add, zero_sub] at key
  exact key

theorem cup_relativeCochain_eq_sum_cusps {V R : Type} [Group V] [CommRing R] {g n : ℕ} (ψ : V →* Rˣ) (φ φ' z : V → R)
    (h1 : ∀ v w : V, φ (v * w) = φ v + ψ v * φ w)
    (h2 : ∀ v w : V, φ' (v * w) = φ' v + (ψ⁻¹ v : Rˣ) * φ' w)
    (hz : ∀ v w : V, z (v * w) = z v + z w + φ' v * ψ v * φ w)
    (S : Gen g n → V) (hS : surfaceRelator₄ S = 1) (mm : Fin n → R)
    (hJ : UnderlyingCochain (ψ ∘ S) (relativeCochain S φ' mm) = φ' ∘ S) :
    cup (ψ ∘ S) (φ ∘ S) (relativeCochain S φ' mm) = ∑ c : Fin n, (mm c * φ (S (gx c)) + z (S (gx c))) := by
  have h := rel_z ψ φ φ' z h1 h2 (fun _ _ => 0) rfl (fun v w => by rw [hz, add_zero]) S hS
    (fun _ => 0) (fun _ _ => by ring)
  simp only [add_zero, sub_zero] at h
  rw [cup, hJ, Finset.sum_add_distrib, ← h]
  simp [relativeCochain]
  ring
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
