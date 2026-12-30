import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Duality.FormAndCone
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
noncomputable section

theorem surfaceRelator₄_comm {G : Type} [CommGroup G] {g n : ℕ} (S : Gen g n → G) :
    surfaceRelator₄ S = ∏ c : Fin n, S (gx c) := by
  simp [surfaceRelator₄, List.prod_ofFn, mul_inv_cancel_comm]

theorem additive_freeGroup_surfaceRelator_eq_sum_cusps {R : Type} [CommRing R] {g n : ℕ} (E : FreeGroup (Gen g n) → R)
    (hE : ∀ v w : FreeGroup (Gen g n), E (v * w) = E v + E w) :
    E (surfaceRelator₄ fun j : Gen g n => FreeGroup.of j) = ∑ c : Fin n, E (FreeGroup.of (gx c)) := by
  let h : FreeGroup (Gen g n) →* Multiplicative R :=
    MonoidHom.mk' (fun w => Multiplicative.ofAdd (E w)) (fun v w => by rw [hE]; rfl)
  have e1 := map_surfaceRelator₅ h (fun j : Gen g n => FreeGroup.of j)
  rw [surfaceRelator₄_comm] at e1
  have e2 := congrArg Multiplicative.toAdd e1
  rw [toAdd_prod] at e2
  simpa [h] using e2

theorem sub_freeGroup_surfaceRelator_eq_sum_cusps {R : Type} [CommRing R] {g n : ℕ} (F Y : FreeGroup (Gen g n) → R)
    (K : FreeGroup (Gen g n) → FreeGroup (Gen g n) → R)
    (hF : ∀ v w : FreeGroup (Gen g n), F (v * w) = F v + F w + K v w)
    (hY : ∀ v w : FreeGroup (Gen g n), Y (v * w) = Y v + Y w + K v w) :
    F (surfaceRelator₄ fun j : Gen g n => FreeGroup.of j) - Y (surfaceRelator₄ fun j : Gen g n => FreeGroup.of j) =
      ∑ c : Fin n, (F (FreeGroup.of (gx c)) - Y (FreeGroup.of (gx c))) :=
  additive_freeGroup_surfaceRelator_eq_sum_cusps (fun w => F w - Y w) fun v w => by rw [hF, hY]; ring

theorem crossedHom_map_one_eq_zero {V R : Type} [Group V] [CommRing R] (ψ : V →* Rˣ) (φ : V → R)
    (h1 : ∀ v w : V, φ (v * w) = φ v + ψ v * φ w) : φ 1 = 0 := by
  have h := h1 1 1
  simp only [mul_one, map_one, Units.val_one, one_mul] at h
  linear_combination -h

theorem crossedHom_map_inv {V R : Type} [Group V] [CommRing R] (ψ : V →* Rˣ) (φ : V → R)
    (h1 : ∀ v w : V, φ (v * w) = φ v + ψ v * φ w) (v : V) :
    φ v⁻¹ = -(((ψ v)⁻¹ : Rˣ) * φ v) := by
  have h := h1 v⁻¹ v
  rw [inv_mul_cancel, crossedHom_map_one_eq_zero ψ φ h1, map_inv] at h
  linear_combination -h

theorem freeGroup_lift_heisenberg_entries {V R X : Type} [Group V] [CommRing R] (ψ : V →* Rˣ) (φ φ' : V → R)
    (h1 : ∀ v w : V, φ (v * w) = φ v + ψ v * φ w)
    (h2 : ∀ v w : V, φ' (v * w) = φ' v + (ψ⁻¹ v : Rˣ) * φ' w)
    (S : X → V) (ζ : X → R) (w : FreeGroup X) :
    (FreeGroup.lift (fun j : X => (⟨ψ (S j), φ (S j), φ' (S j), ζ j⟩ : TwistedHeisenbergMatrix R)) w).u =
        ψ (FreeGroup.lift S w) ∧
      (FreeGroup.lift (fun j : X => (⟨ψ (S j), φ (S j), φ' (S j), ζ j⟩ : TwistedHeisenbergMatrix R)) w).a =
        φ (FreeGroup.lift S w) ∧
      (FreeGroup.lift (fun j : X => (⟨ψ (S j), φ (S j), φ' (S j), ζ j⟩ : TwistedHeisenbergMatrix R)) w).b =
        φ' (FreeGroup.lift S w) := by
  induction w using CompatibilityTheory.FreeGroup.induction_on with
  | C1 => simp [TwistedHeisenbergMatrix.one_def, crossedHom_map_one_eq_zero ψ φ h1, crossedHom_map_one_eq_zero ψ⁻¹ φ' h2]
  | of x => simp
  | inv_of x _ =>
    simp only [map_inv, FreeGroup.lift_apply_of, TwistedHeisenbergMatrix.inv_def, crossedHom_map_inv ψ φ h1, crossedHom_map_inv ψ⁻¹ φ' h2,
      MonoidHom.inv_apply, inv_inv]
    simp
  | mul x y hx hy =>
    simp only [map_mul, TwistedHeisenbergMatrix.mul_def, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2, h1, h2, MonoidHom.inv_apply]
    simp
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
