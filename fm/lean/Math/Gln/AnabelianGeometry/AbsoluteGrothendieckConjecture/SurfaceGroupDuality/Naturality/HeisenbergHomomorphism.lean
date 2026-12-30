import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Naturality.FreeGroupLift

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
noncomputable section

def heisenbergHomOfCocycles {V R : Type} [Group V] [CommRing R] (ψ : V →* Rˣ) (φ φ' z : V → R)
    (h1 : ∀ v w : V, φ (v * w) = φ v + ψ v * φ w)
    (h2 : ∀ v w : V, φ' (v * w) = φ' v + (ψ⁻¹ v : Rˣ) * φ' w)
    (hz : ∀ v w : V, z (v * w) = z v + z w + φ' v * ψ v * φ w) : V →* TwistedHeisenbergMatrix R :=
  MonoidHom.mk' (fun v : V => (⟨ψ v, φ v, φ' v, z v⟩ : TwistedHeisenbergMatrix R)) (fun v w => by
    apply TwistedHeisenbergMatrix.ext <;> simp [TwistedHeisenbergMatrix.mul_def, h1, h2, hz])

theorem heisenbergHomOfCocycles_apply {V R : Type} [Group V] [CommRing R] (ψ : V →* Rˣ) (φ φ' z : V → R)
    (h1 : ∀ v w : V, φ (v * w) = φ v + ψ v * φ w)
    (h2 : ∀ v w : V, φ' (v * w) = φ' v + (ψ⁻¹ v : Rˣ) * φ' w)
    (hz : ∀ v w : V, z (v * w) = z v + z w + φ' v * ψ v * φ w) (v : V) :
    heisenbergHomOfCocycles ψ φ φ' z h1 h2 hz v = ⟨ψ v, φ v, φ' v, z v⟩ := rfl

theorem cusp_cup_term_conj_invariant {V R : Type} [Group V] [CommRing R] (ψ : V →* Rˣ) (φ φ' z : V → R)
    (h1 : ∀ v w : V, φ (v * w) = φ v + ψ v * φ w)
    (h2 : ∀ v w : V, φ' (v * w) = φ' v + (ψ⁻¹ v : Rˣ) * φ' w)
    (hz : ∀ v w : V, z (v * w) = z v + z w + φ' v * ψ v * φ w) (t y : V) (m : R)
    (hf : ((((ψ y)⁻¹ : Rˣ) : R) - 1) * m = φ' y) :
    ((((ψ (t * y * t⁻¹))⁻¹ : Rˣ) : R) - 1) * ((((ψ t)⁻¹ : Rˣ) : R) * m - φ' t) = φ' (t * y * t⁻¹) ∧
      ((((ψ t)⁻¹ : Rˣ) : R) * m - φ' t) * φ (t * y * t⁻¹) + z (t * y * t⁻¹) = m * φ y + z y := by
  set Mh := heisenbergHomOfCocycles ψ φ φ' z h1 h2 hz
  have e : Mh (t * y * t⁻¹) = Mh t * Mh y * (Mh t)⁻¹ := by rw [map_mul, map_mul, map_inv]
  have hb := congrArg TwistedHeisenbergMatrix.b e
  have ha := congrArg TwistedHeisenbergMatrix.a e
  have hzz := congrArg TwistedHeisenbergMatrix.z e
  have hu : ψ (t * y * t⁻¹) = ψ y := by simp [mul_inv_cancel_comm]
  simp only [Mh, heisenbergHomOfCocycles_apply, TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.inv_def, mul_inv_rev, Units.val_mul] at hb ha hzz
  have hU : (((ψ t)⁻¹ : Rˣ) : R) * (ψ t : R) = 1 := Units.inv_mul _
  have hv : (((ψ y)⁻¹ : Rˣ) : R) * (ψ y : R) = 1 := Units.inv_mul _
  rw [hb, ha, hzz, hu]
  constructor
  · linear_combination (((ψ t)⁻¹ : Rˣ) : R) * hf + (((ψ y)⁻¹ : Rˣ) : R) * φ' t * hU
  · linear_combination (m * φ y - (((ψ t)⁻¹ : Rˣ) : R) * m * φ t * (ψ y : R) * (((ψ y)⁻¹ : Rˣ) : R)) * hU +
      (-((((ψ t)⁻¹ : Rˣ) : R) * m * φ t)) * hv +
      ((((ψ t)⁻¹ : Rˣ) : R) ^ 2 * (ψ t : R) * (ψ y : R) * φ t) * hf
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
