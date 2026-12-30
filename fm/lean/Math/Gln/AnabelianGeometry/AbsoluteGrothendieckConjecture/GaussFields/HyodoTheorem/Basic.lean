import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Statement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {CC : Type*} [NontriviallyNormedField CC] {K : Subfield CC}

def galoisCoboundaryZero (x : CC) : isometricAutFixing K → CC := fun σ => σ.1 x - x

def galoisCoboundaryOne (z : isometricAutFixing K → CC) : isometricAutFixing K → isometricAutFixing K → CC :=
  fun σ τ => σ.1 (z τ) - z (σ * τ) + z σ

def galoisCoboundaryTwo (w : isometricAutFixing K → isometricAutFixing K → CC) : isometricAutFixing K → isometricAutFixing K → isometricAutFixing K → CC :=
  fun σ τ ρ => σ.1 (w τ ρ) - w (σ * τ) ρ + w σ (τ * ρ) - w σ τ

theorem isometricAutFixing_mul_apply (σ τ : isometricAutFixing K) (a : CC) : (σ * τ).1 a = σ.1 (τ.1 a) := rfl

theorem galoisCoboundaryOne_d0 (x : CC) (σ τ : isometricAutFixing K) : galoisCoboundaryOne (galoisCoboundaryZero (K := K) x) σ τ = 0 := by
  simp only [galoisCoboundaryOne, galoisCoboundaryZero, isometricAutFixing_mul_apply, map_sub]
  ring

theorem galoisCoboundaryTwo_d1 (z : isometricAutFixing K → CC) (σ τ ρ : isometricAutFixing K) :
    galoisCoboundaryTwo (galoisCoboundaryOne z) σ τ ρ = 0 := by
  simp only [galoisCoboundaryTwo, galoisCoboundaryOne, isometricAutFixing_mul_apply, map_sub, map_add, mul_assoc]
  ring

theorem cob_cocycle {I : Type*} (x' : I → CC) (σ τ : isometricAutFixing K) (i : I) :
    (σ * τ).1 (x' i) - x' i = σ.1 (τ.1 (x' i) - x' i) + (σ.1 (x' i) - x' i) := by
  rw [isometricAutFixing_mul_apply, map_sub]
  ring

theorem galoisCoboundaryOne_eq_zero_iff (z : isometricAutFixing K → CC) (σ τ : isometricAutFixing K) :
    galoisCoboundaryOne z σ τ = 0 ↔ z (σ * τ) = σ.1 (z τ) + z σ := by
  simp only [galoisCoboundaryOne]
  constructor <;> intro h <;> linear_combination -h

theorem isometricAutFixing_norm (σ : isometricAutFixing K) (a : CC) : ‖σ.1 a‖ = ‖a‖ := σ.2.1 a

theorem isometricAutFixing_fix (σ : isometricAutFixing K) {a : CC} (ha : a ∈ K) : σ.1 a = a := σ.2.2 a ha

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
