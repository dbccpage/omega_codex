import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.PlaceRepresentatives
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.InducedRepresentationHypotheses
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift LocalLiftingRing

noncomputable section
namespace ArtinGaloisProofs.B3pre1

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

omit [Fact p.Prime] in
theorem omega_inv (x : AbsGaloisRat) : d2.ω x⁻¹ = d2.ω x := by
  unfold I2.ω quad
  have : x⁻¹ (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ) ↔ x (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ) := by
    constructor
    · intro h; conv_lhs => rw [← h]; exact AlgEquiv.apply_symm_apply x _
    · intro h; conv_lhs => rw [← h]; exact AlgEquiv.symm_apply_apply x _
  by_cases h : x (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ)
  · rw [if_pos (this.2 h), if_pos h]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

theorem omega_sq (x : AbsGaloisRat) : (d2.ω x : ZMod p) * (d2.ω x : ZMod p) = 1 := by
  unfold I2.ω quad
  split_ifs <;> simp

theorem omega_ne (x : AbsGaloisRat) : (d2.ω x : ZMod p) ≠ 0 := fun h => by
  have : (d2.ω x : ZMod p) * (d2.ω x : ZMod p) = 1 := omega_sq x
  rw [h, zero_mul] at this
  exact zero_ne_one this

variable (d6 : I6 d5)

theorem c_one : d6.c 1 = 0 := by
  have h := d6.cocyc 1 (one_mem _) 1 (one_mem _)
  have w1 : d2.ω 1 = 1 := if_pos rfl
  rw [mul_one, w1, Int.cast_one, one_mul] at h
  exact left_eq_add.1 h

theorem c_inv_mul {x y : AbsGaloisRat} (hx : x ∈ Gal d2.kp) (hy : y ∈ Gal d2.kp) :
    d6.c (x⁻¹ * y) = (d2.ω x : ZMod p) * (d6.c y - d6.c x) := by
  have h1 := d6.cocyc x⁻¹ (inv_mem hx) y hy
  have h2 := d6.cocyc x⁻¹ (inv_mem hx) x hx
  rw [inv_mul_cancel, c_one d6, omega_inv] at h2
  rw [h1, omega_inv]
  linear_combination -h2

theorem mem_gal_iff_cocycle_eq_zero {x : AbsGaloisRat} (hx : x ∈ Gal d2.kp) : x ∈ Gal d6.M ↔ d6.c x = 0 :=
  ⟨fun h => ((d6.hM x).1 h).2, fun h => (d6.hM x).2 ⟨hx, h⟩⟩

end data
end ArtinGaloisProofs.B3pre1
