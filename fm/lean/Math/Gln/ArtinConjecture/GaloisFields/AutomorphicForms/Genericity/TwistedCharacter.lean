import Gln.ArtinConjecture.GaloisFields.Statements.Whittaker.Shalika
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GenericLocalComponent
open ArtinGalois.F3G
section tw
variable {R : Type} [Field R] {n : ℕ}
def descendingPowerDiagonal (a : R) (ha : a ≠ 0) : GL (Fin n) R :=
  ⟨diagonal fun i => a ^ (n - 1 - i.val), diagonal fun i => (a ^ (n - 1 - i.val))⁻¹,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext i; exact mul_inv_cancel₀ (pow_ne_zero _ ha),
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext i; exact inv_mul_cancel₀ (pow_ne_zero _ ha)⟩
theorem descendingPowerDiagonal_conj_apply (a : R) (ha : a ≠ 0) (u : GL (Fin n) R) (i j : Fin n) :
    (descendingPowerDiagonal a ha * u * (descendingPowerDiagonal a ha)⁻¹).val i j = a ^ (n - 1 - i.val) * u.val i j * (a ^ (n - 1 - j.val))⁻¹ := by
  have : ((descendingPowerDiagonal a ha)⁻¹ : GL (Fin n) R).val = diagonal fun i => (a ^ (n - 1 - i.val))⁻¹ := rfl
  rw [Units.val_mul, Units.val_mul, this]
  simp [descendingPowerDiagonal, mul_diagonal, diagonal_mul]
theorem sum_superdiagonal_descendingPowerDiagonal_conj (a : R) (ha : a ≠ 0) (u : GL (Fin n) R) (h1 : u.val.BlockTriangular id) (h2 : ∀ i, u.val i i = 1) :
    (descendingPowerDiagonal a ha * u * (descendingPowerDiagonal a ha)⁻¹).val.BlockTriangular id ∧ (∀ i, (descendingPowerDiagonal a ha * u * (descendingPowerDiagonal a ha)⁻¹).val i i = 1) ∧
    (∑ i, ∑ j, if i.val + 1 = j.val then (descendingPowerDiagonal a ha * u * (descendingPowerDiagonal a ha)⁻¹).val i j else 0) =
      a * ∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0 := by
  refine ⟨fun i j hij => ?_, fun i => ?_, ?_⟩
  · rw [descendingPowerDiagonal_conj_apply, h1 hij]; simp
  · rw [descendingPowerDiagonal_conj_apply, h2]; simp [pow_ne_zero _ ha]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [descendingPowerDiagonal_conj_apply]
      have hj := j.isLt
      have e : n - 1 - i.val = (n - 1 - j.val) + 1 := by omega
      rw [e, pow_succ]; field_simp
    · simp
end tw
theorem genTwist : GenTwist := by
  rintro x n σ ψ a ha ⟨W, ⟨Λ, b, hΛ, rfl⟩, hW⟩
  set t := descendingPowerDiagonal a ha with et
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hW
  refine ⟨_, ⟨Λ ∘ₗ σ.π t, b, fun u h1 h2 y => ?_, rfl⟩, fun e => hg ?_⟩
  · obtain ⟨k1, k2, k3⟩ := sum_superdiagonal_descendingPowerDiagonal_conj a ha u h1 h2
    have : t * u = (t * u * t⁻¹) * t := by group
    simp only [LinearMap.comp_apply]
    rw [← Module.End.mul_apply, ← map_mul, this, map_mul, Module.End.mul_apply, hΛ _ k1 k2, k3,
      AddChar.mulShift_apply]
  · have := congrFun e (t⁻¹ * g)
    simp only [LinearMap.comp_apply, Pi.zero_apply] at this
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at this
    exact this
end ArtinGaloisProofs.GenericLocalComponent
theorem ArtinGalois.F3G.genTwist_holds : ArtinGalois.F3G.GenTwist := ArtinGaloisProofs.GenericLocalComponent.genTwist
