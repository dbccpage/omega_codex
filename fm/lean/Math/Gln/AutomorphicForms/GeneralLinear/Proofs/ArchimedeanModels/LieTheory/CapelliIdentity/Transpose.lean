import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliIdentity

namespace GeneralLinearForms.Proofs₂.CapelliIdentityTranspose
open GeneralLinearForms.ArchimedeanModels

theorem main : WeylRelationsUnderConjugation := by
  intro R _ n x d m hW hm
  obtain ⟨hx, hd, hc⟩ := hW
  have hi : ∀ i j, (↑m⁻¹ : R) * x i j = x i j * ↑m⁻¹ := fun i j =>
    (Commute.units_inv_left (show Commute (m : R) (x i j) from hm i j)).eq
  have h1 : (m : R) * ↑m⁻¹ = 1 := m.mul_inv
  have h2 : (↑m⁻¹ : R) * m = 1 := m.inv_mul
  refine ⟨⟨hx, fun i j k l => ?_, fun i j k l => ?_⟩, fun a b => ?_⟩
  · calc (↑m⁻¹ : R) * d i j * m * (↑m⁻¹ * d k l * m) = ↑m⁻¹ * d i j * (m * ↑m⁻¹) * d k l * m := by noncomm_ring
      _ = ↑m⁻¹ * (d i j * d k l) * m := by rw [h1]; noncomm_ring
      _ = ↑m⁻¹ * (d k l * d i j) * m := by rw [hd]
      _ = ↑m⁻¹ * d k l * (m * ↑m⁻¹) * d i j * m := by rw [h1]; noncomm_ring
      _ = ↑m⁻¹ * d k l * m * (↑m⁻¹ * d i j * m) := by noncomm_ring
  · calc (↑m⁻¹ : R) * d i j * m * x k l - x k l * (↑m⁻¹ * d i j * m)
        = ↑m⁻¹ * d i j * (m * x k l) - (x k l * ↑m⁻¹) * d i j * m := by noncomm_ring
      _ = ↑m⁻¹ * d i j * (x k l * m) - (↑m⁻¹ * x k l) * d i j * m := by rw [hm, hi]
      _ = ↑m⁻¹ * (d i j * x k l - x k l * d i j) * m := by noncomm_ring
      _ = if i = k ∧ j = l then 1 else 0 := by
        rw [hc]; split_ifs
        · rw [mul_one, h2]
        · simp
  · unfold PolarisationOperator
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc x k a * (↑m⁻¹ * d k b * m) = (x k a * ↑m⁻¹) * d k b * m := by noncomm_ring
      _ = (↑m⁻¹ * x k a) * d k b * m := by rw [hi]
      _ = ↑m⁻¹ * (x k a * d k b) * m := by noncomm_ring

end GeneralLinearForms.Proofs₂.CapelliIdentityTranspose
