import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.PowerIndependence

noncomputable section

namespace PadicSections
namespace H

open B V

variable {E FE : Type} [Field E] [Field FE] [Algebra E FE]

theorem succ_mul_card_le_one_add_deg (hF : IsFunField E FE) (hP : PlacesDiscretePosDegree E FE) {x : FE}
    (hx : Transcendental E x) {P C : HDiv E FE} (hP0 : 0 ≤ P) (hC0 : 0 ≤ C) (hxP : InL P x)
    {ι : Type} [Fintype ι] {u : ι → FE}
    (hu : LinearIndependent (IntermediateField.adjoin E ({x} : Set FE)) u)
    (huC : ∀ i, InL C (u i)) (l : ℕ) :
    ((l + 1 : ℤ) * Fintype.card ι) ≤ 1 + l * HDiv.deg P + HDiv.deg C := by
  set K := IntermediateField.adjoin E ({x} : Set FE) with hK
  have hxK : x ∈ K := IntermediateField.mem_adjoin_simple_self E x
  let b : Fin (l + 1) → K := fun j => ⟨x, hxK⟩ ^ (j : ℕ)
  have hb : LinearIndependent E b := by
    apply LinearIndependent.of_comp (K.val.toLinearMap)
    exact linearIndependent_pow_of_transcendental₂ hx l
  have hbu := linearIndependent_smul hb hu
  set D := (l • P + C : HDiv E FE) with hD
  have hmem : ∀ p : Fin (l + 1) × ι, b p.1 • u p.2 ∈ PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D := by
    intro p
    have e : b p.1 • u p.2 = x ^ (p.1 : ℕ) * u p.2 := by
      simp [b, Algebra.smul_def]
    rw [e]
    have h1 := CPMove_mul_mem (pow_mem_riemannRochSpace_nsmul hxP (p.1 : ℕ)) (huC p.2)
    refine PadicSections.K.RiemannRochSubspace₂.riemannRochSubspace_mono ?_ h1
    refine Finsupp.le_def.2 fun V => ?_
    simp only [hD, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    have hj : ((p.1 : ℕ) : ℤ) ≤ (l : ℤ) := by have := p.1.2; omega
    have := mul_le_mul_of_nonneg_right hj (hP0 V)
    linarith
  let v : Fin (l + 1) × ι → PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D := fun p => ⟨b p.1 • u p.2, hmem p⟩
  have hv : LinearIndependent E v := by
    apply LinearIndependent.of_comp (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D).subtype
    exact hbu
  have := finiteDimensional_riemannRochSpace hF hP D
  have h1 := hv.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin] at h1
  have h0D : (0 : HDiv E FE) ≤ D := by
    have : (0 : HDiv E FE) ≤ l • P := by
      refine Finsupp.le_def.2 fun V => ?_
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]
      exact mul_nonneg (by positivity) (hP0 V)
    exact add_nonneg this hC0
  have h2 := (finrank_le_add_deg_sub_deg hP h0D (finiteDimensional_riemannRochSpace hF hP 0)).2
  rw [finrank_riemannRochSpace_zero hF hP, CPMove_deg_zero, hD, CPMove_deg_add, divisor_deg_nsmul₄] at h2
  have h1' : (((l + 1) * Fintype.card ι : ℕ) : ℤ) ≤ (Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D) : ℤ) := by
    exact_mod_cast h1
  push_cast at h1' h2
  linarith

end H
end PadicSections
