import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.PrincipalDegreeZero

noncomputable section

namespace PadicSections
namespace H

open B V

variable {E FE : Type} [Field E] [Field FE] [Algebra E FE]

theorem succ_mul_card_le_finrank (hF : IsFunField E FE) (hP : PlacesDiscretePosDegree E FE) {x : FE}
    (hx : Transcendental E x) {P C : HDiv E FE} (hP0 : 0 ≤ P) (hxP : InL P x)
    {ι : Type} [Fintype ι] {u : ι → FE}
    (hu : LinearIndependent (IntermediateField.adjoin E ({x} : Set FE)) u)
    (huC : ∀ i, InL C (u i)) (l : ℕ) :
    (l + 1) * Fintype.card ι ≤ Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (l • P + C)) := by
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
  rwa [Fintype.card_prod, Fintype.card_fin] at h1

theorem exists_effective_common_pole_bound (hF : IsFunField E FE) (hP : PlacesDiscretePosDegree E FE) (hZ : HasZeroDegreeBound E FE)
    {ι : Type} [Fintype ι] (u : ι → FE) (hu : ∀ i, u i ≠ 0) :
    ∃ C : HDiv E FE, 0 ≤ C ∧ ∀ i, InL C (u i) := by
  classical
  choose D hD using fun i => exists_isDivOf_of_zeroDegreeBound hF hP hZ (hu i)
  refine ⟨∑ i, DivisorPosPart₃ (-D i), Finset.sum_nonneg fun i _ => divisorPosPart₃_nonneg _, ?_⟩
  intro i
  refine PadicSections.K.RiemannRochSubspace₂.riemannRochSubspace_mono ?_ (mem_riemannRochSpace_poleDivisor (hD i))
  exact Finset.single_le_sum (f := fun j => DivisorPosPart₃ (-D j))
    (fun j _ => divisorPosPart₃_nonneg _) (Finset.mem_univ i)

end H
end PadicSections
