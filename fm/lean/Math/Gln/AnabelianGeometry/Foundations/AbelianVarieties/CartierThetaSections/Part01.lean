import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ConstantField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem baseConstantField_closed_of_universal {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hum : IsUniversalDomain p K k Ω) : IsAlgClosedFiniteTrdeg (k0 K k Ω) := by
  have hh := PadicSections.G.BaseAlgebraicClosureImage.k0_cl (K := K) (k := k) (Ω := Ω) hum.2.1.isAlgebraic hum.2.1.isAlgClosed
  refine ⟨hh.1, ?_⟩
  change Algebra.trdeg K (IsScalarTower.toAlgHom K k Ω).fieldRange < Cardinal.aleph0
  rw [hh.2]; exact Cardinal.aleph0_pos

theorem cartierCoeff_unique (hC : TensorSubspaceThirdProperty) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hum : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (hS : S.IsAdmissible₂ k p)
    {γ γ₁ γ₂ : S.X → Ω} (hE : S.IsEquivariantFamily₃ (k0 K k Ω) γ) (h1 : S.C p (k0 K k Ω) γ γ₁)
    (h2 : S.C p (k0 K k Ω) γ γ₂) : γ₁ = γ₂ := by
  have : CharP K p := hum.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : Fact p.Prime := ⟨hp⟩
  funext x
  have key := hC p K k Ω hp hum h T hT C₁ C₂ S hS (k0 K k Ω) (baseConstantField_closed_of_universal hum) hS.2.2.2.2.2.1 0
    (AddSubgroup.zero_mem _) 2 ![γ, γ] ![γ₁, γ₂] ![1, -1] 0 x
    (fun i => by fin_cases i <;> exact hE)
    (fun i => by fin_cases i; exacts [h1, h2])
    (fun i => by fin_cases i; exacts [(k0 K k Ω).one_mem, (k0 K k Ω).neg_mem (k0 K k Ω).one_mem])
    (IntermediateField.zero_mem _)
    (by simp [Fin.sum_univ_two, zero_pow hp.ne_zero]; rw [neg_one_pow_char]; ring)
  simp [Fin.sum_univ_two] at key
  linear_combination key

end PadicSections.G.Mv
