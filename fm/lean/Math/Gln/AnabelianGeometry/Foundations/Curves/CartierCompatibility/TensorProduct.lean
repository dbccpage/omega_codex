import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part09
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearMaps.TensorProduct

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem tensorDifferentialAuxiliaryA_of_cartierOperator (hCa : CartierOperatorStatement) : TensorDifferentialAuxiliaryA := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C₁ C₂ h1 h2 Δ₁ Δ₂
  have : CharP K p := hU.1
  have : IsAlgClosed Ω := hU.2.2.1
  constructor
  · obtain ⟨-, ⟨hadd1, hmul1, -⟩, -⟩ := hCa p K k Ω hp hU C₁ h1 Δ₁
    obtain ⟨-, ⟨hadd2, hmul2, -⟩, -⟩ := hCa p K k Ω hp hU C₂ h2 Δ₂
    refine PadicSections.G.SemilinearTensorProductMap.ex (Δ₁.CartierOperator p) (Δ₂.CartierOperator p) hadd1 hadd2 (fun r => ?_)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq r hp.pos
    refine ⟨s, fun x => ?_, fun y => ?_⟩
    · rw [Algebra.smul_def, ← hs, map_pow, hmul1, Algebra.smul_def]
    · rw [Algebra.smul_def, ← hs, map_pow, hmul2, Algebra.smul_def]
  · intro σ
    have hl1 := (h1.2.2.2.2.2.2.1 σ).1
    have hl2 := (h2.2.2.2.2.2.2.1 σ).1
    refine PadicSections.G.SemilinearTensorProductMap.ex (C₁.lift σ).σ (C₂.lift σ).σ (map_add _) (map_add _) (fun r => ?_)
    refine ⟨σ r, fun x => ?_, fun y => ?_⟩
    · rw [Algebra.smul_def, map_mul, hl1, Algebra.smul_def]
    · rw [Algebra.smul_def, map_mul, hl2, Algebra.smul_def]

end PadicSections.G.Mv
