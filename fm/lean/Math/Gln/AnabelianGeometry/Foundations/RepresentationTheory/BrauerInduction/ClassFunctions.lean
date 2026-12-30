import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Statements

namespace PadicSections
namespace G
namespace GreenBrauerCharacters
namespace BrauerInductionSpan

theorem induced_span_zero_mem : InducedSpanContainsZero := by
  intro G _ _
  refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, ?_⟩
  intro g; simp

theorem induced_span_smul_mem : InducedSpanIntegralSmulClosed := by
  intro G _ _ c f hc hf
  obtain ⟨n, a, E, φ, ha, hE, hφ, hs⟩ := hf
  refine ⟨n, fun i => c * a i, E, φ, fun i => hc.mul (ha i), hE, hφ, ?_⟩
  intro g; show c * f g = _; rw [hs g, Finset.mul_sum]; simp only [mul_assoc]

theorem induced_span_add_mem : InducedSpanAddClosed := by
  intro G _ _ f h hf hh
  obtain ⟨n, a, E, φ, ha, hE, hφ, hs⟩ := hf
  obtain ⟨m, b, F, ψ, hb, hF, hψ, ht⟩ := hh
  let T₁ : Fin n → (Σ K : Subgroup G, (K → ℂ)) := fun i => ⟨E i, φ i⟩
  let T₂ : Fin m → (Σ K : Subgroup G, (K → ℂ)) := fun i => ⟨F i, ψ i⟩
  let T := Fin.append T₁ T₂
  let c := Fin.append a b
  refine ⟨n + m, c, fun i => (T i).1, fun i => (T i).2, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [c, Fin.append_left]; exact ha j
    · simp only [c, Fin.append_right]; exact hb j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · beta_reduce; rw [show T (Fin.castAdd m j) = T₁ j from Fin.append_left _ _ _]; exact hE j
    · beta_reduce; rw [show T (Fin.natAdd n j) = T₂ j from Fin.append_right _ _ _]; exact hF j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · beta_reduce; rw [show T (Fin.castAdd m j) = T₁ j from Fin.append_left _ _ _]; exact hφ j
    · beta_reduce; rw [show T (Fin.natAdd n j) = T₂ j from Fin.append_right _ _ _]; exact hψ j
  · intro g
    rw [Fin.sum_univ_add]
    show f g + h g = _
    rw [hs g, ht g]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      beta_reduce; rw [show T (Fin.castAdd m j) = T₁ j from Fin.append_left _ _ _,
        show c (Fin.castAdd m j) = a j from Fin.append_left _ _ _]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      beta_reduce; rw [show T (Fin.natAdd n j) = T₂ j from Fin.append_right _ _ _,
        show c (Fin.natAdd n j) = b j from Fin.append_right _ _ _]

private theorem brClass_key {G : Type} [Group G] (H : Subgroup G) (φ : H → ℂ) (u v : G)
    (h : u = v) : (by classical exact if hu : u ∈ H then φ ⟨u, hu⟩ else (0 : ℂ)) =
      (by classical exact if hv : v ∈ H then φ ⟨v, hv⟩ else (0 : ℂ)) := by
  subst h; rfl

theorem inducedClassFunction_conj {G : Type} [Group G] [Finite G] (H : Subgroup G) (φ : H → ℂ) (x g : G) :
    inducedClassFunction₂ H φ (x * g * x⁻¹) = inducedClassFunction₂ H φ g := by
  simp only [inducedClassFunction₂]
  congr 1
  letI : Fintype G := Fintype.ofFinite G
  exact Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _
    (fun y => brClass_key H φ _ _ (by simp only [Equiv.coe_mulLeft]; group))

theorem induced_span_class_function : PClass := by
  intro G _ _ f hf x g
  obtain ⟨n, a, E, φ, ha, hE, hφ, hs⟩ := hf
  rw [hs, hs]
  simp only [inducedClassFunction_conj]

end BrauerInductionSpan
end GreenBrauerCharacters
end G
end PadicSections
