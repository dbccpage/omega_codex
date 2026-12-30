import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
theorem words_main : IsobaricSumTheory.Words' := by
  intro hO hS hC K _ _ n
  obtain ⟨hlin, hact⟩ := hC hO hS K n
  intro b hb
  induction hb using Algebra.adjoin_induction with
  | mem d hd =>
    intro η hη
    obtain ⟨D, hD, hd⟩ := hd
    refine ⟨D η, ((hact η hη).1 D hD).1, ?_⟩
    intro φ f hφ hf
    rw [hd f, hf]
    exact ((hact η hη).1 D hD).2 φ hφ
  | algebraMap c =>
    intro η hη
    refine ⟨c • η, (hlin η η c hη hη).2.1, ?_⟩
    intro φ f hφ hf
    rw [((hlin η η c hη hη).2.2 φ hφ).2, ← hf]
    simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ hx hy =>
    intro η hη
    obtain ⟨η₁, h₁, e₁⟩ := hx η hη
    obtain ⟨η₂, h₂, e₂⟩ := hy η hη
    refine ⟨η₁ + η₂, (hlin η₁ η₂ 0 h₁ h₂).1, ?_⟩
    intro φ f hφ hf
    rw [((hlin η₁ η₂ 0 h₁ h₂).2.2 φ hφ).1, ← e₁ φ f hφ hf, ← e₂ φ f hφ hf]
    simp
  | mul x y _ _ hx hy =>
    intro η hη
    obtain ⟨η₂, h₂, e₂⟩ := hy η hη
    obtain ⟨η₁, h₁, e₁⟩ := hx η₂ h₂
    refine ⟨η₁, h₁, ?_⟩
    intro φ f hφ hf
    exact e₁ φ (y f) hφ (e₂ φ f hφ hf)
end IsobaricSumTheory
end
