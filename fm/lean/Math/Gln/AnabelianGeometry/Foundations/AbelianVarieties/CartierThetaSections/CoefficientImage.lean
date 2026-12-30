import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def CartierCoeffImage (p : ℕ) {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (L0 : IntermediateField K Ω)
    (N : Submodule L0 (S.X → Ω)) (hp : p.Prime) [CharP Ω p]
    (hk : ∀ c ∈ L0, ∀ x, c ∈ S.E L0 x) : Submodule L0 (S.X → Ω) where
  carrier := {γ' | ∃ γ ∈ N, S.C p L0 γ γ'}
  zero_mem' := by
    refine ⟨0, N.zero_mem, fun x => ⟨fun _ _ => 0, fun _ _ => (S.E L0 x).zero_mem, ?_, ?_⟩⟩
    · simp [zero_pow hp.ne_zero]
    · simp
  add_mem' := by
    rintro γ₁' γ₂' ⟨γ₁, h₁, c₁⟩ ⟨γ₂, h₂, c₂⟩
    refine ⟨γ₁ + γ₂, N.add_mem h₁ h₂, fun x => ?_⟩
    obtain ⟨a, ha, e, e'⟩ := c₁ x
    obtain ⟨b, hb, f, f'⟩ := c₂ x
    refine ⟨fun i j => a i j + b i j, fun i j => (S.E L0 x).add_mem (ha i j) (hb i j), ?_, ?_⟩
    · haveI := Fact.mk hp
      simp only [Pi.add_apply, e, f, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [add_pow_char]; ring
    · simp [e', f']
  smul_mem' := by
    rintro c γ' ⟨γ, hγ, cc⟩
    refine ⟨c ^ p • γ, N.smul_mem _ hγ, fun x => ?_⟩
    obtain ⟨a, ha, e, e'⟩ := cc x
    refine ⟨fun i j => (c : Ω) * a i j, fun i j => (S.E L0 x).mul_mem (hk c c.2 x) (ha i j), ?_, ?_⟩
    · have : ((c ^ p • γ) x) = (c : Ω) ^ p * γ x := by
        simp [Pi.smul_apply, Algebra.smul_def]
      rw [this, e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · simp [e', Algebra.smul_def]

theorem mem_cartierCoeffImage_iff (p : ℕ) {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (L0 : IntermediateField K Ω)
    (N : Submodule L0 (S.X → Ω)) (hp : p.Prime) [CharP Ω p]
    (hk : ∀ c ∈ L0, ∀ x, c ∈ S.E L0 x) (γ' : S.X → Ω) :
    γ' ∈ CartierCoeffImage p S L0 N hp hk ↔ ∃ γ ∈ N, S.C p L0 γ γ' := Iff.rfl

end A

end PadicSections.G.Mv
