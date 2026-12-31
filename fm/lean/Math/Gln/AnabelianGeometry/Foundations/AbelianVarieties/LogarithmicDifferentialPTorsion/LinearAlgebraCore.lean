import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem eq_zero_of_linear_extension_vanishes_on_span {Ω : Type} [Field Ω] (M₀ : Subfield Ω) (A : Submodule M₀ Ω)
    (Λ : A →ₗ[M₀] Ω) (υ : Ω) (S : Set Ω) (L₁ : Set Ω) (l : Ω → Ω)
    (hext : ∀ c ∈ L₁, ∃ h : c ∈ A, Λ ⟨c, h⟩ = l c)
    (hυ : υ ≠ 0) (hvan : ∀ s ∈ S, ∃ h : s * υ ∈ A, Λ ⟨s * υ, h⟩ = 0)
    (hspan : ∀ c ∈ L₁, c / υ ∈ Submodule.span M₀ S) :
    ∀ c ∈ L₁, l c = 0 := by
  have key : ∀ x ∈ Submodule.span M₀ S, ∃ h : x * υ ∈ A, Λ ⟨x * υ, h⟩ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem s hs => exact hvan s hs
    | zero => exact ⟨by simpa using A.zero_mem, by
        have : (⟨0 * υ, by simpa using A.zero_mem⟩ : A) = 0 := by ext; simp
        rw [this, map_zero]⟩
    | add x y _ _ hx hy =>
        obtain ⟨h1, e1⟩ := hx
        obtain ⟨h2, e2⟩ := hy
        have h3 : (x + y) * υ ∈ A := by rw [add_mul]; exact A.add_mem h1 h2
        refine ⟨h3, ?_⟩
        have : (⟨(x + y) * υ, h3⟩ : A) = ⟨x * υ, h1⟩ + ⟨y * υ, h2⟩ := by ext; simp [add_mul]
        rw [this, map_add, e1, e2, add_zero]
    | smul μ x _ hx =>
        obtain ⟨h1, e1⟩ := hx
        have h3 : (μ • x) * υ ∈ A := by
          have : (μ • x) * υ = μ • (x * υ) := by rw [smul_mul_assoc]
          rw [this]; exact A.smul_mem μ h1
        refine ⟨h3, ?_⟩
        have : (⟨(μ • x) * υ, h3⟩ : A) = μ • ⟨x * υ, h1⟩ := by ext; simp [smul_mul_assoc]
        rw [this, map_smul, e1, smul_zero]
  intro c hc
  obtain ⟨h, e⟩ := hext c hc
  obtain ⟨h', e'⟩ := key (c / υ) (hspan c hc)
  have : (⟨c / υ * υ, h'⟩ : A) = ⟨c, h⟩ := by ext; simp [div_mul_cancel₀ c hυ]
  rw [this] at e'
  rw [← e, e']

end PadicSections.G.Mv
