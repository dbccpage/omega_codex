import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorBasis.DimensionCount

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace SectionGaloisAction

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω}

theorem sec_sigma (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {n : ℕ} {A' : T.M}
    (hn : 2 ≤ n) (hA' : T.IsFixedOverSubfield (k0 K k Ω) A') {a₀ a : T.M} {σ : Ω ≃ₐ[K] Ω}
    (hσ : ∀ z ∈ k0 K k Ω, σ z = z) (hσa : σ • a₀ - a ∈ T.Λ) :
    ∃ κ : Ω, ∀ F ∈ T.Sec (k0 K k Ω) n A', σ (F a₀) = κ * F a := by
  have hk : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  obtain ⟨B, hB, hsum, hne⟩ := (Products₂.s0a p K k Ω hp hU h T hT _ hk).2.2.2 n A' {a₀, a} hn hA'
  have hF' : T.ThetaTranslateProduct B ∈ T.Sec (k0 K k Ω) n A' := hsum ▸ (Products₂.s0a p K k Ω hp hU h T hT _ hk).1 n B hn hB
  have n0 : T.ThetaTranslateProduct B a₀ ≠ 0 := hne a₀ (by simp)
  have n1 : T.ThetaTranslateProduct B a ≠ 0 := hne a (by simp)
  refine ⟨σ (T.ThetaTranslateProduct B a₀) / T.ThetaTranslateProduct B a, fun F hF => ?_⟩
  have hR := (Products₂.s0b p K k Ω hp hU h T hT _ hk n A' F hn hA' hF).2.2.2 _ hF'
  have r1 := (hR.1 a₀ n0).2.2 σ hσ
  have r2 := (hR.1 a n1).2.1 _ hσa
  rw [add_sub_cancel] at r2
  simp only [Pi.div_apply] at r1 r2
  rw [r2, map_div₀] at r1
  have s0 : σ (T.ThetaTranslateProduct B a₀) ≠ 0 := (map_ne_zero σ).2 n0
  rw [div_eq_div_iff n1 s0] at r1
  rw [div_mul_eq_mul_div, eq_div_iff n1]
  linear_combination (-1 : Ω) * r1

theorem sec_F (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {n : ℕ} (hn : 2 ≤ n)
    {A b₁ b₂ x₁ x₂ : T.M} (hA : T.IsFixedOverSubfield (k0 K k Ω) A) (hb₁ : T.IsFixedOverSubfield (k0 K k Ω) b₁)
    (hb₂ : T.IsFixedOverSubfield (k0 K k Ω) b₂) (hx₁ : T.IsFixedOverSubfield (k0 K k Ω) x₁) (hx₂ : T.IsFixedOverSubfield (k0 K k Ω) x₂)
    {f : T.M → Ω} (hf : f ∈ T.Sec (k0 K k Ω) n (A - b₁ - b₂)) :
    (fun X => f X * T.ϑ (X + x₁ + b₁) * T.ϑ (X + x₂ + b₂)) ∈ T.Sec (k0 K k Ω) (n + 2) (A + x₁ + x₂) := by
  have hk : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hS := Products₂.s0a p K k Ω hp hU h T hT _ hk
  have fsub : ∀ {u v : T.M}, T.IsFixedOverSubfield (k0 K k Ω) u → T.IsFixedOverSubfield (k0 K k Ω) v → T.IsFixedOverSubfield (k0 K k Ω) (u - v) :=
    fun hu hv σ hσ => by rw [smul_sub, hu σ hσ, hv σ hσ]
  have hA0 : T.IsFixedOverSubfield (k0 K k Ω) (A - b₁ - b₂) := fsub (fsub hA hb₁) hb₂
  have h1 := hS.2.2.1 n _ (x₁ + b₁) f hn hA0 (GenericFixedTheta.fixedPoint_add hx₁ hb₁) hf
  have hA1 : T.IsFixedOverSubfield (k0 K k Ω) (A - b₁ - b₂ + (x₁ + b₁)) := GenericFixedTheta.fixedPoint_add hA0 (GenericFixedTheta.fixedPoint_add hx₁ hb₁)
  have h2 := hS.2.2.1 (n + 1) _ (x₂ + b₂) _ (by omega) hA1 (GenericFixedTheta.fixedPoint_add hx₂ hb₂) h1
  have e1 : A - b₁ - b₂ + (x₁ + b₁) + (x₂ + b₂) = A + x₁ + x₂ := by abel
  rw [e1] at h2
  convert h2 using 2 with X
  simp only [add_assoc]

end SectionGaloisAction

end PadicSections.G.Mv
