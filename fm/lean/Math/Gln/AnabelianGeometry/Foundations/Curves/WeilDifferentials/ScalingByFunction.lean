import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.MovingDivisorStatement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.EffectiveDivisorsAndClasses
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.RiemannRochUpperBound

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_le_iff_mul_le_sub_divisor {f : K} {E : B.HDiv ka K} (hf : B.IsDivOf ka K f E) {V : B.HPlace ka K} {t : K}
    (ht : B.IsUnif V t) (a : K) (D : B.HDiv ka K) :
    V.1.valuation a ≤ V.1.valuation t ^ (-(D V)) ↔
      V.1.valuation (f * a) ≤ V.1.valuation t ^ (-((D - E) V)) := by
  have ht0 : V.1.valuation t ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact ne_zero_of_isUnif₇ ht
  have hc : V.1.valuation t ^ (E V) ≠ 0 := zpow_ne_zero _ ht0
  rw [map_mul, hf V t ht, Finsupp.sub_apply, show -(D V - E V) = -(D V) + E V by ring, zpow_add₀ ht0,
    mul_comm (V.1.valuation t ^ (E V))]
  constructor
  · intro h; gcongr
  · intro h
    have h2 := mul_le_mul_left h (V.1.valuation t ^ (E V))⁻¹
    simpa [mul_assoc, mul_comm, mul_left_comm, hc] using h2

theorem wDat_comp_lsmul_of_isDivOf (hF : B.IsFunField ka K) {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) {f : K} (hf0 : f ≠ 0) {E : B.HDiv ka K} (hf : B.IsDivOf ka K f E) :
    WeilDifferentialData ka K g (K0 + E) (om.comp ((LinearMap.lsmul K (B.HPlace ka K → K) f).restrictScalars ka)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hW
  have hm : ∀ ξ : B.HPlace ka K → K,
      (om.comp ((LinearMap.lsmul K (B.HPlace ka K → K) f).restrictScalars ka)) ξ = om (f • ξ) := fun ξ => rfl
  have hL : ∀ (A : B.HDiv ka K) (a : K), a ∈ B.LSp A ↔ f * a ∈ B.LSp (A - E) := by
    intro A a
    rw [mem_riemannRochSpace_iff_inL₄, mem_riemannRochSpace_iff_inL₄]
    exact ⟨fun h V t ht => (valuation_le_iff_mul_le_sub_divisor hf ht a A).1 (h V t ht), fun h V t ht => (valuation_le_iff_mul_le_sub_divisor hf ht a A).2 (h V t ht)⟩
  have hA : ∀ (D : B.HDiv ka K) (a : B.HPlace ka K → K), a ∈ PadicSections.K.RrA D ↔ f • a ∈ PadicSections.K.RrA (D - E) := by
    intro D a
    exact ⟨fun h V t ht => (valuation_le_iff_mul_le_sub_divisor hf ht (a V) D).1 (h V t ht), fun h V t ht => (valuation_le_iff_mul_le_sub_divisor hf ht (a V) D).2 (h V t ht)⟩
  have hfin : ∀ A : B.HDiv ka K, Module.finrank ka (B.LSp A) = Module.finrank ka (B.LSp (A - E)) := by
    intro A
    set e : K ≃ₗ[ka] K := (LinearEquiv.smulOfNeZero K K f hf0).restrictScalars ka
    have hmap : (B.LSp A).map (e : K →ₗ[ka] K) = B.LSp (A - E) := by
      ext x
      simp only [Submodule.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (hL A a).1 ha
      · intro hx
        refine ⟨f⁻¹ * x, (hL A _).2 (by rwa [← mul_assoc, mul_inv_cancel₀ hf0, one_mul]), ?_⟩
        show f • (f⁻¹ * x) = x
        rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hf0, one_mul]
    rw [← hmap, LinearEquiv.finrank_map_eq]
  have hsub : ∀ D : B.HDiv ka K, K0 + E - D - E = K0 - D := fun D => by abel
  refine ⟨h1, ?_, h3, h4, ?_, ?_, ?_, ?_⟩
  · rw [divisor_deg_add₁₅, h2, deg_eq_zero_of_principal hF ⟨f, hf0, hf⟩, add_zero]
  · intro f'
    have hd : f • PadicSections.K.PrincipalRepartition ka f' = PadicSections.K.PrincipalRepartition ka (f * f') := funext fun _ => rfl
    rw [hm, hd]
    exact h5 _
  · intro D
    rw [show D ≤ K0 + E ↔ D - E ≤ K0 from sub_le_iff_le_add.symm, ← h6]
    constructor
    · intro h b hb
      have := h (f⁻¹ • b) ((hA D _).2 (by rwa [smul_smul, mul_inv_cancel₀ hf0, one_smul]))
      rwa [hm, smul_smul, mul_inv_cancel₀ hf0, one_smul] at this
    · intro h a ha
      rw [hm]
      exact h _ ((hA D a).1 ha)
  · intro D ξ hξ
    rw [h7 D ξ hξ]
    constructor
    · intro h a ha
      rw [hm, smul_smul]
      exact h _ (by have := (hL (K0 + E - D) a).1 ha; rwa [hsub] at this)
    · intro h a' ha'
      have ha : f⁻¹ * a' ∈ B.LSp (K0 + E - D) :=
        (hL _ _).2 (by rw [hsub, ← mul_assoc, mul_inv_cancel₀ hf0, one_mul]; exact ha')
      have := h _ ha
      rwa [hm, smul_smul, ← mul_assoc, mul_inv_cancel₀ hf0, one_mul] at this
  · intro D
    rw [hfin (K0 + E - D), hsub]
    exact h8 D

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
