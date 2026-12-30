import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Incomparability
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Approximation

noncomputable section

namespace PadicSections
namespace K
namespace FiniteDecompositionField

open ArchimedeanValuationEventually

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def decomp (W : ValuationSubring L) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | ∀ x : L, σ x ∈ W ↔ x ∈ W}
  one_mem' := fun x => Iff.rfl
  mul_mem' := by
    intro σ τ hσ hτ x
    change σ (τ x) ∈ W ↔ x ∈ W
    exact (hσ (τ x)).trans (hτ x)
  inv_mem' := by
    intro σ hσ x
    have := hσ (σ⁻¹ x)
    rw [show σ (σ⁻¹ x) = x from AlgEquiv.apply_symm_apply σ x] at this
    exact this.symm

theorem mem_decomp {W : ValuationSubring L} {σ : L ≃ₐ[K] L} :
    σ ∈ decomp (K := K) W ↔ ∀ x : L, σ x ∈ W ↔ x ∈ W := Iff.rfl

variable [FiniteDimensional K L] [IsGalois K L]

theorem trace_ne (hT : ValuationSubringsConjugate₂) (W : ValuationSubring L) (σ : L ≃ₐ[K] L)
    (hσ : σ ∉ decomp (K := K) W) :
    ∃ z : IntermediateField.fixedField (decomp (K := K) W),
      ¬ ((z : L) ∈ W ↔ σ (z : L) ∈ W) := by
  by_contra hc
  push Not at hc
  set Z := IntermediateField.fixedField (decomp (K := K) W)
  obtain ⟨ρ, hρ⟩ := hT Z L inferInstance W (W.comap (σ : L →+* L))
    (fun a => by rw [ValuationSubring.mem_comap]; exact hc a)
  have hρD : ρ.restrictScalars K ∈ decomp (K := K) W := by
    rw [← IntermediateField.fixingSubgroup_fixedField (decomp (K := K) W)]
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact ρ.commutes ⟨x, hx⟩
  have hσρ : σ * ρ.restrictScalars K ∈ decomp (K := K) W := by
    intro x
    have := hρ x
    rw [ValuationSubring.mem_comap] at this
    exact this
  apply hσ
  have := (decomp (K := K) W).mul_mem hσρ ((decomp (K := K) W).inv_mem hρD)
  rwa [mul_inv_cancel_right] at this

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem separating_element_of_not_mem_decomp (hT : ValuationSubringsConjugate₂) (W : ValuationSubring L) (v : Valuation L Γ)
    (hv : ∀ x, v x ≤ 1 ↔ x ∈ W) (σ : L ≃ₐ[K] L) (hσ : σ ∉ decomp (K := K) W) :
    ∃ u : IntermediateField.fixedField (decomp (K := K) W), v (u : L) < 1 ∧ 1 < v (σ (u : L)) := by
  set Z := IntermediateField.fixedField (decomp (K := K) W)
  set O₁ : ValuationSubring Z := W.comap (algebraMap Z L)
  set O₂ : ValuationSubring Z := W.comap ((σ : L →+* L).comp (algebraMap Z L))
  have m1 : ∀ z : Z, z ∈ O₁ ↔ (z : L) ∈ W := fun z => Iff.rfl
  have m2 : ∀ z : Z, z ∈ O₂ ↔ σ (z : L) ∈ W := fun z => Iff.rfl
  have htr : ∀ a : K, algebraMap K Z a ∈ O₁ ↔ algebraMap K Z a ∈ O₂ := by
    intro a
    rw [m1, m2]
    have e : ((algebraMap K Z a : Z) : L) = algebraMap K L a := rfl
    rw [e, σ.commutes]
  have halg : Algebra.IsAlgebraic K Z := Algebra.IsAlgebraic.of_finite K Z
  obtain ⟨z, hz⟩ := trace_ne hT W σ hσ
  have hne : O₁ ≠ O₂ := by
    intro he
    apply hz
    rw [← m1, ← m2, he]
  have h12 : ¬ O₁ ≤ O₂ := fun hle => hne (ValuationIncomparability.incomp htr hle)
  have h21 : ¬ O₂ ≤ O₁ := fun hle => hne (ValuationIncomparability.incomp (fun a => (htr a).symm) hle).symm
  obtain ⟨u₁, hu₁, hu₁'⟩ := SetLike.not_le_iff_exists.1 h12
  obtain ⟨u₂, hu₂, hu₂'⟩ := SetLike.not_le_iff_exists.1 h21
  rw [m1, ← hv] at hu₁
  rw [m2, ← hv, not_le] at hu₁'
  rw [m2, ← hv] at hu₂
  rw [m1, ← hv, not_le] at hu₂'
  have hu₂0 : u₂ ≠ 0 := by
    rintro rfl
    simp at hu₂'
  refine ⟨u₁ / u₂, ?_, ?_⟩
  · have e : ((u₁ : L)) = ((u₁ / u₂ : Z) : L) * (u₂ : L) := by
      rw [← IntermediateField.coe_mul, div_mul_cancel₀ _ hu₂0]
    by_contra hc
    push Not at hc
    have : v (u₂ : L) ≤ v (u₁ : L) := by
      rw [e, map_mul]
      calc v (u₂ : L) = 1 * v (u₂ : L) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_left hc _
    exact absurd (lt_of_lt_of_le hu₂' (this.trans hu₁)) (lt_irrefl 1)
  · have e : σ (u₁ : L) = σ ((u₁ / u₂ : Z) : L) * σ (u₂ : L) := by
      rw [← map_mul, ← IntermediateField.coe_mul, div_mul_cancel₀ _ hu₂0]
    have : v (σ (u₁ : L)) ≤ v (σ ((u₁ / u₂ : Z) : L)) := by
      rw [e, map_mul]
      exact mul_le_of_le_one_right' hu₂
    exact lt_of_lt_of_le hu₁' this

theorem finite_main (hT : ValuationSubringsConjugate₂) (W : ValuationSubring L) (v : Valuation L Γ)
    (hv : ∀ x, v x ≤ 1 ↔ x ∈ W) (hA : Arch Γ) (a : L)
    (ha : ∀ σ ∈ decomp (K := K) W, σ a = a) : ∃ b : K, v a = v (algebraMap K L b) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha0
  · exact ⟨0, by simp⟩
  set D := decomp (K := K) W
  set Z := IntermediateField.fixedField D
  set a' : Z := ⟨a, (IntermediateField.mem_fixedField_iff _ _).2 ha⟩
  have ha'0 : a' ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  set s : Finset (L ≃ₐ[K] L) := Finset.univ.filter (fun σ => σ ∉ D)
  set ν₀ : Valuation Z Γ := v.comap (algebraMap Z L)
  set ν : (L ≃ₐ[K] L) → Valuation Z Γ := fun σ => v.comap ((σ : L →+* L).comp (algebraMap Z L))
  have hu : ∀ σ ∈ s, ∃ u, ν₀ u < 1 ∧ 1 < ν σ u := by
    intro σ hσ
    obtain ⟨u, h1, h2⟩ := separating_element_of_not_mem_decomp hT W v hv σ (Finset.mem_filter.1 hσ).2
    exact ⟨u, h1, h2⟩
  obtain ⟨u, hu0, hus⟩ := ValuationSeparation.sep hA ν₀ ν s hu
  obtain ⟨y, hy0, hys⟩ := ValuationSeparation.adjust hA ν₀ ν s u hu0 hus a' ha'0
  have hyv : v (y : L) = v a := hy0
  have hyσ : ∀ σ : L ≃ₐ[K] L, σ ∉ D → v (σ (y : L)) = 1 :=
    fun σ hσ => hys σ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩)
  have hyD : ∀ δ ∈ D, δ (y : L) = y := (IntermediateField.mem_fixedField_iff _ _).1 y.2
  let f : (L ≃ₐ[K] L) ⧸ D → L := Quotient.lift (s := QuotientGroup.leftRel D)
    (fun σ => σ (y : L)) (fun σ τ h => by
      have h' : σ⁻¹ * τ ∈ D := QuotientGroup.leftRel_apply.1 h
      have := hyD _ h'
      change σ (y : L) = τ (y : L)
      calc σ (y : L) = σ ((σ⁻¹ * τ) (y : L)) := by rw [this]
        _ = τ (y : L) := by
          rw [AlgEquiv.mul_apply]
          exact AlgEquiv.apply_symm_apply σ _)
  have hf : ∀ σ : L ≃ₐ[K] L, f (QuotientGroup.mk σ) = σ (y : L) := fun σ => rfl
  set N := ∏ q : (L ≃ₐ[K] L) ⧸ D, f q
  have hfix : ∀ g : L ≃ₐ[K] L, g N = N := by
    intro g
    rw [map_prod]
    have hg : ∀ q, g (f q) = f (g • q) := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H σ => rw [MulAction.Quotient.smul_mk, hf, hf, smul_eq_mul, AlgEquiv.mul_apply]
    simp_rw [hg]
    exact Equiv.prod_comp (MulAction.toPerm g) f
  have hN : N ∈ (⊥ : IntermediateField K L) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K L),
      IntermediateField.mem_fixedField_iff]
    exact fun g _ => hfix g
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.1 hN
  refine ⟨b, ?_⟩
  rw [hb, map_prod, Finset.prod_eq_single (QuotientGroup.mk 1)]
  · rw [hf, AlgEquiv.one_apply, hyv]
  · intro q _ hq
    induction q using QuotientGroup.induction_on with
    | H σ =>
      rw [hf]
      refine hyσ σ fun hσ => hq ?_
      rw [QuotientGroup.eq, mul_one]
      exact D.inv_mem hσ
  · intro h; exact absurd (Finset.mem_univ _) h

end FiniteDecompositionField
end K
end PadicSections

end
