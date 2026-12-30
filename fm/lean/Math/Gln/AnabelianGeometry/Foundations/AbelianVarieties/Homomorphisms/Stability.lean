import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms

noncomputable section

open Classical

namespace PadicSections.G.Stability₂

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def IsStableUnderAutomorphismsAndReductions (T : ThetaVarietyData K Ω) : Prop :=
  (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → ∀ y ∈ T.Λ, σ • y ∈ T.Λ) ∧
    ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → ∀ y ∈ T.Λ, T.red s y ∈ T.Λ

theorem St_of_OK {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) : IsStableUnderAutomorphismsAndReductions k T :=
  ⟨fun σ _ y hy => (hT.o4 σ).1 y hy, fun s hs y hy => (hT.o8 s hs).1 y hy⟩

theorem st_prod {T T' : ThetaVarietyData K Ω} (h1 : IsStableUnderAutomorphismsAndReductions k T) (h2 : IsStableUnderAutomorphismsAndReductions k T') : IsStableUnderAutomorphismsAndReductions k (T.prod T') := by
  refine ⟨fun σ hσ y hy => ?_, fun s hs y hy => ?_⟩
  · have hy' := AddSubgroup.mem_prod.1 hy
    exact AddSubgroup.mem_prod.2 ⟨h1.1 σ hσ _ hy'.1, h2.1 σ hσ _ hy'.2⟩
  · have hy' := AddSubgroup.mem_prod.1 hy
    exact AddSubgroup.mem_prod.2 ⟨h1.2 s hs _ hy'.1, h2.2 s hs _ hy'.2⟩

theorem cS {T : ThetaVarietyData K Ω} (hT : IsStableUnderAutomorphismsAndReductions k T) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c)
    {X X' : T.M} (h : cl T X = cl T X') : cl T (σ • X) = cl T (σ • X') := by
  have h0 := QuotientAddGroup.eq.1 h
  apply QuotientAddGroup.eq.2
  have : -(σ • X) + σ • X' = σ • (-X + X') := by rw [smul_add, smul_neg]
  rw [this]
  exact hT.1 σ hσ _ h0

theorem cR {T : ThetaVarietyData K Ω} (hT : IsStableUnderAutomorphismsAndReductions k T) (s : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω))
    {X X' : T.M} (h : cl T X = cl T X') : cl T (T.red s X) = cl T (T.red s X') := by
  have h0 := QuotientAddGroup.eq.1 h
  apply QuotientAddGroup.eq.2
  have : -(T.red s X) + T.red s X' = T.red s (-X + X') := by rw [map_add, map_neg]
  rw [this]
  exact hT.2 s hs _ h0

end PadicSections.G.Stability₂
