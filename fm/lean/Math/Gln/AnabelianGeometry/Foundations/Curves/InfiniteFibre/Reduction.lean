import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def InfiniteProjectionCase : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C₁ C₂ : Cv K Ω, C₁.IsCurveModel → C₂.IsCurveModel → ∀ (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T),
    Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ (L : IntermediateField K Ω) (x : T.M) (𝒮 : Set (C₁.CurvePlace₂ × C₂.CurvePlace₂)), IsAlgClosedFiniteTrdeg L → T.IsFixedOverSubfield L x →
    𝒮 ⊆ {V | π₁ V.1 + π₂ V.2 = ZarhinThetaJacobians.cl T x} → (Prod.fst '' 𝒮).Infinite →
    ∃ (W₁ : C₁.CurvePlace₂) (W₂ : C₂.CurvePlace₂), π₁ W₁ + π₂ W₂ = ZarhinThetaJacobians.cl T x ∧ C₁.IsGenericPointOver L W₁ ∧
      ∃ V ∈ 𝒮, ∃ s : Sp Ω, s.IsSpecializationOver L ∧
        ∃ (u : ValuationSubring C₁.F) (rd : u →+* C₁.F) (rp : C₁.CurvePlace₂ → C₁.CurvePlace₂)
          (u₂ : ValuationSubring C₂.F) (rd₂ : u₂ →+* C₂.F) (rp₂ : C₂.CurvePlace₂ → C₂.CurvePlace₂),
          C₁.IsCurveReductionAlong (k0 K k Ω) s u rd rp ∧ C₂.IsCurveReductionAlong (k0 K k Ω) s u₂ rd₂ rp₂ ∧ rp W₁ = V.1 ∧ rp₂ W₂ = V.2

theorem infiniteFibreProperty_of_infiniteProjectionCase (h1 : InfiniteProjectionCase) : InfiniteFibreProperty := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ hC₁ hC₂ π₁ π₂ hM₁ hM₂ L x 𝒮 hL hx hS hinf
  by_cases hf : (Prod.fst '' 𝒮).Infinite
  · obtain ⟨W₁, W₂, hs, hg, V, hV, s, hsL, u, rd, rp, u₂, rd₂, rp₂, h1', h2', e1, e2⟩ :=
      h1 p K k Ω hp hU h T hT C₁ C₂ hC₁ hC₂ π₁ π₂ hM₁ hM₂ L x 𝒮 hL hx hS hf
    exact ⟨W₁, W₂, hs, Or.inl hg, V, hV, s, hsL, u, rd, rp, u₂, rd₂, rp₂, h1', h2', e1, e2⟩
  · have hsnd : (Prod.snd '' 𝒮).Infinite := by
      intro hfin
      apply hinf
      refine ((Set.not_infinite.mp hf).prod hfin).subset ?_
      intro V hV
      exact ⟨⟨V, hV, rfl⟩, ⟨V, hV, rfl⟩⟩
    have hS' : Prod.swap '' 𝒮 ⊆ {V : C₂.CurvePlace₂ × C₁.CurvePlace₂ | π₂ V.1 + π₁ V.2 = ZarhinThetaJacobians.cl T x} := by
      rintro _ ⟨V, hV, rfl⟩
      have := hS hV
      simp only [Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap] at this ⊢
      rw [add_comm]; exact this
    have hf' : (Prod.fst '' (Prod.swap '' 𝒮)).Infinite := by
      rw [Set.image_image]
      simpa only [Prod.fst_swap] using hsnd
    obtain ⟨W₂, W₁, hs, hg, V', hV', s, hsL, u₂, rd₂, rp₂, u, rd, rp, h2', h1', e2, e1⟩ :=
      h1 p K k Ω hp hU h T hT C₂ C₁ hC₂ hC₁ π₂ π₁ hM₂ hM₁ L x _ hL hx hS' hf'
    obtain ⟨V, hV, rfl⟩ := hV'
    refine ⟨W₁, W₂, by rw [add_comm]; exact hs, Or.inr hg, V, hV, s, hsL, u, rd, rp, u₂, rd₂, rp₂,
      h1', h2', e1, e2⟩

end PadicSections.G.Mv
