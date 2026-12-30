import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierRankReduction.CurveCase

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def CartierRankReductionDegreeZero : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ L0 : IntermediateField K Ω, k0 K k Ω ≤ L0 → Algebra.trdeg K L0 < Cardinal.aleph0 →
  ∀ D0 ∈ RationallySpannedDivisors C L0, B.HDiv.deg D0 = 0 → ∀ e : ℕ,
    ∃ S : Finset Ω, (0 : Ω) ∉ S ∧ (∀ c ∈ S, ∃ e' : ℕ, c ^ (p ^ e') ∈ L0) ∧
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → (∀ c ∈ S, s.w.valuation c = 1) →
      CartierImageRank Δ p e (Finsupp.mapDomain rp D0) = CartierImageRank Δ p e D0

def CanonicalDivisorReductionStable : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → Finsupp.mapDomain rp Δ.K₀ = Δ.K₀

def FormDimensionReductionStable : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ L0 : IntermediateField K Ω, k0 K k Ω ≤ L0 → Algebra.trdeg K L0 < Cardinal.aleph0 →
  ∀ D0 ∈ RationallySpannedDivisors C L0, B.HDiv.deg D0 = 0 → ∀ e : ℕ,
    ∃ S : Finset Ω, (0 : Ω) ∉ S ∧ (∀ c ∈ S, ∃ e' : ℕ, c ^ (p ^ e') ∈ L0) ∧
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → (∀ c ∈ S, s.w.valuation c = 1) →
      C.ℓ (Δ.K₀ + p ^ e • Finsupp.mapDomain rp D0) = C.ℓ (Δ.K₀ + p ^ e • D0)

def CartierRankReductionLe : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (D0 : C.Dv) (e : ℕ) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → Finsupp.mapDomain rp Δ.K₀ = Δ.K₀ →
    C.ℓ (Δ.K₀ + p ^ e • Finsupp.mapDomain rp D0) = C.ℓ (Δ.K₀ + p ^ e • D0) →
    CartierImageRank Δ p e (Finsupp.mapDomain rp D0) ≤ CartierImageRank Δ p e D0

def CartierRankReductionGe : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ L0 : IntermediateField K Ω, k0 K k Ω ≤ L0 → Algebra.trdeg K L0 < Cardinal.aleph0 →
  ∀ D0 ∈ RationallySpannedDivisors C L0, B.HDiv.deg D0 = 0 → ∀ e : ℕ,
    ∃ S : Finset Ω, (0 : Ω) ∉ S ∧ (∀ c ∈ S, ∃ e' : ℕ, c ^ (p ^ e') ∈ L0) ∧
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → (∀ c ∈ S, s.w.valuation c = 1) →
      Finsupp.mapDomain rp Δ.K₀ = Δ.K₀ →
      CartierImageRank Δ p e D0 ≤ CartierImageRank Δ p e (Finsupp.mapDomain rp D0)

theorem cartierRankReductionDegreeZero_of_parts (hK0 : CanonicalDivisorReductionStable) (hEll : FormDimensionReductionStable) (hLe : CartierRankReductionLe)
    (hGe : CartierRankReductionGe) : CartierRankReductionDegreeZero := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ L0 hL0 htr D0 hD0 hdeg e
  obtain ⟨S1, h01, hr1, hS1⟩ := hEll p K k Ω hp hU C hC Δ L0 hL0 htr D0 hD0 hdeg e
  obtain ⟨S2, h02, hr2, hS2⟩ := hGe p K k Ω hp hU C hC Δ L0 hL0 htr D0 hD0 hdeg e
  refine ⟨S1 ∪ S2, by simp [h01, h02], fun c hc => ?_, fun s u rd rp hs hRj hun => ?_⟩
  · rcases Finset.mem_union.1 hc with h | h
    · exact hr1 c h
    · exact hr2 c h
  · have hk := hK0 p K k Ω hp hU C hC Δ s u rd rp hs hRj
    have hl := hS1 s u rd rp hs hRj (fun c hc => hun c (Finset.mem_union_left _ hc))
    exact le_antisymm (hLe p K k Ω hp hU C hC Δ D0 e s u rd rp hs hRj hk hl)
      (hS2 s u rd rp hs hRj (fun c hc => hun c (Finset.mem_union_right _ hc)) hk)

end PadicSections.G.Mv
