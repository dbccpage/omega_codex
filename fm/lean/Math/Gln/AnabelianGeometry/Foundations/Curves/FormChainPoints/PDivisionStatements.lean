import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.FamilyStatements

noncomputable section

open Classical

namespace PadicSections.G.PDivisionStatements

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.FamilyStatements

def HalfCanonicalMultipleDivisorExists : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    2 ≤ C.g → ∃ c : C.Dv, (∀ V ∈ c.support, C.IsRationalPointOver (k0 k k Ω) V) ∧ c.deg = (C.g : ℤ) ∧ IsFractionalCanonicalDivisor C c

def InfinitelyManyUniqueEffectiveDivisors : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    2 ≤ C.g → ∀ c : C.Dv, (∀ V ∈ c.support, C.IsRationalPointOver (k0 k k Ω) V) → c.deg = (C.g : ℤ) →
    ∃ 𝓔 : Set C.Dv, 𝓔.Infinite ∧ ∀ E ∈ 𝓔, 0 ≤ E ∧ (∀ V, E V ≤ (C.g : ℤ)) ∧
      (∀ V ∈ E.support, C.IsRationalPointOver (k0 k k Ω) V) ∧ E.deg = (C.g : ℤ) ∧ C.ℓ E = 1 ∧
      ∃ n : ℕ, ¬ p ∣ n ∧ (n : ℤ) • (E - c) ∈ B.Prin Ω C.F

theorem torsionFamily_of (hC : HalfCanonicalMultipleDivisorExists) (hE : InfinitelyManyUniqueEffectiveDivisors) : ExistsEffectiveDivisorFamily := by
  intro p k Ω _ _ _ hp hU C hC0 hg L hSL hAr F hF hFm
  obtain ⟨c, hc1, hc2, hc3⟩ := hC p k Ω hp hU C hC0 hg
  obtain ⟨𝓔, h1, h2⟩ := hE p k Ω hp hU C hC0 hg c hc1 hc2
  exact ⟨c, 𝓔, hc1, hc2, hc3, h1, h2⟩

def RPd : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (L' : IntermediateField K Ω), IsSepClosed L' → L' ≤ k0 K k Ω → (∀ a ∈ k0 K k Ω, ∃ e : ℕ, a ^ p ^ e ∈ L') →
  ∀ X ∈ B.DegreeZeroDivisors Ω C.F, C.fl X ≤ k0 K k Ω → ∀ (Y : C.Dv) (γ : C.F), γ ≠ 0 → Y ∈ RationallySpannedDivisors C L' →
    B.IsDivOf Ω C.F γ (p • X - Y) →
    ∃ (η : Fin C.g → Ω) (A : Fin C.g → Fin C.g → Ω) (b : Fin C.g → Ω), (∀ i j, A i j ∈ L') ∧
      (∀ i, b i ∈ L') ∧ (∀ i, η i ^ p = ∑ j, A i j * η j + b i) ∧
      Δ.dl γ ∈ C.FunctionSubfieldOver (IntermediateField.adjoin K ((L' : Set Ω) ∪ Set.range η))

def RPf : Prop :=
  ∀ (p : ℕ) (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω], p.Prime → CharP Ω p →
  ∀ (L' : IntermediateField K Ω), IsSepClosed L' → ∀ (n : ℕ) (η : Fin n → Ω) (A : Fin n → Fin n → Ω)
    (b : Fin n → Ω), (∀ i j, A i j ∈ L') → (∀ i, b i ∈ L') → (∀ i, η i ^ p = ∑ j, A i j * η j + b i) →
    ∀ a ∈ IntermediateField.adjoin K ((L' : Set Ω) ∪ Set.range η), a ^ p ^ n ∈ L'

end PadicSections.G.PDivisionStatements
