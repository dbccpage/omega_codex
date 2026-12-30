import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.ProductOfFunction
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def DiscFunctionConstNormalization : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K), C.ι = (IntegerSubring₃ k').subtype → ∀ ex : F →+* K, (∀ a, C.co (ex a) = X.e a) →
        ∀ (m : DiscPoint b r →₀ ℤ) (f : F), IsPrincipalDivisorOf f (DiscPointDivisor Q m) → ∃ c : Ω, c ≠ 0 ∧ U1 (ex (algebraMap Ω F c * f))
def DiscFunctionQuotientOneUnit : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K), C.ι = (IntegerSubring₃ k').subtype → ∀ ex : F →+* K, (∀ a, C.co (ex a) = X.e a) →
        ∀ (m : DiscPoint b r →₀ ℤ) (f : F), IsPrincipalDivisorOf f (DiscPointDivisor Q m) → U1 (ex f) → ex f ∈ C.A ∧ ∃ y ∈ C.B, U1 y ∧
          m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ n.toNat) = ex f * y * m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ (-n).toNat)
namespace DiscFunctionNormalization
private def sup {l : ℕ} [Fact l.Prime] (a c : FinitePadicSubfield l) : FinitePadicSubfield l :=
  ⟨a.1 ⊔ c.1, by have := a.2; have := c.2; infer_instance⟩
theorem cval {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (V : HPlace Ω F) (c : Ω) (hc : c ≠ 0) :
    V.1.valuation (algebraMap Ω F c) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have h0 : algebraMap Ω F c ≠ 0 := by simpa using hc
  rw [map_inv₀, map_inv₀] at h2
  have h3 : V.1.valuation (algebraMap Ω F c) ≠ 0 := by simpa using h0
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h3)).1 h2)
end DiscFunctionNormalization
theorem discFunctionOneUnit_isAwayFromConstantTerms : DiscFunctionConstNormalization → DiscFunctionQuotientOneUnit → DiscFunctionOneUnit := by
  intro hc hu l _ Ω κ F _ _ _ _ b M k τ hA hG
  obtain ⟨k1, h1⟩ := hc l Ω κ F b M k τ hA hG
  obtain ⟨k2, h2⟩ := hu l Ω κ F b M k τ hA hG
  refine ⟨DiscFunctionNormalization.sup k1 k2, fun k' hk r X Q hQ D fn hD K _ C hC ex hex m f hDv => ?_⟩
  have e1 : k1.1 ≤ k'.1 := le_trans le_sup_left hk
  have e2 : k2.1 ≤ k'.1 := le_trans le_sup_right hk
  obtain ⟨c, hc0, hcU⟩ := h1 k' e1 r X Q hQ D fn hD K C hC ex hex m f hDv
  have hDv' : IsPrincipalDivisorOf (algebraMap Ω F c * f) (DiscPointDivisor Q m) := by
    refine ⟨mul_ne_zero (by simpa using hc0) hDv.1, fun V t ht => ?_⟩
    rw [map_mul, DiscFunctionNormalization.cval V c hc0, one_mul]
    exact hDv.2 V t ht
  obtain ⟨hxA, y, hyB, hy1, heq⟩ := h2 k' e2 r X Q hQ D fn hD K C hC ex hex m _ hDv' hcU
  exact ⟨_, hxA, y, hyB, hcU, hy1, heq⟩
end PadicSections.G.LocalCurveModels
