import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.OneUnitProducts
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.FunctionOfProduct
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def ProductFromFunction : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K), C.ι = (IntegerSubring₃ k').subtype → ∀ ex : F →+* K, (∀ a, C.co (ex a) = X.e a) →
        ∀ (m : DiscPoint b r →₀ ℤ) (x y : K), x ∈ C.A → y ∈ C.B → U1 x → U1 y →
          m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ n.toNat) = x * y * m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ (-n).toNat) →
          ∃ a : F, a ≠ 0 ∧ ex a = x
def DivisorOfProductFunction : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K), C.ι = (IntegerSubring₃ k').subtype → ∀ ex : F →+* K, (∀ a, C.co (ex a) = X.e a) →
        ∀ (m : DiscPoint b r →₀ ℤ) (a : F) (y : K), a ≠ 0 → ex a ∈ C.A → y ∈ C.B → U1 (ex a) → U1 y →
          m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ n.toNat) = ex a * y * m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ (-n).toNat) →
          IsPrincipalDivisorOf a (DiscPointDivisor Q m)
namespace ProductFunctionDivisor
private def sup {l : ℕ} [Fact l.Prime] (a c : FinitePadicSubfield l) : FinitePadicSubfield l :=
  ⟨a.1 ⊔ c.1, by have := a.2; have := c.2; infer_instance⟩
end ProductFunctionDivisor
theorem productFromPrincipalDivisor_isAwayFromConstantTerms : ProductFromFunction → DivisorOfProductFunction → ProductFromPrincipalDivisor := by
  intro hD' hV l _ Ω κ F _ _ _ _ b M k τ hA hG
  obtain ⟨k1, h1⟩ := hD' l Ω κ F b M k τ hA hG
  obtain ⟨k2, h2⟩ := hV l Ω κ F b M k τ hA hG
  refine ⟨ProductFunctionDivisor.sup k1 k2, fun k' hk r X Q hQ D fn hD K _ C hC ex hex m x y hxA hyB hx1 hy1 heq => ?_⟩
  have e1 : k1.1 ≤ k'.1 := le_trans le_sup_left hk
  have e2 : k2.1 ≤ k'.1 := le_trans le_sup_right hk
  obtain ⟨a, ha0, hax⟩ := h1 k' e1 r X Q hQ D fn hD K C hC ex hex m x y hxA hyB hx1 hy1 heq
  subst hax
  exact ⟨a, h2 k' e2 r X Q hQ D fn hD K C hC ex hex m a y ha0 hxA hyB hx1 hy1 heq⟩
end PadicSections.G.LocalCurveModels
