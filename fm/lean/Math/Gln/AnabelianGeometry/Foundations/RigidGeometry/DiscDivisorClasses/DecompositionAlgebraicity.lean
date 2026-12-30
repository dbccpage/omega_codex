import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.AlgebraicityReduction
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def DecompositionFromFunction : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 →
    ∀ r (X : DiscExpansionDatum M k' τ r) Q, IsDiscPlaceParametrization X Q → ∀ (D : PolarGapData r (IntegerSubring₃ k')) fn, IsGapPolarFunctionDatum X D fn →
      ∀ (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart D ℂ_[l] K), C.ι = (IntegerSubring₃ k').subtype → ∀ ex : F →+* K, (∀ a, C.co (ex a) = X.e a) →
        ∀ (m : DiscPoint b r →₀ ℤ) (x y : K), x ∈ C.A → y ∈ C.B → U1 x → U1 y →
          m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ n.toNat) = x * y * m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ (-n).toNat) →
          ∃ a : F, a ≠ 0 ∧ ∃ y' : K, ex a ∈ C.A ∧ y' ∈ C.B ∧ U1 (ex a) ∧ U1 y' ∧
            m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ n.toNat) = ex a * y' * m.prod (fun p n => C.pt p.1.1 (b.j p.1.2) ^ (-n).toNat)
namespace ProductDecomposition₂
private def sup {l : ℕ} [Fact l.Prime] (a c : FinitePadicSubfield l) : FinitePadicSubfield l :=
  ⟨a.1 ⊔ c.1, by have := a.2; have := c.2; infer_instance⟩
end ProductDecomposition₂
theorem productFromPrincipalDivisor_of2 : DecompositionFromFunction → DivisorOfProductFunction → ProductFromPrincipalDivisor := by
  intro hE hV l _ Ω κ F _ _ _ _ b M k τ hA hG
  obtain ⟨k1, h1⟩ := hE l Ω κ F b M k τ hA hG
  obtain ⟨k2, h2⟩ := hV l Ω κ F b M k τ hA hG
  refine ⟨ProductDecomposition₂.sup k1 k2, fun k' hk r X Q hQ D fn hD K _ C hC ex hex m x y hxA hyB hx1 hy1 heq => ?_⟩
  have e1 : k1.1 ≤ k'.1 := le_trans le_sup_left hk
  have e2 : k2.1 ≤ k'.1 := le_trans le_sup_right hk
  obtain ⟨a, ha0, y', haA, hyB', ha1, hy1', heq'⟩ := h1 k' e1 r X Q hQ D fn hD K C hC ex hex m x y hxA hyB hx1 hy1 heq
  exact ⟨a, h2 k' e2 r X Q hQ D fn hD K C hC ex hex m a y' ha0 haA hyB' ha1 hy1' heq'⟩
end PadicSections.G.LocalCurveModels
