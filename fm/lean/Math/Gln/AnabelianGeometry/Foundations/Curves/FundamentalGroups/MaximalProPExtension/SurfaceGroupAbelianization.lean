import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.SectionStatements

noncomputable section

open Polynomial Matrix

namespace PadicSections
namespace K

def ProPSurfaceGroupAbelianization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (F : Type) [Group F] [TopologicalSpace F]
    (x : Fin g × Bool → F), IsPresented p F x {surfaceWord g} →
    ∃ ab : F → (Fin g × Bool → ℤ_[p]), Continuous ab ∧ (∀ a b, ab (a * b) = ab a + ab b) ∧
      (∀ i, ab (x i) = Pi.single i 1) ∧
      ∀ (Γ : Type) [Group Γ] (α : Γ →* MulAut F), (∀ γ, Continuous (α γ)) →
        ∃ ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p], ∀ γ f, ab (α γ f) = ρ γ *ᵥ ab f

def FrobeniusLinearTransport : Prop :=
  ∀ (p g : ℕ) (L Om F E : Type) [Field L] [Field Om] [Algebra L Om] [Field F] [Field E]
    [Algebra Om F] [Algebra F E] (fL : L[X]) (C : KCurve Om F (fL.map (algebraMap L Om))),
    SmoothCurveCharZeroSetting E p g C → Algebra.IsAlgebraic L Om →
    ∀ (O : ValuationSubring Om) (fO : O[X]), O ≠ ⊤ →
      fO.map (algebraMap O Om) = fL.map (algebraMap L Om) → HasHyperellipticGoodReduction O fO g →
      IsUnit ((p : ℕ) : O) →
    ∀ (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
      (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O)))
      (γ : Om ≃ₐ[L] Om) (t : S3M Om F E p ≃+* S3M Om F E p) (a : ℤ) (l k : ℕ) (ζ : Om),
      γ ∈ ConstantsDecompositionGroup O → S3Lifts C p γ.toRingEquiv t → IsPrimitiveRoot ζ (p ^ k) → γ ζ = ζ ^ l →
      Nat.Coprime l p →
      (∃ (Fr : B.ConstantPreservingAut₃ (IsLocalRing.ResidueField O) Fb)
          (τb : IsLocalRing.ResidueField O ≃+* IsLocalRing.ResidueField O),
        Cb.Lifts τb Fr.σ ∧
        (∀ (c : O) (hc : γ (c : Om) ∈ O),
          τb (IsLocalRing.residue O c) = IsLocalRing.residue O ⟨γ c, hc⟩) ∧
        ∀ D ∈ B.DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb,
          (p ^ k) • D ∈ B.Prin (IsLocalRing.ResidueField O) Fb →
          B.HDiv.push Fr D - a • D ∈ B.Prin (IsLocalRing.ResidueField O) Fb) →
    ∀ χ : MaximalProPGaloisGroup Om F E p →* Multiplicative (ZMod (p ^ k)),
      IsOpen (χ.ker : Set (MaximalProPGaloisGroup Om F E p)) →
    ∀ σ σ₁ : MaximalProPGaloisGroup Om F E p, (∀ x, σ₁ x = t (σ (t.symm x))) →
      (a : ZMod (p ^ k)) * Multiplicative.toAdd (χ σ₁) =
        (l : ZMod (p ^ k)) * Multiplicative.toAdd (χ σ)

end K
end PadicSections

end
