import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace SeparationProPInputs

open S3SpecCut

def ClosedSubgroupLeKerCharacter : Prop :=
  ∀ (p g : ℕ) (Om F E : Type) [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
    (f : Om[X]) (C : KCurve Om F f), SmoothCurveCharZeroSetting E p g C →
    ∀ H : Subgroup (MaximalProPGaloisGroup Om F E p), IsClosed (H : Set (MaximalProPGaloisGroup Om F E p)) → H ≠ ⊤ →
      ∃ φ : MaximalProPGaloisGroup Om F E p →* Multiplicative (ZMod p),
        IsOpen (φ.ker : Set (MaximalProPGaloisGroup Om F E p)) ∧ H ≤ φ.ker ∧ φ ≠ 1

def RootScalingPowerCase : Prop :=
  ∀ (p g : ℕ) (L Om F E : Type) [Field L] [NumberField L] [Field Om] [Algebra L Om] [Field F]
    [Field E] [Algebra Om F] [Algebra F E] (fL : L[X])
    (C : KCurve Om F (fL.map (algebraMap L Om))) (O : ValuationSubring Om) (fO : O[X]),
    LocHyp p g E fL C O fO → ∀ Vet : ValuationSubring F, Gauss O C Vet →
    ∀ (h : F) (D : B.HDiv Om F) (w : S3M Om F E p), h ≠ 0 → B.IsDivOf Om F h (p • D) →
      w ^ p = algebraMap F (S3M Om F E p) h → (∃ σ : MaximalProPGaloisGroup Om F E p, σ w ≠ w) →
      ∃ c : Om, ∀ u ∈ Vet, Vet.valuation (algebraMap Om F (c ^ p) * h - u ^ p) = 1

def ProPClosedSubgroupLeKerCharacter : Prop :=
  ∀ (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G], p.Prime → IsProPQuotient p (⊥ : Subgroup G) →
    ∀ H : Subgroup G, IsClosed (H : Set G) → H ≠ ⊤ →
      ∃ φ : G →* Multiplicative (ZMod p), IsOpen (φ.ker : Set G) ∧ H ≤ φ.ker ∧ φ ≠ 1

def GaloisGroupIsProP : Prop :=
  ∀ (p g : ℕ) (Om F E : Type) [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
    (f : Om[X]) (C : KCurve Om F f), SmoothCurveCharZeroSetting E p g C →
    IsProPQuotient p (⊥ : Subgroup (MaximalProPGaloisGroup Om F E p))

end SeparationProPInputs
end K
end PadicSections

end
