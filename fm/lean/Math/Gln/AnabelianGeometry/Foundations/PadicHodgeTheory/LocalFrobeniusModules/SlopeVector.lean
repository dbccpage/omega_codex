import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.Density
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.DenseProducts
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.TranslationAction
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ConstantDescent
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ExponentialLogarithm

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ)

def HasConstantDigits₂ (u : WittFractionField p P) : Prop := u ∈ WittDigitsVanishBelow p 0 ∧ ∀ r, (ι (dg p u r)).support ⊆ {0}

def IsHasseWeightedFrobeniusForm (f : ℕ) [NeZero f] (z : P) (A : ZMod f → M2 p P) (w : ZMod f → Fin 2 → ℚ) (n : ZMod f → ℚ)
    (i₀ : ZMod f) : Prop :=
  (∀ i, (∀ j, ¬ p ∣ (w i j).den ∧ ∀ k, A i j k ∈ CohenRingOfLaurentField p ι z ∩ RadiusValuationAtLeast p ι 0 (p * w (i - 1) k - w i j)) ∧
    vv ι (dg p (A i).det 0) = ((∑ j, (p * w (i - 1) j - w i j) : ℚ) : WithTop ℚ) ∧
    vv ι (dg p (A i 0 0) 0) = ((n i + p * w (i - 1) 0 - w i 0 : ℚ) : WithTop ℚ)) ∧
  0 < n i₀ ∧ 3 * ∑ i ∈ Finset.univ.erase i₀, n i ≤ n i₀ ∧
  ∃ i, dg p (A i 0 1) 0 / dg p (A i 0 0) 0 ∉ LaurentFieldOfLevel p ι (-1)

def HasSlopeVectorAtZero (f : ℕ) (z : P) (F : M2 p P) (w₀ : Fin 2 → ℚ) (u : WittFractionField p P) : Prop :=
  HasConstantDigits₂ p ι u ∧ dg p u 0 ≠ 0 ∧ ∃ (v : Fin 2 → WittFractionField p P) (lam ε : ℚ) (ν : ℤ), 0 < ε ∧ (ν : ℚ) = ((p : ℚ) ^ f - 1) * lam ∧
  (∃ k, vv ι (dg p (v k) 0) = ((lam - w₀ k : ℚ) : WithTop ℚ)) ∧ ∀ k, v k ∈ CohenRingOfLaurentField p ι z ∩ RadiusValuationAtLeast p ι 0 (lam - w₀ k) ∧
    F.mulVec (fun l => (⇑(fb p))^[f] (v l)) k - (p : WittFractionField p P) * u * tm p z ^ ν * v k ∈
      RadiusValuationAtLeast p ι 0 ((p : ℚ) ^ f * lam - w₀ k + ε)

def SlopeVectorHypotheses (f : ℕ) (z : P) (β₀ : WittFractionField p P) : Prop := 7 < p ∧ (∃ ζ : P, IsPrimitiveRoot ζ (p ^ f - 1)) ∧
  ∃ (_ : NeZero f) (A : ZMod f → M2 p P) (w : ZMod f → Fin 2 → ℚ) (n : ZMod f → ℚ) (i₀ : ZMod f) (u s b₀ β : WittFractionField p P),
    IsHasseWeightedFrobeniusForm p ι f z A w n i₀ ∧ HasSlopeVectorAtZero p ι f z (FrobeniusPowerMatrix p f fun j => A (-(j : ZMod f))) (w 0) u ∧
    IsUnitRootLine p ι f z (fun j => A (-(j : ZMod f))) s b₀ ∧ IsWittExponentialOf p (b₀ / u / tm p (dg p (b₀ / u) 0)) β ∧ Ce p f β₀ β

def YCr : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f : ℕ) [NeZero f] (z : P) (β₀ : WittFractionField p P), 2 < f → ι z = HahnSeries.single 1 1 → SlopeVectorHypotheses p ι f z β₀ →
    ∃ (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P)) (b β₁ : WittFractionField p P) (C : ℕ), Y.IsAdmissibleCyclicFrame p ι f β ∧ 1 ≤ Y.C ∧ Ce p f β₀ β₁ ∧
      IsWittExponentialOf p (b / tm p (dg p b 0)) β₁ ∧
      (∀ (a : P) (β' : WittFractionField p P), IsDeepLevelZero p ι (2 * (Y.C : ℚ)) a → IsTranslationAction p ι f z a β₀ β' → Ce p f (Y.cl a) (β₁ - β')) ∧
      ∃ ρ₂ : ℚ, ∀ ρ₀ ≥ ρ₂, IsBoundedUnit p ι ρ₀ C b ∧ Bd p ι ρ₀ C (b2 p f β) ∧
        ∀ R : ValuedFrobeniusRingDatum p P, R.IsNormCompletion p ι ρ₀ → ∃ a ∈ TwistedFrobeniusEigenvectors p f R 1 b, a ≠ 0 ∧ ∃ y : R.B, ∀ (U : UntiltData p R) (m : ℕ),
          IsEigenvectorInThetaKernel p ι ρ₀ f R U b a → DensityVectorCondition p ι ρ₀ f R β Y U b (R.j p ^ m * a) (R.j p ^ m * y))

def SlopeVectorStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f : ℕ) (z : P) (β₀ : WittFractionField p P), 2 < f → ι z = HahnSeries.single 1 1 → SlopeVectorHypotheses p ι f z β₀ →
    ∃ C₀ : ℕ, ∀ C ≥ C₀, HasDominantPosition p ι f z β₀ C)

end Loc
end G
end PadicSections
