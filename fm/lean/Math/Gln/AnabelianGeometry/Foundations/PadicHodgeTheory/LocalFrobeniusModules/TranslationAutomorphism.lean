import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.FrobeniusMatrices
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.FrobeniusCoinvariants
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ExponentialLogarithm
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.Density
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.AdmissibleData
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.SlopeVector
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.Coboundaries
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.Multipliers
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.SingleWord

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) (f : ℕ) [NeZero f]

def IsTranslationHom (z a : P) (G : P →+* P) : Prop :=
  (∀ x, vv ι (G x) = vv ι x) ∧ G z = z + a ∧ ∀ c, (ι c).support ⊆ {0} → G c = c

def GzE : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (z a : P), ι z = HahnSeries.single 1 1 → IsDeepLevelZero p ι 2 a →
    (∃! G, IsTranslationHom ι z a G) ∧ ∀ G, IsTranslationHom ι z a G → (∃! W : WittFractionField p P →+* WittFractionField p P, ActsOnDigits p G W) ∧
      ∀ (e : ℤ), ∀ x ∈ LaurentFieldOfLevel p ι e, G x ∈ LaurentFieldOfLevel p ι e)

def IsTranslatedChainFactor (z : P) (A : ZMod f → M2 p P) (C : ℕ) (ε : P → ZMod f → M2 p P) (η : ZMod f → P) : Prop :=
  2 ≤ C ∧ ε 0 = 0 ∧ (∀ i, η i ∈ LaurentFieldOfLevel p ι 0 ∧ η i ≠ 0) ∧
  ∀ (D D' : ℚ) (a a' : P), C ≤ D → D ≤ D' → IsDeepLevelZero p ι D a → IsDeepLevelZero p ι D' a' →
    (∀ i, (∀ j k, (ε (a + a') i - ε a i) j k ∈ BaseLevelBoundedVectors p ι ∩ RadiusValuationAtLeast p ι 0 (D' - C)) ∧
      ((D + D' - C : ℚ) : WithTop ℚ) ≤ vv ι (dg p ((ε (a + a') i - ε a i) 0 1) 0 - a' * η i)) ∧
    ∀ (G : P →+* P) (W : WittFractionField p P →+* WittFractionField p P), IsTranslationHom ι z a G → ActsOnDigits p G W → ∃ T : ZMod f → M2 p P, ∀ i,
      (∀ j k, (T i - 1) j k ∈ WittDigitsVanishBelow p 1) ∧
      T i * (FrobeniusChainMatrix p f A i).map W = (1 + ε a i) * FrobeniusChainMatrix p f A i * (T (i - 1)).map (fb p)

def TranslationStatementOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f : ℕ) [NeZero f] (z : P) (A : ZMod f → M2 p P) (w : ZMod f → Fin 2 → ℚ) (n : ZMod f → ℚ)
    (i₀ : ZMod f), 3 < p → ι z = HahnSeries.single 1 1 → IsHasseWeightedFrobeniusForm p ι f z A w n i₀ →
    ∃ (C : ℕ) (ε : P → ZMod f → M2 p P) (η : ZMod f → P), IsTranslatedChainFactor p ι f z A C ε η)

def TranslationStatementTwo : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f : ℕ) [NeZero f] (z : P) (A : ZMod f → M2 p P) (w : ZMod f → Fin 2 → ℚ) (n : ZMod f → ℚ)
    (i₀ : ZMod f), 3 < p → ι z = HahnSeries.single 1 1 → IsHasseWeightedFrobeniusForm p ι f z A w n i₀ →
    ∀ (X : ZMod f → M2 p P) (b B : CyclicWittTuple p f P) (C C' : ℕ) (ε : P → ZMod f → M2 p P)
      (η : ZMod f → P) (l₀ : WittFractionField p P), IsTriangularFrobeniusFrame p ι f A X b B C → IsTranslatedChainFactor p ι f z A C' ε η →
      IsWittExponentialOf p (b2 p f b / tm p (dg p (b2 p f b) 0)) l₀ → ∃ Y : CyclicFrameData p f (P := P), Y.B = B ∧ 1 ≤ Y.C ∧
      Y.IsAdmissibleCyclicFrame p ι f (fun i => b i ^ 2 / (A i).det) ∧ ∀ (a : P) (G : P →+* P) (W : WittFractionField p P →+* WittFractionField p P),
        IsDeepLevelZero p ι 2 a → IsTranslationHom ι z a G → ActsOnDigits p G W → Y.cl a = l₀ - W l₀)

def SlopeVectorDecomposition : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (f : ℕ) [NeZero f] (z : P) (A : ZMod f → M2 p P) (w : ZMod f → Fin 2 → ℚ) (n : ZMod f → ℚ)
    (i₀ : ZMod f), 3 < p → ι z = HahnSeries.single 1 1 → IsHasseWeightedFrobeniusForm p ι f z A w n i₀ →
    ∀ (X : ZMod f → M2 p P) (b B : CyclicWittTuple p f P) (C : ℕ) (u : WittFractionField p P) (Y : CyclicFrameData p f (P := P)),
      2 < f → IsTriangularFrobeniusFrame p ι f A X b B C → HasSlopeVectorAtZero p ι f z (FrobeniusPowerMatrix p f fun j => A (-(j : ZMod f))) (w 0) u → Y.B = B →
      ∃ (ν : ℤ) (ρ₂ : ℚ), ∀ ρ₀ ≥ ρ₂, ∀ R : ValuedFrobeniusRingDatum p P, R.IsNormCompletion p ι ρ₀ →
        ∀ b' : WittFractionField p P, b' = b2 p f b / (u * tm p z ^ ν) → ∃ a ∈ TwistedFrobeniusEigenvectors p f R 1 b', a ≠ 0 ∧
          ∃ y : R.B, ∀ (U : UntiltData p R) (m : ℕ), IsEigenvectorInThetaKernel p ι ρ₀ f R U b' a →
            DensityVectorCondition p ι ρ₀ f R (fun i => b i ^ 2 / (A i).det) Y U b' (R.j p ^ m * a) (R.j p ^ m * y))

def TranslationAutomorphismStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) [NeZero f] (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P)) (U : UntiltData p R) (z : P) (b : WittFractionField p P) (a y : R.B) (c : ℕ)
    (G σ : ℕ → P → CyclicWittTuple p f P), 100 < f → ι z = HahnSeries.single 1 1 →
    (∃ ζ : P, IsPrimitiveRoot ζ (p ^ f - 1)) → Y.IsAdmissibleCyclicFrame p ι f β → 1 ≤ Y.C → DensityVectorCondition p ι ρ₀ f R β Y U b a y →
    2 * ρ₀ ≤ U.ρ → IsTruncatedFrameFamily p ι f β Y c G σ → HasHeightAtRadius p R U.ρ 0 a →
    ∃ c₁ : ℕ, ∀ c₂ ≥ c₁, ∃ n₁ : ℕ, ∀ n₀ ≥ n₁, ∀ (C : ℕ) (O W : Type) [CommRing O] [Algebra O R.B]
      (o : O →+* WittFractionField p P) (pt : W → P), IsFrobeniusFixedRing p f o → (∀ c, algebraMap O R.B c = R.j (o c)) →
      IsDenseInDeepLevelZero p ι (Set.range pt) → ∃ (W' : Type) (ω : W' → W) (D : D6 O R.B W'), D.C = C ∧ D.p = p ∧
        IsTruncatedFrameChoice p ι ρ₀ f R β Y o D U z b a G (pt ∘ ω) c₂ n₀))

def TranslationAutFirstReduction : Prop := YDz → ConnectionKodairaSpencer → Sub → CongruentPointTransport → GzE → TranslationStatementOne

def TranslationAutSecondReduction : Prop := ExponentialProperty → DeepIsCoboundary → GzE → TranslationStatementTwo

def TranslationAutFinalReduction : Prop := ExponentialProperty → GzE → FrobeniusMatrixStatementOne → FrobeniusMatrixStatementThree → TranslationStatementOne → TranslationStatementTwo → SlopeVectorDecomposition → YCr

end Loc
end G
end PadicSections
