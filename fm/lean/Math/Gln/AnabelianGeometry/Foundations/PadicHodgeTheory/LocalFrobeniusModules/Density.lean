import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.CyclicTuples
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.Multipliers

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) (ρ₀ : ℚ) (f : ℕ) [NeZero f] (R : ValuedFrobeniusRingDatum p P) (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P))

def Og (w : ℕ) (G : CyclicWittTuple p f P) (s : R.B) : Prop :=
  ∃ σ, Orb p ι ρ₀ f R (w * f) (b2 p f β ^ w) (g0 p f β w G) σ s

def DensityFiltrationSet (n : ℕ) : Set R.B := {s | ∃ G ∈ TT p ι f ((p : ℚ) ^ n + Y.C), Og p ι ρ₀ f R β 1 G s}

def DensityVectorCondition (U : UntiltData p R) (b : WittFractionField p P) (a y : R.B) : Prop :=
  IsEigenvectorInThetaKernel p ι ρ₀ f R U b a ∧ b ∈ BaseLevelBoundedVectors p ι ∧ 100 * (p : ℚ) ^ (2 * f) * Y.C ≤ ρ₀ ∧ U.θ y ≠ 0 ∧
  R.j ((p : WittFractionField p P) ^ (f - 1)) * y =
    (⇑R.ψ)^[f] (R.j (b2 p f β / b) * (y + a * R.j (∑ i ∈ Finset.range f, ScaledFrobeniusIterate p f β Y.B i 0))) ∧
  ∃ c : ℕ, ∀ N : ℕ, ∃ x ∈ GG p ι 1 (-((c * Nat.log 2 (N + 2) : ℕ) : ℤ)) c ∩ B0 p ι ρ₀,
    a - R.j x ∈ DeepCompletionElements p ι ρ₀ R N (U.ρ * (N + 1))

def ClassIsBoundary : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) [NeZero f] (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P)) (U : UntiltData p R) (b : WittFractionField p P) (a y : R.B), Y.IsAdmissibleCyclicFrame p ι f β →
    DensityVectorCondition p ι ρ₀ f R β Y U b a y → ∃ c : ℕ, ∀ (n I : ℕ) (G σ : CyclicWittTuple p f P) (g : R.B),
      I + c * (Nat.log 2 n + 1) ≤ n → G ∈ TT p ι f ((p : ℚ) ^ n / 2) → σ = G + vs p f β 1 σ →
      σ ∈ TuplesWithEntriesIn p f (WittDigitsVanishBelow p 0) → Og p ι ρ₀ f R β 1 G g →
      ∃ κ, IsBoundaryClass p ι ρ₀ f R U b a (U.θ (g * y)) κ ∧ CongruentModFrobeniusCoboundary p f (4 * (n : ℤ)) κ (c0 p f (ScaledFrobeniusIterate p f β Y.B I * σ))))

def IsDenseInDeepLevelZero (WW : Set P) : Prop := ∀ (a : P) (D : ℚ), IsDeepLevelZero p ι 4 a → ∃ a' ∈ WW, IsDeepLevelZero p ι D (a - a')

end Loc
end G
end PadicSections
