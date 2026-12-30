import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def coeffOnRiemannRochSpace (d : AD l ka K) (E : B.HDiv ka K) (σ : B.LSp E) : PadicAlgCl l :=
  if (σ : K) = 0 then 0 else d.la (dvF ka (σ : K) + E)

def CoeffBoundedInLargeDegree (d : AD l ka K) : Prop :=
  ∃ C : NNReal, ∀ E : B.HDiv ka K, 0 ≤ E → 2 * d.g - 2 < E.deg → d.v (d.la E) ≤ C

def IteratedDifferencesOfPowersSmall (d : AD l ka K) : Prop :=
  ∀ N : ℕ, ∃ Bd : ℕ, ∀ E : B.HDiv ka K, 0 ≤ E → 2 * d.g - 2 < E.deg → ∀ r : ℕ, Bd ≤ r →
    ∀ (h : Fin r → B.LSp E) (x : B.LSp E), d.v (iterDiff r h (fun σ => coeffOnRiemannRochSpace d E σ ^ N) x) < 1

def CoeffIntegralOnEffectiveDivisors (d : AD l ka K) : Prop :=
  ∀ E : B.HDiv ka K, 0 ≤ E → d.v (d.la E) ≤ 1

def A5Cong (d : AD l ka K) : Prop :=
  ∀ (x : B.HPlace ka K) (n : ℕ),
    d.v (d.la (Finsupp.single x (n : ℤ)) - d.la (Finsupp.single x 1) ^ n) < 1

def A5ValL : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AD l ka K), d.IsAdmissibleWhittakerData → PhFin d → WhittakerInversionFormula d → CoeffBoundedInLargeDegree d
def A5DifL : Prop := DiffChar → DiffLin → ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka]
  [Field K] [Algebra ka K] (d : AD l ka K), d.IsAdmissibleWhittakerData → PhFin d → WhittakerInversionFormula d → IteratedDifferencesOfPowersSmall d
def A5IntL : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AD l ka K), d.IsAdmissibleWhittakerData → CoeffBoundedInLargeDegree d → CoeffIntegralOnEffectiveDivisors d
def A5CongL : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K]
  (d : AD l ka K), d.IsAdmissibleWhittakerData → CoeffIntegralOnEffectiveDivisors d → A5Cong d
def AdditiveCongruenceFirstHalf : Prop := DiffSum → ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K]
  [Algebra ka K] (d : AD l ka K), d.IsAdmissibleWhittakerData → PhFin d → WhittakerInversionFormula d → CoeffIntegralOnEffectiveDivisors d → A5Cong d → IteratedDifferencesOfPowersSmall d →
    d.v (d.la (Finsupp.single d.x0 1)) = 1 →
      {x : B.HPlace ka K | d.v (d.la (Finsupp.single x 1)) ≠ 1}.Finite
def AdditiveCongruenceSecondHalf : Prop := DiffSum → ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K]
  [Algebra ka K] (d : AD l ka K), d.IsAdmissibleWhittakerData → PhFin d → WhittakerInversionFormula d → CoeffIntegralOnEffectiveDivisors d → A5Cong d → IteratedDifferencesOfPowersSmall d →
    ∃ x : B.HPlace ka K, d.v (d.la (Finsupp.single x 1)) ≠ 1

theorem additiveCongruence_of_bounded_integral_halves (hV : A5ValL) (hD : A5DifL) (hI : A5IntL) (hC : A5CongL) (h1 : AdditiveCongruenceFirstHalf)
    (h2 : AdditiveCongruenceSecondHalf) : A5L := by
  intro hs hc hl l _ ka K _ _ _ d hok hF hInv
  have hv := hV l ka K d hok hF hInv
  have hi := hI l ka K d hok hv
  have hco := hC l ka K d hok hi
  have hdi := hD hc hl l ka K d hok hF hInv
  exact ⟨h1 hs l ka K d hok hF hInv hi hco hdi, h2 hs l ka K d hok hF hInv hi hco hdi⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
