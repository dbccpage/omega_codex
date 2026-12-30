import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open MvPolynomial

noncomputable section

def padicExpRadius (p : ℕ) : ℝ := (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))

def normedFieldExpSeries₂ {L : Type*} [NormedField L] (y : L) : L :=
  ∑' n : ℕ, y ^ n / (n.factorial : L)

def extendsPadicNorm (L : Type*) [NormedField L] (p : ℕ) : Prop :=
  ∀ n : ℕ, ‖(n : L)‖ = ((padicNorm p (n : ℚ) : ℚ) : ℝ)

def polyGaussNorm {F : Type*} [NontriviallyNormedField F] {g : ℕ} (rh : Fin g → ℝ)
    (f : MvPolynomial (Fin g) F) : ℝ :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.polyradiusGaussNorm rh (f : MvPowerSeries (Fin g) F)

def isGaussFieldOfPolydisc {F : Type*} [NontriviallyNormedField F] {g : ℕ} (rh : Fin g → ℝ)
    {L : Type*} [NormedField L] (φ : MvPolynomial (Fin g) F →+* L) : Prop :=
  (∀ f, ‖φ f‖ = polyGaussNorm rh f) ∧
    ∀ x : L, ∀ ε > 0, ∃ u v : MvPolynomial (Fin g) F, φ v ≠ 0 ∧ ‖x - φ u / φ v‖ < ε

def isMultiaffineNoConst {F : Type*} [CommRing F] {g : ℕ} (f : MvPolynomial (Fin g) F) : Prop :=
  (∀ I ∈ f.support, ∀ i, I i ≤ 1) ∧ coeff 0 f = 0

def expSecondOrderEstimate (L : Type*) [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    (p : ℕ) : Prop :=
  p.Prime → extendsPadicNorm L p → ∀ y : L, ‖y‖ < padicExpRadius p →
    Summable (fun n : ℕ => y ^ n / (n.factorial : L)) ∧
      ‖normedFieldExpSeries₂ y - 1 - y‖ ≤ ‖y‖ ^ 2 / padicExpRadius p

def onePlusPowSmallBound (L : Type*) [NormedField L] [IsUltrametricDist L] (p : ℕ) : Prop :=
  p.Prime → extendsPadicNorm L p → ∀ x : L, ‖x‖ ≤ padicExpRadius p → ‖(1 + x) ^ p - 1‖ ≤ padicExpRadius p / p

def onePlusPowLargeBound (L : Type*) [NormedField L] [IsUltrametricDist L] (p : ℕ) : Prop :=
  p.Prime → extendsPadicNorm L p → ∀ x : L, padicExpRadius p < ‖x‖ → ‖(1 + x) ^ p - 1 - x ^ p‖ < ‖x‖ ^ p

def multiaffineNotPthPowerCharP (k : Type*) [Field k] (p g : ℕ) : Prop :=
  p.Prime → CharP k p → ∀ f : MvPolynomial (Fin g) k, (∀ I ∈ f.support, ∀ i, I i ≤ 1) → (∃ I ∈ f.support, I ≠ 0) →
    ∀ q : FractionRing (MvPolynomial (Fin g) k), q ^ p ≠ algebraMap _ _ f

def expNotPthPower (F L : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] (p g : ℕ) : Prop :=
  p.Prime → extendsPadicNorm F p → ∀ rh : Fin g → ℝ, (∀ i, 0 < rh i) →
    ∀ φ : MvPolynomial (Fin g) F →+* L, isGaussFieldOfPolydisc rh φ →
      ∀ f : MvPolynomial (Fin g) F, isMultiaffineNoConst f →
        padicExpRadius p / p < ‖φ f‖ → ‖φ f‖ < padicExpRadius p →
          ∀ z : L, z ^ p ≠ normedFieldExpSeries₂ (φ f)

def KummerExpRootAdjoinIsField (F L : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] (p g : ℕ) : Prop :=
  p.Prime → extendsPadicNorm F p → ∀ rh : Fin g → ℝ, (∀ i, 0 < rh i) →
    ∀ φ : MvPolynomial (Fin g) F →+* L, isGaussFieldOfPolydisc rh φ →
      ∀ f : MvPolynomial (Fin g) F, isMultiaffineNoConst f →
        padicExpRadius p / p < ‖φ f‖ → ‖φ f‖ < padicExpRadius p →
          IsField (AdjoinRoot (Polynomial.X ^ p - Polynomial.C (normedFieldExpSeries₂ (φ f))))

def kummerTheoryPGroup (L : Type*) [Field L] (p : ℕ) : Prop :=
  p.Prime → (∀ k : ℕ, ∃ ζ : L, IsPrimitiveRoot ζ (p ^ k)) →
    ∀ (A : Type) [AddCommGroup A] (T : AddSubgroup A), Finite (A ⧸ T) →
      (∀ a : A, ∃ k : ℕ, p ^ k • a ∈ T) →
      ∀ e : Multiplicative T →* Lˣ,
        (∀ a : A, a ∉ T → ∀ h : p • a ∈ T, ∀ b : L,
          b ^ p ≠ ((e (Multiplicative.ofAdd (⟨p • a, h⟩ : T)) : Lˣ) : L)) →
        IsField (AddMonoidAlgebra L A ⧸ Ideal.span (Set.range fun t : T =>
          AddMonoidAlgebra.single (t : A) (1 : L) -
            AddMonoidAlgebra.single 0 ((e (Multiplicative.ofAdd t) : Lˣ) : L)))

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
