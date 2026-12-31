import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}
  (T : Tm E S S') (W : DoubleSeries S S')

def ChordSumX : S.K := T.m ^ 2 + 1 + S.C.c E.la.1 - (T.p 1).1 - (T.p 2).1
def ChordSumY : S.K := -(T.m * (ChordSumX T - (T.p 2).1) + (T.p 2).2)
def ChordSumFunction : W.K := (W.ψ T.y + W.C.c (ChordSumY T)) * Ring.inverse (W.ψ T.x - W.C.c (ChordSumX T))
def ChordLineQuotient : W.K := (W.ψ T.x - W.C.c (ChordSumX T)) *
  Ring.inverse (W.ψ T.y - W.C.c T.m * (W.ψ T.x - W.C.c (T.p 2).1) - W.C.c (T.p 2).2)
def ChordShiftCoeff : S.K := -((T.p 0).1 - ChordSumX T) * Ring.inverse ((T.p 0).2 + ChordSumY T)
def ChordShiftUnit : W.K := 1 + W.C.c (ChordShiftCoeff T) * ChordSumFunction T W
end D

def ChordIdealIdentity : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (T : Tm E S S') (W : DoubleSeries S S'),
  Submodule.span W.C.A {ChordLineQuotient T W, ChordLineQuotient T W * ChordSumFunction T W} = Submodule.span W.C.A {1, T.g W 1, T.g W 2, T.g W 1 * T.g W 2}
def ChordPointShift : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (T : Tm E S S') (W : DoubleSeries S S'),
  Submodule.span W.C.A {ChordShiftUnit T W, ChordShiftUnit T W * T.g W 0} = Submodule.span W.C.A {1, ChordSumFunction T W}
def ChordProductSplitting : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (T : Tm E S S') (W : DoubleSeries S S'), ∃ w : W.K, ‖w - 1‖ ≤ ρ ∧
  (∀ j n, S.CoverSeriesCondition (W.C.co (ChordLineQuotient T W * ChordShiftUnit T W) j n) ∧ S.CoverSeriesCondition (W.C.co w j n)) ∧
  ∃ β ∈ W.C.B, Un W.C.B β ∧ ‖β‖ ≤ 1 ∧ ChordLineQuotient T W * ChordShiftUnit T W = W.C.of (fun j => Pi.single (T.e j : ℤ) 1) * β * w

theorem span_pair_mul_eq_map_mulLeft {K : Type} [CommRing K] (A : Subring K) (c x y : K) :
    Submodule.span A {c * x, c * y} = (Submodule.span A {x, y}).map (LinearMap.mulLeft A c) := by
  rw [Submodule.map_span]
  congr 1
  simp [Set.image_insert_eq, Set.image_singleton]

end PadicSections.G.LocalCurveModels
