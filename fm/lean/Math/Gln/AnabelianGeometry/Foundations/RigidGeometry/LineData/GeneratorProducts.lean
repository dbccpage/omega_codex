import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineData.Defs
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section A
variable {K : Type} [CommRing K]
def FactorProducts {n m : ℕ} (N : ℕ) (F : Fin n → Fin m → K) : Fin (Fintype.card (Fin n × Fin N → Fin m) + 1) → K :=
  Fin.cons 1 fun q => ∏ p : Fin n × Fin N, F p.1 ((Fintype.equivFin (Fin n × Fin N → Fin m)).symm q p)
end A
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ}
  {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}
def SourceFactorsPair {n : ℕ} (T : Fin n → Tm E S S') (W : DoubleSeries S S') : Fin n → Fin 2 → W.K := fun i => ![1, (T i).g W 0]
def SourceFactorsQuadruple {n : ℕ} (T : Fin n → Tm E S S') (W : DoubleSeries S S') : Fin n → Fin 4 → W.K :=
  fun i => ![1, (T i).g W 1, (T i).g W 2, (T i).g W 1 * (T i).g W 2]
def TermDenominator (T : Tm E S S') (W : DoubleSeries S S') (i : Fin 3) : W.K := W.ψ T.x - W.C.c (T.p i).1
def HasCoeffsIn₂ (W : DoubleSeries S S') (U : Set S.K) (x : W.K) : Prop := ∀ j n, W.C.co x j n ∈ U
def TermHasIntegralCoeffs (T : Tm E S S') (W : DoubleSeries S S') : Prop :=
  (∀ i, IsUnit (TermDenominator T W i)) ∧
  HasCoeffsIn₂ W {x | x ∈ S.C.A ∧ S.CoverSeriesCondition x} (Ring.inverse (TermDenominator T W 0)) ∧ HasCoeffsIn₂ W {x | x ∈ S.C.B ∧ S.CoverSeriesCondition x} (Ring.inverse (TermDenominator T W 1)) ∧
  HasCoeffsIn₂ W {x | x ∈ S.C.B ∧ S.CoverSeriesCondition x} (Ring.inverse (TermDenominator T W 2)) ∧
  HasCoeffsIn₂ W {x | x ∈ S.C.A ∧ S.CoverSeriesCondition x} (W.ψ T.x) ∧ HasCoeffsIn₂ W {x | x ∈ S.C.A ∧ S.CoverSeriesCondition x} (W.ψ T.y) ∧
  HasCoeffsIn₂ W {x | x ∈ S.C.B ∧ S.CoverSeriesCondition x} (W.ψ T.x) ∧ HasCoeffsIn₂ W {x | x ∈ S.C.B ∧ S.CoverSeriesCondition x} (W.ψ T.y) ∧
  HasCoeffsIn₂ W {x | x ∈ S.C.A ∧ S.CoverSeriesCondition x} (W.C.c (T.p 0).1) ∧ HasCoeffsIn₂ W {x | x ∈ S.C.A ∧ S.CoverSeriesCondition x} (W.C.c (T.p 0).2) ∧
  (∀ i : Fin 3, i ≠ 0 → HasCoeffsIn₂ W {x | x ∈ S.C.B ∧ S.CoverSeriesCondition x} (W.C.c (T.p i).1) ∧ HasCoeffsIn₂ W {x | x ∈ S.C.B ∧ S.CoverSeriesCondition x} (W.C.c (T.p i).2)) ∧
  W.ψ T.x ∈ W.C.A ∧ W.ψ T.y ∈ W.C.A ∧ ∀ i, W.C.c (T.p i).1 ∈ W.C.A ∧ W.C.c (T.p i).2 ∈ W.C.A
end D
def AllTermsHaveIntegralCoeffs : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (a : κ) (ε : ℤˣ) (E : El P b a ε) (T : Tm E S S') (W : DoubleSeries S S'), TermHasIntegralCoeffs T W
def ProductIdealsPointwise : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (a : κ) (ε : ℤˣ) (E : El P b a ε) (W : DoubleSeries S S') (n : ℕ) (T : Fin n → Tm E S S') (α w : Fin n → W.K),
  (∀ i, (T i).ComparesIdealsNearOne W (α i) (w i)) → (∀ i, TermHasIntegralCoeffs (T i) W) → ∀ N : ℕ, 0 < N →
    ∀ (ν : Fin (r' + 1) → ℤ) (u₂ v₂ : W.K), LineDatumUnitPart W.C {x | x ∈ S.C.B ∧ S.CoverSeriesCondition x} ρ u₂ v₂ ν → ∀ j (z : Ω), ‖b.j z‖ < 1 →
      ∃ (k' : FinitePadicSubfield l) (e : S'.K), IsLineDatum S'.C k'.1 ρ (fun i => PT_ev W (FactorProducts N (SourceFactorsQuadruple T W) i) j (b.j z)) (PT_ev W u₂ j (b.j z)) ν ∧
        U1 e ∧ (∀ j' m, S'.C.co e j' m ∈ k'.1) ∧ S'.C.toCe.cl e = N • ∑ i, (T i).ep j (b.j z) ∧
        ∀ s, (∀ i, s * PT_ev W (FactorProducts N (SourceFactorsQuadruple T W) i) j 0 ∈ S'.C.A) ↔ ∀ i, s * e * PT_ev W (FactorProducts N (SourceFactorsQuadruple T W) i) j (b.j z) ∈ S'.C.A
end PadicSections.G.LocalCurveModels.Q
