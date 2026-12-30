import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section Defs
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'}
  {S : Sv P r} {S' : Sv P r'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)
def GeneratorSourceSeries (W : DoubleSeries S S') (q : ℕ) (p : PoleGeneratorIndex S'.D q) : W.K := W.ψ (X'.ex (PoleGenerator X' q p))
def CoeffAndPolarRows (W : DoubleSeries S S') (q : ℕ) {d : ℕ} (t : Fin (d + 1) → W.K) (u : W.K) (n : ℕ) : Set (PoleGeneratorIndex S'.D q → S.K) :=
  {e | (∃ (i : Fin (d + 1)) (j : Fin (r' + 1)) (m : ℤ), e = fun p => W.C.co (GeneratorSourceSeries X' W q p * t i - W.C.a (GeneratorSourceSeries X' W q p * t i)) j m) ∨
    ∃ (j : Fin (r' + 1)) (m : ℕ), e = fun p => po (W.C.co (GeneratorSourceSeries X' W q p * u * mo W.C (fun _ => (n : ℤ)))) (j, m)}
end Defs
def SystemRowsInSubring : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (r' : ℕ) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (U : Subring S.K) (T : Set S.K), (U = RationalOffDiscSubring S ∨ U = RationalOnDiscSubring S) → T ⊆ U →
    ∀ (d : ℕ) (t : Fin (d + 1) → W.K) (u : W.K) (ν : Fin (r' + 1) → ℤ), IsLineDatum W.C T ρ t u ν → ∀ (n q G0 : ℕ), (∀ p ∈ S'.D.Γ, p.2 < G0) →
    (∀ j', (n : ℤ) + ν j' + G0 ≤ q) →
  (∀ e ∈ CoeffAndPolarRows X' W q t u n, ∀ p, e p ∈ U)
def SeriesCombinationFree : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (r' : ℕ) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (U : Subring S.K) (T : Set S.K), (U = RationalOffDiscSubring S ∨ U = RationalOnDiscSubring S) → T ⊆ U →
    ∀ (d : ℕ) (t : Fin (d + 1) → W.K) (u : W.K) (ν : Fin (r' + 1) → ℤ), IsLineDatum W.C T ρ t u ν → ∀ (n q G0 : ℕ), (∀ p ∈ S'.D.Γ, p.2 < G0) →
    (∀ j', (n : ℤ) + ν j' + G0 ≤ q) →
  (∀ v : PoleGeneratorIndex S'.D q → S.K, (∀ p, v p ∈ RationalSeriesSubring₂ S) → SeriesGeneratorCombination X' W q v = 0 → v = 0)
def SectionModuleIsRowSystem : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (r' : ℕ) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (U : Subring S.K) (T : Set S.K), (U = RationalOffDiscSubring S ∨ U = RationalOnDiscSubring S) → T ⊆ U →
    ∀ (d : ℕ) (t : Fin (d + 1) → W.K) (u : W.K) (ν : Fin (r' + 1) → ℤ), IsLineDatum W.C T ρ t u ν → ∀ (n q G0 : ℕ), (∀ p ∈ S'.D.Γ, p.2 < G0) →
    (∀ j', (n : ℤ) + ν j' + G0 ≤ q) →
  (∀ v : PoleGeneratorIndex S'.D q → S.K, (∀ p, v p ∈ RationalSeriesSubring₂ S) → (IsTwistedSectionAtLevel W.C t u n (SeriesGeneratorCombination X' W q v) ↔ ∀ e ∈ CoeffAndPolarRows X' W q t u n, ∑ p, e p * v p = 0))
def SeriesCombinationSurjective : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (r' : ℕ) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (U : Subring S.K) (T : Set S.K), (U = RationalOffDiscSubring S ∨ U = RationalOnDiscSubring S) → T ⊆ U →
    ∀ (d : ℕ) (t : Fin (d + 1) → W.K) (u : W.K) (ν : Fin (r' + 1) → ℤ), IsLineDatum W.C T ρ t u ν → ∀ (n q G0 : ℕ), (∀ p ∈ S'.D.Γ, p.2 < G0) →
    (∀ j', (n : ℤ) + ν j' + G0 ≤ q) →
  (∀ s : W.K, (∀ j n' j' n'', S.C.co (W.C.co s j n') j' n'' ∈ k.1) → IsTwistedSectionAtLevel W.C t u n s → ∃ v, (∀ p, v p ∈ RationalSeriesSubring₂ S) ∧ s = SeriesGeneratorCombination X' W q v)
def CombinationCoeffsLinearForms : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (r' : ℕ) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (U : Subring S.K) (T : Set S.K), (U = RationalOffDiscSubring S ∨ U = RationalOnDiscSubring S) → T ⊆ U →
    ∀ (d : ℕ) (t : Fin (d + 1) → W.K) (u : W.K) (ν : Fin (r' + 1) → ℤ), IsLineDatum W.C T ρ t u ν → ∀ (n q G0 : ℕ), (∀ p ∈ S'.D.Γ, p.2 < G0) →
    (∀ j', (n : ℤ) + ν j' + G0 ≤ q) →
  (∀ j' (i : ℤ), ∃ lf : PoleGeneratorIndex S'.D q → S.K, (∀ p, lf p ∈ U) ∧
      (∀ v, (∀ p, v p ∈ RationalSeriesSubring₂ S) → W.C.co (SeriesGeneratorCombination X' W q v * u) j' i = ∑ p, lf p * v p) ∧
      (U = RationalOnDiscSubring S → ∀ j (z : Ω), ‖b.j z‖ < 1 → ∀ v : PoleGeneratorIndex S'.D q → Ω,
        S'.C.co (X'.ex (GeneratorCombination X' q v) * PT_ev W u j (b.j z)) j' i = ∑ p, S.C.ev (lf p) j (b.j z) * b.j (v p)))
def EvaluatedRowsCutOutSections : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) (τ : Au l → ConstantPreservingAut₃ Ω F) (X : ModelInDiscsAtInfinity M τ S.C) (r' : ℕ) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (U : Subring S.K) (T : Set S.K), (U = RationalOffDiscSubring S ∨ U = RationalOnDiscSubring S) → T ⊆ U →
    ∀ (d : ℕ) (t : Fin (d + 1) → W.K) (u : W.K) (ν : Fin (r' + 1) → ℤ), IsLineDatum W.C T ρ t u ν → ∀ (n q G0 : ℕ), (∀ p ∈ S'.D.Γ, p.2 < G0) →
    (∀ j', (n : ℤ) + ν j' + G0 ≤ q) →
  (U = RationalOnDiscSubring S → ∀ j (z : Ω), ‖b.j z‖ < 1 → ∀ s : F', (IsTwistedSectionAtLevel S'.C (fun i => PT_ev W (t i) j (b.j z)) (PT_ev W u j (b.j z)) n (X'.ex s) ↔
      ∃ v : PoleGeneratorIndex S'.D q → Ω, s = GeneratorCombination X' q v ∧ ∀ e ∈ CoeffAndPolarRows X' W q t u n, ∑ p, S.C.ev (e p) j (b.j z) * b.j (v p) = 0))

theorem sectionModuleEquations_of_parts (hU : SystemRowsInSubring) (ha : SeriesCombinationFree) (hb : SectionModuleIsRowSystem) (hc : SeriesCombinationSurjective) (hd : CombinationCoeffsLinearForms) (he : EvaluatedRowsCutOutSections) : SectionModuleEquations := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X r' S' F' _ _ M' τ' X' W U T hU' hT d t u ν hL n q G0 hG hq
  exact ⟨CoeffAndPolarRows X' W q t u n,
    hU l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W U T hU' hT d t u ν hL n q G0 hG hq,
    ha l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W U T hU' hT d t u ν hL n q G0 hG hq,
    hb l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W U T hU' hT d t u ν hL n q G0 hG hq,
    hc l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W U T hU' hT d t u ν hL n q G0 hG hq,
    hd l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W U T hU' hT d t u ν hL n q G0 hG hq,
    he l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W U T hU' hT d t u ν hL n q G0 hG hq⟩
end PadicSections.G.LocalCurveModels.Q
