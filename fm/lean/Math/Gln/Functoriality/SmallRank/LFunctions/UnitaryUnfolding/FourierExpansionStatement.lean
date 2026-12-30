import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FlathStatements
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryUnfolding
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def rationalVectorLattice (E : Type) [Field E] [NumberField E] (n : ℕ) : AddSubgroup (Fin n → AdeleRingProduct E) :=
  (AddMonoidHom.mk' (fun ξ : Fin n → E => RankinSelbergTheory.rv ξ) fun a b => RankinSelbergTheory.rationalVector_add₃ a b).range
def unipotentAverage (νU : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))) (FU : Set (SiegelUnipotentRadical n (AdeleRingProduct E))) (φ : AdelicOddUnitary E n → ℂ) (g : AdelicOddUnitary E n) : ℂ :=
  ∫ e in FU, φ (emb e.1 * g) ∂νU
def cfX (χ : AddChar (AdeleRingProduct E) ℂ) (FX : Set (Fin n → AdeleRingProduct E)) (Φ : AdelicOddUnitary E n → ℂ) (y : Fin n → E) (g : AdelicOddUnitary E n) : ℂ :=
  ∫ t in FX, Φ (uX t * g) * conj (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ch χ y t) ∂(RankinSelbergTheory.μV E (Fin n))
def ya (y : Fin n → E) (a : LA E n) : Fin n → AdeleRingProduct E := fun j => ∑ i, φK E (y i) * star ((jG a).val i j)
def StFour (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) : Prop := ∀ σ φ, IsCusp m σ → SmV m σ φ →
  ∀ (νU : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))) FU, IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU →
  ∀ FX, IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n)) → RankinSelbergTheory.μV E (Fin n) FX = 1 →
  (∀ g, HasSum (fun y => cfX ψ.χ FX (unipotentAverage νU FU φ) y g) (unipotentAverage νU FU φ g)) ∧
  (∀ g, cfX ψ.χ FX (unipotentAverage νU FU φ) 0 g = 0) ∧
  ∃ L : ℕ, 0 < L ∧ ∀ N : ℝ, ∃ C : ℝ, ∀ y a, ∀ k ∈ AdelicMaximalCompactH E n,
    ‖cfX ψ.χ FX (unipotentAverage νU FU φ) y (emb (mA a * k))‖ ≤ C * (1 + ‖RankinSelbergTheory.inf (ya y a)‖) ^ (-N) ∧
    (cfX ψ.χ FX (unipotentAverage νU FU φ) y (emb (mA a * k)) ≠ 0 → RankinSelbergTheory.Lev L (ya y a))
def UnipotentFourierExpansionAll : Prop := ForallCMCharacterAndMeasure fun _ _ _ _ n ψ m => PlaceDecomposition ψ n → SmoothedVectorProperties ψ m → SmoothedVectorOfApproximation m → StFour ψ m
end UnitaryWhittaker.UnitaryUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryUnfolding
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def StMeasH (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Prop :=
  ∀ (μ : Measure (AdelicUnitaryNN E n)) D DN, μ.IsHaarMeasure → IsSubgroupFundamentalDomain (ΓH E n) D μ → IsSubgroupFundamentalDomain (ΓH E n ⊓ EvenUnitaryBorelRadical n (AdeleRingProduct E)) DN μ →
  ∀ (μL : Measure (LA E n)) (νU : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))) FU (κ : Measure (AdelicMaximalCompactH E n)), μL.IsHaarMeasure →
  IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU → κ.IsHaarMeasure → IsProbabilityMeasure κ → ∃ c : ℝ, 0 < c ∧
  (∀ DGL, RankinSelbergTheory.IsRationalFundamentalDomain n μL DGL → ∀ G : AdelicUnitaryNN E n → ℂ, Measurable G → (∀ p ∈ PΓ E n, ∀ h, G (p.1 * h) = G h) →
    (∫⁻ h in D, ∑' q : RationalSiegelCosets E n, ‖G (q.out.1 * h)‖ₑ ∂μ = ENNReal.ofReal c * ∫⁻ k, ∫⁻ a in DGL, ∫⁻ e in FU,
      ‖G (e.1 * mA a * k.1)‖ₑ * ENNReal.ofReal (adL a ^ (-(n : ℝ))) ∂νU ∂μL ∂κ) ∧
    (∫⁻ h in D, ∑' q : RationalSiegelCosets E n, ‖G (q.out.1 * h)‖ₑ ∂μ ≠ ⊤ →
      ∫ h in D, ∑' q : RationalSiegelCosets E n, G (q.out.1 * h) ∂μ = c * ∫ k, ∫ a in DGL, ∫ e in FU,
        G (e.1 * mA a * k.1) * (adL a ^ (-(n : ℝ)) : ℝ) ∂νU ∂μL ∂κ)) ∧
  (∀ DNn, RankinSelbergTheory.IsRationalFundamentalDomain 0 μL DNn → ∀ G : AdelicUnitaryNN E n → ℂ, Measurable G → (∀ p ∈ ΓH E n ⊓ EvenUnitaryBorelRadical n (AdeleRingProduct E), ∀ h, G (p * h) = G h) →
    (∫⁻ h in DN, ‖G h‖ₑ ∂μ = ENNReal.ofReal c * ∫⁻ k, ∫⁻ a in DNn, ∫⁻ e in FU,
      ‖G (e.1 * mA a * k.1)‖ₑ * ENNReal.ofReal (adL a ^ (-(n : ℝ))) ∂νU ∂μL ∂κ) ∧
    (IntegrableOn G DN μ → ∫ h in DN, G h ∂μ = c * ∫ k, ∫ a in DNn, ∫ e in FU,
        G (e.1 * mA a * k.1) * (adL a ^ (-(n : ℝ)) : ℝ) ∂νU ∂μL ∂κ))
def TMeasH : Prop := ForallCMFieldAndRank fun E _ _ _ n => SiegelHeightProperties E n → StMeasH E n
def StMeasN (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Prop :=
  ∀ (ν : Measure (OddUnitaryBorelRadical n (AdeleRingProduct E))) F, IsQ (ΓG E n) (OddUnitaryBorelRadical n (AdeleRingProduct E)) ν F →
  ∀ (νU : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))) FU, IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU →
  ∀ FX, IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n)) → RankinSelbergTheory.μV E (Fin n) FX = 1 →
  ∀ h : AdelicOddUnitary E n → ℂ, Continuous h → (∀ γ ∈ ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E), ∀ g, h (γ * g) = h g) →
    ∫ u in F, h u.1 ∂ν = ∫ v in LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n E 1, ∫ t in FX, ∫ e in FU,
      h (emb e.1 * uX t * mG (jG v.1.1)) ∂νU ∂(RankinSelbergTheory.μV E (Fin n)) ∂(LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n E 1)
def TMeasN : Prop := ForallCMFieldAndRank fun E _ _ _ n => StMeasN E n
end UnitaryWhittaker.UnitaryUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingIntegrals
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnitaryUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG)
def StMeasN' (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Prop :=
  ∀ (ν : Measure (OddUnitaryBorelRadical n (AdeleRingProduct E))) F, IsQ (ΓG E n) (OddUnitaryBorelRadical n (AdeleRingProduct E)) ν F →
  ∀ (νU : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))) FU, IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU →
  ∀ FX, IsAddFundamentalDomain (rationalVectorLattice E n) FX (RankinSelbergTheory.μV E (Fin n)) → RankinSelbergTheory.μV E (Fin n) FX = 1 →
  ∀ h : AdelicOddUnitary E n → ℂ, Continuous h → (∀ γ ∈ ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E), ∀ g ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), h (γ * g) = h g) →
    ∫ u in F, h u.1 ∂ν = ∫ v in LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n E 1, ∫ t in FX, ∫ e in FU,
      h (emb e.1 * uX t * mG (jG v.1.1)) ∂νU ∂(RankinSelbergTheory.μV E (Fin n)) ∂(LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n E 1)
def TMeasN' : Prop := ForallCMFieldAndRank fun E _ _ _ n => StMeasN' E n
end UnitaryWhittaker.UnfoldingIntegrals
end
end
