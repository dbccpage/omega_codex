import Gln.Functoriality.SmallRank.Statements.FontaineMazur.RegularWeights

open scoped NumberField
open NumberField AutomorphyLifting.LiftingStatements

noncomputable section
namespace DworkFamily.St
def FontaineMazurOddRankAtLeastThree : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing p)), C < p →
  4 * (n * n) < (Gal (cyc p)).relIndex (Gal F) → PolarisedRegularWeightHypotheses F μ r → IsAutomorphicOfWeight₂ F ι μ (gen r)
def FontaineMazurRankGeThreeResIrred : Prop := ∀ n : ℕ, 3 ≤ n → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing p)), C < p →
  4 * (n * n) < (Gal (cyc p)).relIndex (Gal F) → PolarisedRegularWeightHypotheses F μ r → IsAutomorphicOfWeight₂ F ι μ (gen r)
def FontaineMazurOddRankSqDegree : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing p)), C < p →
  n * n < (Gal (cyc p)).relIndex (Gal F) → PolarisedRegularWeightHypotheses F μ r → IsAutomorphicOfWeight₂ F ι μ (gen r)
def FontaineMazurAllRankSqDegree : Prop := ∀ n : ℕ, 3 ≤ n → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (μ : (Qb →+* Ql p) → Multiset ℤ) (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing p)), C < p →
  n * n < (Gal (cyc p)).relIndex (Gal F) → PolarisedRegularWeightHypotheses F μ r → IsAutomorphicOfWeight₂ F ι μ (gen r)
end DworkFamily.St
