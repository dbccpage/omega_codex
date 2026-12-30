import Gln.Functoriality.SmallRank.Statements.FontaineMazur.ParallelEvenWeight
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements
noncomputable section
namespace ModularityOverCMFields.WithoutGenericity
variable {p : ℕ} [Fact p.Prime]
def SplitIn (q : ℕ) (F : Fld) : Prop := ∀ Q : Ideal Zb, Q.IsMaximal → (q : Zb) ∈ Q → DecompositionGroupAt Q ≤ Gal F
def Generic (F : Fld) (rb : AbsGaloisRat → GL (Fin 2) (ladicResidueField p)) : Prop := ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ SplitIn q F ∧
  (q : ladicResidueField p) ^ 12 ≠ 1 ∧ ∀ (Q Q' : Ideal Zb) (s s' : AbsGaloisRat), Q.IsMaximal → Q'.IsMaximal → (q : Zb) ∈ Q → (q : Zb) ∈ Q' →
    IsFrob F Q s → IsFrob F Q' s' → (∀ g ∈ Ine Q, rb g = 1) ∧ ∀ α β α' β' : ladicResidueField p,
      (rb s).val.charpoly = (X - C α) * (X - C β) → (rb s').val.charpoly = (X - C α') * (X - C β') →
      α ≠ β ∧ α ≠ q * β ∧ α * α' ≠ (q : ladicResidueField p) ^ 2 * (β * β') ∧ α * α' ≠ (q : ladicResidueField p) ^ 4 * (β * β')
structure IsCrystallineWeightsZeroOne (F : Fld) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)) : Prop where
  rep : IsRep F (gen r)
  unr : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal F, r g = 1
  det : ∀ g ∈ Gal F, (gen r g).val.det * eps p g = 1
  cr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ j, Ind j P →
    IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) 1 {0, 1}
def FontaineMazurCrystallineCMSplit : Prop := ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ)
  (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), C < p → SplitIn p F → IsCrystallineWeightsZeroOne F r → TotallyRealModularity.G.FontaineMazurStatements.HasLargeImageOverPrimeField F (red r) → Generic F (red r) →
  TotallyRealModularity.G.FontaineMazurStatements.Modular 1 F ι (gen r)
def FontaineMazurOfRamanujanBound : Prop := ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ)
  (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), C < p → SplitIn p F → IsCrystallineWeightsZeroOne F r → TotallyRealModularity.G.FontaineMazurStatements.HasLargeImageOverPrimeField F (red r) → Generic F (red r) →
  (∀ B : Finset ℕ, ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧ ∀ s, IsFrob F P s →
    ∃ t : ℝ, ι (gen r s⁻¹).val.trace = t ∧ t ^ 2 ≤ 4 * (qN F P : ℝ)) →
  TotallyRealModularity.G.FontaineMazurStatements.Modular 1 F ι (gen r)
end ModularityOverCMFields.WithoutGenericity
