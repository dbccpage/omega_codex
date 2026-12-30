import Gln.Functoriality.SmallRank.Statements.CMFields.CrystallineFontaineMazur
open scoped NumberField
open NumberField DworkFamily.St AutomorphyLifting.LiftingStatements
noncomputable section
namespace ModularityOverCMFields.WithoutGenericity
def UnramifiedIn (p : ℕ) (F : Fld) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Ine P ≤ Gal F
def FontaineMazurGL2CMUnramified : Prop := ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ)
  (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), C < p → UnramifiedIn p F → IsCrystallineWeightsZeroOne F r → TotallyRealModularity.G.FontaineMazurStatements.HasLargeImageOverPrimeField F (red r) → Generic F (red r) →
  TotallyRealModularity.G.FontaineMazurStatements.Modular 1 F ι (gen r)
def FontaineMazurGL2CMOfRamanujan : Prop := ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ)
  (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), C < p → UnramifiedIn p F → IsCrystallineWeightsZeroOne F r → TotallyRealModularity.G.FontaineMazurStatements.HasLargeImageOverPrimeField F (red r) → Generic F (red r) →
  (∀ B : Finset ℕ, ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧ ∀ s, IsFrob F P s →
    ∃ t : ℝ, ι (gen r s⁻¹).val.trace = t ∧ t ^ 2 ≤ 4 * (qN F P : ℝ)) →
  TotallyRealModularity.G.FontaineMazurStatements.Modular 1 F ι (gen r)
end ModularityOverCMFields.WithoutGenericity
