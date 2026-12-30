import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.RanksAndTraces
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.WeilDeligneLocalFacts
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (WD)
def ArtinFamilyBounded : Prop := ∀ (F : DworkFamily.St.Fld) [NumberField F] (n : ℕ) (ρ : DworkFamily.St.AbsGaloisRat → GL (Fin n) ℂ) (A : Fam F), ArtinRep F ρ →
  OfArtin F ρ A → ∀ v, ArtinGalois.ConverseMainTheoremsReduction.Bdd (A.fin v)
def DirectSumDetLFactor : Prop := ∀ (x : LocalCorrespondence.LF) (k n : ℕ) (d : Fin k → ℕ) (U : ∀ i, WD x (d i)) (V : WD x n), WD.IsSum U 0 V →
  (∀ w, (V.ρ w).det = ∏ i, ((U i).ρ w).det) ∧ ∀ Φ s, LocalCorrespondence.LF.deg Φ = -1 → V.WeilDeligneLFactorInv Φ s = ∏ i, (U i).WeilDeligneLFactorInv Φ s
def InverseLFactorZerosCountable : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (V : WD x n) Φ, LocalCorrespondence.LF.deg Φ = -1 →
  Differentiable ℂ (V.WeilDeligneLFactorInv Φ) ∧ {s | V.WeilDeligneLFactorInv Φ s = 0}.Countable
def WeilDeligneLocalFactsReduction : Prop := LocalCorrespondence.LLC → EL.WDa → ArtinFamilyBounded ∧ DirectSumDetLFactor ∧ InverseLFactorZerosCountable
end ArtinGalois.WeilDeligneLocalFacts
