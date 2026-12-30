import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.FamilyRanksAndTraces
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (WD)
def Ranks : Prop := (AllExt fun F K _ _ _ _ _ => ∀ (φ' : Fam K) (φ : Fam F), Ind φ' φ → φ.n = Module.finrank F K * φ'.n) ∧
  (AllF fun F _ _ => ∀ φ ψ η : Fam F, (IsTensorFamily₃ φ ψ η → η.n = φ.n * ψ.n) ∧ (Add φ ψ η → η.n = φ.n + ψ.n)) ∧
  (∀ (x : LocalCorrespondence.LF) (k n : ℕ) (d : Fin k → ℕ) (U : ∀ i, WD x (d i)) (z : Fin k → ℂ) (V : WD x n), WD.IsSum U z V →
    n = ∑ i, d i ∧ V.tr = ∑ i, (U i).tr * LocalCorrespondence.LF.nrm (z i)) ∧
  (∀ (x : LocalCorrespondence.LF) (n m l : ℕ) (U : WD x n) (V : WD x m) (T : WD x l), U.IsTensorProductWD V T → T.tr = U.tr * V.tr) ∧
  (∀ (x : LocalCorrespondence.LF) (n : ℕ) (U V : WD x n), U.IsDual V → ∀ w, V.tr w = U.tr w⁻¹) ∧
  ∀ (F : DworkFamily.St.Fld) [NumberField F] (n : ℕ) (ρ : DworkFamily.St.AbsGaloisRat → GL (Fin n) ℂ) (A A' : Fam F), ArtinRep F ρ → OfArtin F ρ A →
    OfArtin F ρ A' → IsLocallyIsomorphicFamily A A'
def NRanks : Prop := LocalCorrespondence.LLC → Ranks
end ArtinGalois.FamilyRanksAndTraces
