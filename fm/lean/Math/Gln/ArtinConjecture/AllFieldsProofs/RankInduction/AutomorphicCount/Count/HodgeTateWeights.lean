import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerConditions
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.HodgeTateWeights.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

def HodgeTateOfPolarised : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (ι : PadicAlgCl p ≃+* ℂ) (f : RamanujanSelberg.Form k)
  (l : (k →+* ℂ) → Multiset ℤ) (ρ : DworkFamily.St.Rep p f.n), ArtinGalois.Aut.Polarised f → ArtinGalois.FieldTowers.HasWeight l f → ArtinGalois.Aut.Belongs ι f ρ →
  ∀ (j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p) (P : Ideal DworkFamily.St.Zb), P.IsMaximal → (p : DworkFamily.St.Zb) ∈ P → DworkFamily.St.Ind j P →
    ∀ γ : PadicAbsoluteGaloisGroup₂ p, DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j k P) (DworkFamily.St.pullbackToLocalGalois j ρ) γ
      ((l (ι.toRingHom.comp ((γ.toAlgHom.toRingHom.comp j).comp (algebraMap k DworkFamily.St.Qb)))).map Neg.neg)

theorem hodgeTateOfPolarised_holds : HodgeTateOfPolarised (p := p) :=
  fun k _ _ ι f l ρ polarization_condition hw hbel j P hmax hp hj γ =>
    ArtinAllFieldsProofs.PolarisedHodgeTateWeights.main k ι f l ρ polarization_condition hw hbel j P hmax hp hj γ

end ArtinAllFieldsProofs.EligibleFormCount.Count
