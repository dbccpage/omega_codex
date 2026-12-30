import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.UnramifiedCharacters
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RankOneReciprocity.HeckeLocalGlobalCompatibility
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8B_hecke
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)

theorem aut_of (hU : ArtinGalois.Fam.InUnr) (B : ArtinGalois.Fam.Base) (K : Fld) [NumberField K] [IsCMField K] (ψ : Rep B.p 1)
    (k : (Qb →+* Ql B.p) → ℤ) (hR : DworkFamily.St.IsRep K ψ)
    (hD : ∀ P, ArtinGalois.Data.Over B.p P → ∀ j, DworkFamily.St.Ind j P → DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j ψ) ∧
      ∀ γ : DworkFamily.St.Γ B.p, DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j ψ) γ {-(k ((γ : Ql B.p →+* Ql B.p).comp j))}) :
    RegularReciprocity.St.Aut K B.iC (fun j => {-(k j)}) ψ := by
  have R := RegularReciprocity.Top.reciprocity
  have L4 : RegularReciprocity.St.FontaineMazurIrreducible .dR := R.2.1.1 .dR
  have hRG : RegularReciprocity.St.RegGeom .dR K (fun j => {-(k j)}) ψ :=
    { rep := hR
      unr := hU B.p K ψ hR
      loc := fun P hP hpP => ⟨trivial, fun j hj => ⟨(hD P ⟨hP, hpP⟩ j hj).1, by
        have h := (hD P ⟨hP, hpP⟩ j hj).2 1
        have e : ((1 : DworkFamily.St.Γ B.p) : Ql B.p →+* Ql B.p).comp j = j := RingHom.ext fun _ => rfl
        rw [e] at h
        exact h⟩⟩
      reg := fun j => ⟨Multiset.nodup_singleton _, rfl⟩ }
  exact L4 B.p 1 K B.iC _ ψ (Or.inr inferInstance) one_pos hRG (irr_one K ψ)

end ArtinGaloisProofs.F8B_hecke
