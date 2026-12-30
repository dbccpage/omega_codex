import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.DescentsExistUnique
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
def InducedDeterminantIsHeckeCharacter : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) η, A.Ari η → ∀ (K : Fld) [NumberField K], D.kF ≤ K →
  ∃ χ : RamanujanSelberg.G K 1 → ℂ, IsAlmostSphericalCuspForm χ ∧ ∀ w : RamanujanSelberg.Pl K, (B.p : 𝓞 K) ∉ w.asIdeal → UnrAt w χ ∧ ∀ P f a, Lies P w → IsFrob K P f →
    SatAt w χ a → B.iC.symm a.prod = (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹).val.det
def N_det : Prop := ∀ [CanP], AutomorphicInputs → WtPsi → InducedDeterminantIsHeckeCharacter
def QuadraticDescentReduction : Prop := ∀ [CanP], AutomorphicInputs → BaseChangeTowerProperties → CyclicInductionCuspFormExists → InducedDeterminantIsHeckeCharacter → QuadraticDescentExists
def FamilyDescentReduction : Prop := N_wt → N_ind → N_det → QuadraticDescentReduction → DescentBaseChangeReduction → N_join → FamilyDescentImplication
end ArtinGalois.Fam.DescentsExistUnique
