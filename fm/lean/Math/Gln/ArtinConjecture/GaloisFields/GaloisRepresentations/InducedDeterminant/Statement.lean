import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.DeterminantStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.InducedDetHeckeCharacter
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine IsFrob Rep)
open LocalCorrespondence (lf)
open ArtinGalois.Fam

def rd {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) : Rep B.p 1 := fun g =>
  Units.map (Matrix.scalar (Fin 1)).toMonoidHom
    (Matrix.GeneralLinearGroup.det (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g))



def CompositumIsCM : Prop := ∀ (B : Base) (D : Datum B) [NumberField D.kF], IsCMField D.kF

def InducedDetContinuousUnramified : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) η, A.Ari η →
  DworkFamily.St.IsRep D.kF (rd A η) ∧
  ∀ P : Ideal Zb, P.IsMaximal → (B.p : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal D.kF, rd A η g = 1

def PWt : Prop := ArtinGalois.Fam.DescentsExistUnique.WtPsi → ∀ (B : Base) (D : Datum B) (A : F0 D) η, A.Ari η →
  ∃ k : (Qb →+* Ql B.p) → ℤ,
    (∀ P, ArtinGalois.Data.Over B.p P → ∀ j, DworkFamily.St.Ind j P →
      DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j D.kF P) (DworkFamily.St.pullbackToLocalGalois j (rd A η)) ∧ ∀ γ : DworkFamily.St.Γ B.p,
      DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j D.kF P) (DworkFamily.St.pullbackToLocalGalois j (rd A η)) γ {-(k ((γ : Ql B.p →+* Ql B.p).comp j))}) ∧
    (∀ (σ : Qb →+* Ql B.p) c, RegularReciprocity.St.IsComplexConjugationElement c → (∀ z, B.iC (σ (c z)) = star (B.iC (σ z))) →
      k σ + k (σ.comp (c : Qb →+* Qb)) = 0)

def PTr : Prop := AutomorphicInputs → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K0 K : Fld) [NumberField K0] [NumberField K]
  [IsTotallyComplex K0] (_ : K0 ≤ K) (ρ : Rep p 1) (χ0 : RamanujanSelberg.G K0 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ0),
  ArtinGalois.Aut.Belongs ι ⟨1, one_pos, χ0, hχ⟩ ρ →
  ∃ χ : RamanujanSelberg.G K 1 → ℂ, IsAlmostSphericalCuspForm χ ∧ ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (w : RamanujanSelberg.Pl K) (V : LocalCorrespondence.WD (lf w) 1) (i : Qb →+* (lf w).Kb),
    (p : 𝓞 K) ∉ w.asIdeal → ArtinGalois.Aut.HasFiniteLocalParameter r w χ V → RegularReciprocity.St.Over w i → RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0

def RankOneUnramifiedCompatibility : Prop := AutomorphicInputs → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (ρ : Rep p 1)
  (χ : RamanujanSelberg.G K 1 → ℂ), IsAlmostSphericalCuspForm χ → DworkFamily.St.IsRep K ρ →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal K, ρ g = 1) →
  (∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (w : RamanujanSelberg.Pl K) (V : LocalCorrespondence.WD (lf w) 1) (i : Qb →+* (lf w).Kb),
    (p : 𝓞 K) ∉ w.asIdeal → ArtinGalois.Aut.HasFiniteLocalParameter r w χ V → RegularReciprocity.St.Over w i → RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0) →
  ∀ w : RamanujanSelberg.Pl K, (p : 𝓞 K) ∉ w.asIdeal → UnrAt w χ ∧
    ∀ P f a, Lies P w → IsFrob K P f → SatAt w χ a → ι.symm a.prod = (ρ f⁻¹).val 0 0

def N_join : Prop := PTr → RankOneUnramifiedCompatibility → ArtinGalois.Fam.DescentsExistUnique.N_det
end ArtinGalois.Fam.InducedDetHeckeCharacter
