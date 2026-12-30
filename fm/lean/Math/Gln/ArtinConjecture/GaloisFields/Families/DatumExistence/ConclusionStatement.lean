import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.AxisStatement
set_option autoImplicit false
open NumberField
open scoped Pointwise
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep IsRep localGaloisSubgroup pullbackToLocalGalois IsCrystallineRep HasHodgeTateWeightMultiset cyc)
open ArtinGalois.Data (LieOverSamePlace Over TotReal Cosets stepWeights)
open ArtinGalois.Fam (Base Datum Lies NatHyperfilter₂ BaseOf DatumOf)
noncomputable section
namespace ArtinGalois.Fam.F0_join

def Hyp : Prop := ArtinGalois.BNodes2.DihedralStepTotallyRealClaims ∧ ArtinGalois.BNodes2.TwoStepTowerUnramifiedClaims ∧ ArtinGalois.BNodes6.I9Onto ∧ ArtinGalois.BNodes2.ReflectionPrimesClaims ∧ ArtinGalois.Fam.AxisGen ∧ ArtinGalois.Fam.MuInf

def DatumExists : Prop := Hyp → ∀ (B : Base) (d1 : ArtinGalois.Data.I1) (d2 : ArtinGalois.Data.I2 d1) (d3 : ArtinGalois.Data.I3 B.p d1 d2) (d4 : ArtinGalois.Data.I4 d3)
  (d5 : ArtinGalois.Data.I5 d4) (d6 : ArtinGalois.Data.I6 d5) (d7 : ArtinGalois.Data.I7 d6) (d8 : ArtinGalois.Data.I8 d7) (d9 : ArtinGalois.Data.I9 d8)
  (d10 : ArtinGalois.Data.AuxiliaryFieldDatum d9) (d11 : ArtinGalois.Data.ReflectionTowerDatum d10), BaseOf B d4 →
  ∀ F', ArtinGalois.Data.Ground d9.F d10.Ω F' → ∃ D : Datum B, D.F = F' ∧ DatumOf d11 D

def GaloisAndPlaceProperties : Prop := Hyp → ∀ (B : Base) (d1 : ArtinGalois.Data.I1) (d2 : ArtinGalois.Data.I2 d1) (d3 : ArtinGalois.Data.I3 B.p d1 d2) (d4 : ArtinGalois.Data.I4 d3)
  (d5 : ArtinGalois.Data.I5 d4) (d6 : ArtinGalois.Data.I6 d5) (d7 : ArtinGalois.Data.I7 d6) (d8 : ArtinGalois.Data.I8 d7) (d9 : ArtinGalois.Data.I9 d8)
  (d10 : ArtinGalois.Data.AuxiliaryFieldDatum d9) (d11 : ArtinGalois.Data.ReflectionTowerDatum d10), BaseOf B d4 → ∀ D : Datum B, DatumOf d11 D →
  (∀ g ∈ Gal D.F, ∀ x ∈ D.K, g x ∈ D.K) ∧
  Nat.Coprime ((Gal D.K).relIndex (Gal D.F)) B.p ∧
  FiniteDimensional ℚ (D.F ⊔ d6.Mt : Fld) ∧
  (∀ (a : ZMod B.p) (e : ℤ), (e = 1 ∨ e = -1) → ∃ g ∈ Gal D.K, d6.c g = a ∧ d2.ω g = e) ∧
  TotReal (D.F ⊔ d6.Mt) ∧
  (∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal D.F ≤ Gal (D.K ⊔ (D.F ⊔ d6.Mt))) ∧
  (∀ P, Over B.p P → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal (D.K ⊔ (D.F ⊔ d6.Mt))) ∧
  (∀ P, Lies P D.vv → ∃ P' : Ideal Zb, P'.IsMaximal ∧ LieOverSamePlace D.kF P P' ∧ LieOverSamePlace d7.frakKCompositumM P' d8.Pv ∧
    ∀ P'' : Ideal Zb, P''.IsMaximal → LieOverSamePlace D.kF P P'' → LieOverSamePlace d7.frakKCompositumM P'' d8.Pv → LieOverSamePlace (D.kF ⊔ (D.F ⊔ d6.M)) P' P'') ∧
  (∀ᶠ n in NatHyperfilter₂, ∀ i P f, Lies P (D.q i n) → IsFrob D.F P f → d2.ω f = -1)

def CharacterAndWeightProperties : Prop := Hyp → ∀ (B : Base) (d1 : ArtinGalois.Data.I1) (d2 : ArtinGalois.Data.I2 d1) (d3 : ArtinGalois.Data.I3 B.p d1 d2) (d4 : ArtinGalois.Data.I4 d3)
  (d5 : ArtinGalois.Data.I5 d4) (d6 : ArtinGalois.Data.I6 d5) (d7 : ArtinGalois.Data.I7 d6) (d8 : ArtinGalois.Data.I8 d7) (d9 : ArtinGalois.Data.I9 d8)
  (d10 : ArtinGalois.Data.AuxiliaryFieldDatum d9) (d11 : ArtinGalois.Data.ReflectionTowerDatum d10), BaseOf B d4 → ∀ D : Datum B, DatumOf d11 D →
  IsRep (D.kF ⊔ (D.F ⊔ d6.M)) d8.ψ ∧
  (∀ g ∈ Gal (D.kF ⊔ (D.F ⊔ d6.M)), ‖(d8.ψ g).val 0 0 - 1‖ < 1) ∧
  (∀ P : Ideal Zb, P.IsMaximal → (B.p : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal (D.kF ⊔ (D.F ⊔ d6.M)), d8.ψ g = 1) ∧
  (∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ g ∈ Gal (D.kF ⊔ (D.F ⊔ d6.M)), d8.ψ (c * g * c) = (d8.ψ g)⁻¹) ∧
  (∀ P, Over B.p P → ∀ j, DworkFamily.St.Ind j P → IsCrystallineRep (localGaloisSubgroup j (D.kF ⊔ (D.F ⊔ d6.M)) P) (pullbackToLocalGalois j d8.ψ)) ∧
  (∀ P, Over B.p P → ∀ j, DworkFamily.St.Ind j P → (∀ x ∈ B.E, j x = B.jp x) → ∀ γ : DworkFamily.St.Γ B.p,
    HasHodgeTateWeightMultiset (localGaloisSubgroup j (D.kF ⊔ (D.F ⊔ d6.M)) P) (pullbackToLocalGalois j d8.ψ) γ {-(d8.w ((γ : Ql B.p →+* Ql B.p).comp j))}) ∧
  ∃ t : Fin B.p → AbsGaloisRat, Cosets D.K (D.K ⊔ (D.F ⊔ d6.M)) t ∧
    ∀ τ : Qb →+* Ql B.p, (∀ x ∈ B.E, τ x = B.jp x) →
      (Finset.univ.val.map fun a => d8.w (τ.comp (t a : Qb →+* Qb))) = stepWeights B.b B.κ

def POm : Prop := Hyp → ∀ (B : Base) (d1 : ArtinGalois.Data.I1) (d2 : ArtinGalois.Data.I2 d1) (d3 : ArtinGalois.Data.I3 B.p d1 d2) (d4 : ArtinGalois.Data.I4 d3)
  (d5 : ArtinGalois.Data.I5 d4) (d6 : ArtinGalois.Data.I6 d5) (d7 : ArtinGalois.Data.I7 d6) (d8 : ArtinGalois.Data.I8 d7) (d9 : ArtinGalois.Data.I9 d8)
  (d10 : ArtinGalois.Data.AuxiliaryFieldDatum d9) (d11 : ArtinGalois.Data.ReflectionTowerDatum d10), BaseOf B d4 → ∀ D : Datum B, DatumOf d11 D →
  D.F ≤ d10.Ω ∧ d10.Ω ⊓ (D.K ⊔ (D.F ⊔ d6.Mt)) = D.F ∧ TotReal d10.Ω ∧ (∀ g ∈ Gal D.F, ∀ x ∈ d10.Ω, g x ∈ d10.Ω) ∧
  ∀ n, cyc (B.p ^ n) ≤ D.K ⊔ d10.Ω

def N_join : Prop := DatumExists → GaloisAndPlaceProperties → CharacterAndWeightProperties → POm → N_F0_join
end ArtinGalois.Fam.F0_join
