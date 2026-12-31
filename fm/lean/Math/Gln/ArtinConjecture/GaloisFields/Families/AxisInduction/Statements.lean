import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.SumOfCharactersStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.InductionAtP
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)
open ArtinGalois.Fam

def SplDeg : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (E1 E2 : Fld) [NumberField E1] [NumberField E2]
  (hle : E1 ≤ E2), D.F ≤ E1 → E2 ≤ A.TildeCompositumField → ∀ z : RamanujanSelberg.Pl E2, (B.p : 𝓞 E2) ∈ z.asIdeal →
    letI : Algebra E1 E2 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
    z.asIdeal.ramificationIdx (𝓞 E1) = 1 ∧ z.asIdeal.inertiaDeg (𝓞 E1) = 1

def PlacesOfCompositumAboveP : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) [NumberField ↥(D.kF ⊔ A.M)] (K : Fld) [NumberField K]
  [NumberField ↥(K ⊔ A.Mt)] (hML : D.kF ⊔ A.M ≤ K ⊔ A.Mt), A.Mid K → (∀ g ∈ Gal K, A.ω g = 1) →
  ∀ w : RamanujanSelberg.Pl K, (B.p : 𝓞 K) ∈ w.asIdeal →
  letI : Algebra K ↥(K ⊔ A.Mt) := (IntermediateField.inclusion (le_sup_left : K ≤ K ⊔ A.Mt)).toRingHom.toAlgebra
  letI : Algebra ↥(D.kF ⊔ A.M) ↥(K ⊔ A.Mt) := (IntermediateField.inclusion hML).toRingHom.toAlgebra
  ∃ (z : Fin D.N ≃ {z : RamanujanSelberg.Pl ↥(K ⊔ A.Mt) // z.under (𝓞 K) = w}) (y : Fin D.N → RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)),
    Function.Injective y ∧
    (∀ t : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M), (∃ u : RamanujanSelberg.Pl D.kF, PlaceLiesAbove w u ∧ PlaceLiesAbove t u) → ∃ j, y j = t) ∧
    ∀ j, (z j).1.under (𝓞 ↥(D.kF ⊔ A.M)) = y j ∧ (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∈ (y j).asIdeal ∧
      ∀ u : RamanujanSelberg.Pl D.kF, PlaceLiesAbove w u → PlaceLiesAbove (y j) u

def DegreeOneCharacterTransport : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (yv zv : Fin n → LocalCorrespondence.LF) (e1 : ∀ j, LocalCorrespondence.Ext (yv j) (zv j))
  (e2 : ∀ j, LocalCorrespondence.Ext x (zv j)), LocalCorrespondence.LLC → (∀ j, (e1 j).deg = 1) → (∀ j, (e2 j).deg = 1) →
  (∀ j, (zv j).q = x.q) → (∀ j, (zv j).q = (yv j).q) → ∀ P' : ∀ j, LocalCorrespondence.WD (yv j) 1,
  ∃ (V' : ∀ j, LocalCorrespondence.WD (zv j) 1) (e : ∀ j, LocalCorrespondence.Ext (yv j) x) (U : Fin n → LocalCorrespondence.WD x 1) (Vi : LocalCorrespondence.WD x n),
    (∀ j, LocalCorrespondence.WD.IsRes (e1 j) (P' j) (V' j)) ∧
    (∀ j, (e j).deg = 1 ∧ (∀ a, (e2 j).f ((e j).f a) = (e1 j).f a) ∧ LocalCorrespondence.WD.IsRes (e j) (P' j) (U j)) ∧
    LocalCorrespondence.WD.IsInd e2 V' Vi ∧ LocalCorrespondence.WD.IsSum U 0 Vi

def N_join : Prop := PlacesOfCompositumAboveP → DegreeOneCharacterTransport → ArtinGalois.Fam.DescentLocalUnramified.IndAtP
end ArtinGalois.Fam.InductionAtP
