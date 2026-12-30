import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.DescentStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.DescentLocalUnramified
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)
open scoped Pointwise

def IsSumOfCharactersAboveP {B : Base} {D : Datum B} (A : F0 D) [NumberField ↥(D.kF ⊔ A.M)] (χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ)
    (K : Fld) [NumberField K] (hK : D.kF ≤ K) (φ : RamanujanSelberg.G K D.N → ℂ) : Prop :=
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ w : RamanujanSelberg.Pl K, (B.p : 𝓞 K) ∈ w.asIdeal → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V →
    ∃ (U : Fin D.N → LocalCorrespondence.WD (lf w) 1) (w' : Fin D.N → RamanujanSelberg.Pl ↥(D.kF ⊔ A.M))
      (e : ∀ j, LocalCorrespondence.Ext (lf (w' j)) (lf w)) (P' : ∀ j, LocalCorrespondence.WD (lf (w' j)) 1),
      LocalCorrespondence.WD.IsSum U 0 V ∧ Function.Injective w' ∧
      (∀ y : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M), (∃ u : RamanujanSelberg.Pl D.kF, PlaceLiesAbove w u ∧ PlaceLiesAbove y u) → ∃ j, w' j = y) ∧
      ∀ j, (e j).deg = 1 ∧ EmbeddingCompatible A ((le_sup_right : D.F ≤ D.kF).trans hK) (e j) ∧
        (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∈ (w' j).asIdeal ∧ ArtinGalois.Aut.HasFiniteLocalParameter r (w' j) χ (P' j) ∧ LocalCorrespondence.WD.IsRes (e j) (P' j) (U j) ∧ ∀ u : RamanujanSelberg.Pl D.kF, PlaceLiesAbove w u → PlaceLiesAbove (w' j) u

def IndAtP : Prop := ∀ [CanP], ArtinGalois.Fam.CuspidalInduction.CompositumCyclicOfDegreeP → ArtinGalois.Fam.CuspidalInduction.PHk → ArtinGalois.Fam.CuspidalInduction.NotInvariantOfWeights →
  ArtinGalois.Fam.CuspidalInduction.InducedFormUnramifiedAwayFromP → AutomorphicInputs → BaseChangeTowerProperties → AxisWeightMapUnique → DescentsExistUnique → ArtinGalois.Fam.DescentsExistUnique.WtPsi →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η → D.SatisfiesStandingConditions → D.S0p →
  ∀ (_ : NumberField ↥(D.kF ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ),
    ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, hχ⟩ (A.psiEta η) →
  ∀ (K : Fld) [NumberField K] (h : A.Mid K), (∀ g ∈ Gal K, A.ω g = 1) →
  ∀ φ : RamanujanSelberg.G K D.N → ℂ, A.IsDescE η K φ → IsSumOfCharactersAboveP A χ K h.1.1 φ

def DescAtP : Prop := ∀ [CanP], ArtinGalois.Fam.CuspidalInduction.CompositumCyclicOfDegreeP → ArtinGalois.Fam.CuspidalInduction.PHk → ArtinGalois.Fam.CuspidalInduction.NotInvariantOfWeights →
  ArtinGalois.Fam.CuspidalInduction.InducedFormUnramifiedAwayFromP → AutomorphicInputs → BaseChangeTowerProperties → AxisWeightMapUnique → DescentsExistUnique → ArtinGalois.Fam.DescentsExistUnique.WtPsi →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η → D.SatisfiesStandingConditions → D.S0p →
  ∀ (_ : NumberField ↥(D.kF ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ),
    ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, hχ⟩ (A.psiEta η) →
  ∀ (K1 : Fld) [NumberField K1] (h : A.Mid K1) (φ1 : RamanujanSelberg.G K1 D.N → ℂ), A.IsDescE η K1 φ1 →
  ∃ (K2 : Fld) (_ : NumberField K2) (h2 : A.Mid K2), (∀ g ∈ Gal K2, A.ω g = 1) ∧
    ∀ φ2 : RamanujanSelberg.G K2 D.N → ℂ, A.IsDescE η K2 φ2 → IsSumOfCharactersAboveP A χ K2 h2.1.1 φ2 → IsSumOfCharactersAboveP A χ K1 h.1.1 φ1

def ConjPar : Prop := ∀ [CanP], ArtinGalois.Fam.CuspidalInduction.CompositumCyclicOfDegreeP → ArtinGalois.Fam.CuspidalInduction.PHk → ArtinGalois.Fam.CuspidalInduction.NotInvariantOfWeights →
  ArtinGalois.Fam.CuspidalInduction.InducedFormUnramifiedAwayFromP → AutomorphicInputs → BaseChangeTowerProperties → AxisWeightMapUnique → DescentsExistUnique → ArtinGalois.Fam.DescentsExistUnique.WtPsi →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η → D.SatisfiesStandingConditions → D.S0p →
  ∀ (_ : NumberField ↥(D.kF ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ),
    ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, hχ⟩ (A.psiEta η) →
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (w' : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)) (P' : LocalCorrespondence.WD (lf w') 1),
    (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∈ w'.asIdeal → ArtinGalois.Aut.HasFiniteLocalParameter r w' χ P' →
  ∀ (K1 : Fld) [NumberField K1] (hK : D.F ≤ K1) (w : RamanujanSelberg.Pl K1) (e : LocalCorrespondence.Ext (lf w') (lf w)) (U U' : LocalCorrespondence.WD (lf w) 1),
    e.deg = 1 → EmbeddingCompatible A hK e → LocalCorrespondence.WD.IsRes e P' U → LocalCorrespondence.WD.IsDual U U' →
  ∃ (w'' : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)) (e' : LocalCorrespondence.Ext (lf w'') (lf w)) (P'' : LocalCorrespondence.WD (lf w'') 1),
    e'.deg = 1 ∧ EmbeddingCompatible A hK e' ∧ (∀ P, Lies P w' → Lies (A.c0 • P) w'') ∧
    ArtinGalois.Aut.HasFiniteLocalParameter r w'' χ P'' ∧ LocalCorrespondence.WD.IsRes e' P'' U'

def SmallPlacesAboveP : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (_ : NumberField ↥(D.kF ⊔ A.M)),
  ∀ (K1 : Fld) [NumberField K1] (h : A.Mid K1) (w : RamanujanSelberg.Pl K1), (B.p : 𝓞 K1) ∈ w.asIdeal →
  ∀ (y t : Fin D.N → RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)), Function.Injective y →
    (∀ j, ∀ u : RamanujanSelberg.Pl D.kF, PlaceLiesAbove w u → PlaceLiesAbove (y j) u) →
    (∀ z : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M), (∃ u : RamanujanSelberg.Pl D.kF, PlaceLiesAbove w u ∧ PlaceLiesAbove z u) → ∃ j, y j = z) →
    ((D.noR K1 h.1.1).AbP w → t = y) →
    (¬ (D.noR K1 h.1.1).AbP w → ∀ j P, Lies P (y j) → Lies (A.c0 • P) (t j)) →
  ∃ σ : Equiv.Perm (Fin D.N), ∀ j, (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∈ (t (σ j)).asIdeal ∧
    (∀ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v → PlaceLiesAbove (t (σ j)) v) ∧ (∀ P, Lies P (t (σ j)) → ¬ ArtinGalois.Data.LieOverSamePlace A.Gv P (A.c0 • A.Pv)) ∧
    (Small A (t (σ j)) ↔ (j = lastIndex₂ D ∧ (D.noR K1 h.1.1).LiesAbovePlaceSet₂ D.P w))

def N_DescP2 : Prop := IndAtP → DescAtP → ConjPar → SmallPlacesAboveP → DescP2
end ArtinGalois.Fam.DescentLocalUnramified
