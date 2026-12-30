import Gln.ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.Patching
set_option autoImplicit false
open NumberField Filter Matrix ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z ArtinGalois.ZZ
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor BasicWeightData Cx RamifiedHeckeFunction LevelWeightDiamondAlgebra aFree Arith)
open scoped Classical
noncomputable section
namespace ArtinGalois.FamilyLevelPatching

def LevelConclusions {J : ArtinGalois.Fam.Base} {B : Base J.p} {D : Datum J} {c : Coef J} {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0))
    {Λ : WeightsAndLatticeBasis B c W0} {n : ℕ} {star : Bool} {Mx S T : Set QPlace} {le : D.K.fixingSubgroup ≤ B.E} {odd : Odd D.N}
    {m : B.IsModulus star D.K.fixingSubgroup S T} {o : IsO (CoefficientSubring c)}
    (Lv : Lev (complexGeometryAtModulus Λ (C.rk n) star Mx S T le odd m o)) (e : LevelWeightDiamondAlgebra D c n →+* Lv.R) : Prop :=
  Function.Surjective e ∧ RingHom.ker e = aFree D c n n ∧
    (∀ (a : c.O) (b : CoefficientSubring c), (b : ℂ_[J.p]) = ((a : PadicAlgCl J.p) : ℂ_[J.p]) →
      e (algebraMap c.O (LevelWeightDiamondAlgebra D c n) a) = algebraMap (complexGeometryAtModulus Λ (C.rk n) star Mx S T le odd m o).O Lv.R b) ∧
    (∀ i, Lv.C.d i = (C.d n i).map e) ∧
    ∀ w ∉ auxiliaryObject₂ D.K S, ∀ k ≤ D.N, ∀ i, Lv.Tm w k i = (C.opT n (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w k)) i).map e

def PlacesOutsideAvoidBadSets {J : ArtinGalois.Fam.Base} (D : Datum J) (S : Set QPlace) (n : ℕ) : Prop :=
  ∀ v ∉ S, ∀ w, Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w

def PtOf {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {n : ℕ} {R : Type} [CommRing R] (e : LevelWeightDiamondAlgebra D c n →+* R)
    (f : ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n →+* PadicAlgCl J.p) (y : R →+* ℂ_[J.p]) : Prop :=
  ∀ s, y (e s) = algebraMap (PadicAlgCl J.p) ℂ_[J.p] (f (algebraMap (LevelWeightDiamondAlgebra D c n) (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n) s))

def FormAt {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} (n : ℕ) (S : Set QPlace) (χ : Arith D)
    (f : ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n →+* PadicAlgCl J.p) (φ : RamanujanSelberg.G D.K D.N → ℂ) (π : Form) : Prop :=
  IsOfFinOrder χ.μ ∧ χ.μ ^ (J.p ^ n) = 1 ∧ ArtinGalois.Fam.IsForm n χ φ ∧ ArtinGalois.Fam.EvF n χ φ f ∧ ArtinGalois.Fam.IsInv φ ∧ IsOf π φ ∧
    ∀ v ∉ S, π.Unr v

def OccurrenceAtLevel : Prop := ∀ (J : ArtinGalois.Fam.Base) (B : Base J.p) (D : Datum J) (c : Coef J) (W0 : BasicWeightData D)
  (C : Cx D c (RamifiedHeckeFunction D c W0)) (Λ : WeightsAndLatticeBasis B c W0) (n : ℕ) (star : Bool) (Mx S T : Set QPlace)
  (le : D.K.fixingSubgroup ≤ B.E) (odd : Odd D.N) (m : B.IsModulus star D.K.fixingSubgroup S T) (o : IsO (CoefficientSubring c))
  (Lv : Lev (complexGeometryAtModulus Λ (C.rk n) star Mx S T le odd m o)) (e : LevelWeightDiamondAlgebra D c n →+* Lv.R),
  FIn → LocWell → AvatarLocalAgreement → FitsZ B → D.SatisfiesStandingConditions → C.Spec2 W0 → IsMixedPlaceSet D Mx → LevelConclusions C Lv e → PlacesOutsideAvoidBadSets D S n →
  ∀ (χ : Arith D) f φ (π : Form) (y : Lv.R →+* ℂ_[J.p]), FormAt n S χ f φ π → PtOf e f y →
    Lv.OccursInComplex (RingHom.id _) y π

def ScalarOperatorAtLevel : Prop := ∀ (J : ArtinGalois.Fam.Base) (B : Base J.p) (D : Datum J) (c : Coef J) (W0 : BasicWeightData D)
  (C : Cx D c (RamifiedHeckeFunction D c W0)) (Λ : WeightsAndLatticeBasis B c W0) (n : ℕ) (star : Bool) (Mx S T : Set QPlace)
  (le : D.K.fixingSubgroup ≤ B.E) (odd : Odd D.N) (m : B.IsModulus star D.K.fixingSubgroup S T) (o : IsO (CoefficientSubring c))
  (Lv : Lev (complexGeometryAtModulus Λ (C.rk n) star Mx S T le odd m o)) (e : LevelWeightDiamondAlgebra D c n →+* Lv.R),
  FIn → LocWell → AvatarLocalAgreement → FitsZ B → D.SatisfiesStandingConditions → C.Spec2 W0 → IsMixedPlaceSet D Mx → LevelConclusions C Lv e → PlacesOutsideAvoidBadSets D S n →
  ∀ m' : ℕ, D.β = m' + 1 → ∀ ee : Lv.GradedEndomorphismCoordinates ℂ_[J.p], Lv.Scal ee →
  ∃ u : Matrix (Fin (C.rk n (m' + 1))) (Fin (C.rk n (m' + 1))) (ArtinGalois.Fam.Sbr D c n),
    ArtinGalois.FA.IsMid (ArtinGalois.Fam.extendedDifferential C.loci n m') (ArtinGalois.Fam.extendedDifferential C.loci n (m' + 1)) u ∧
    (∀ (χ : Arith D) φ, ArtinGalois.Fam.IsForm n χ φ → χ.μ ^ (J.p ^ n) = 1 → χ.δ ^ (J.p ^ n) = 1 →
      ∃ z, ArtinGalois.Fam.ActsBy C.loci m' n u χ φ z) ∧
    ∀ (χ : Arith D) f φ (π : Form) (y : Lv.R →+* ℂ_[J.p]) (s : ℂ_[J.p]), FormAt n S χ f φ π → PtOf e f y →
      Lv.Acts (RingHom.id _) ee y π s → ArtinGalois.Fam.ActsBy C.loci m' n u χ φ s

end ArtinGalois.FamilyLevelPatching
