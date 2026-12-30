import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.Statement

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.DescentLocalParameters
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

abbrev inducedCharacterRep {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) : Rep B.p B.p :=
  ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η)

def InducedRepContinuousSemisimple : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), IsOfFinOrder η →
  DworkFamily.St.IsRep D.K (inducedCharacterRep A η) ∧ RegularReciprocity.St.IsSemisimpleOver D.K (inducedCharacterRep A η)

def PHk : Prop := ∀ [CanP], AutomorphicInputs → AxisWeightMapUnique → ArtinGalois.Fam.DescentsExistUnique.WtPsi →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), IsOfFinOrder η →
    ∃ (_ : NumberField ↥(D.K ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.K ⊔ A.M) 1 → ℂ) (h : RamanujanSelberg.IsCuspForm χ),
      ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, h⟩ (A.psiEta η)

def PWk : Prop := ∀ [CanP], AutomorphicInputs → WeightRingProperties → AxisWeightMapUnique → DescentsExistUnique → DescentsToralLevelZero →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (φ : RamanujanSelberg.G D.K D.N → ℂ), D.SatisfiesStandingConditions → D.S0p →
    IsOfFinOrder η → A.IsDescE η D.K φ → A.ExactAE η φ →
    ∀ (_ : NumberField ↥(D.K ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.K ⊔ A.M) 1 → ℂ) (h : RamanujanSelberg.IsCuspForm χ),
      ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, h⟩ (A.psiEta η) → ∀ hφ : RamanujanSelberg.IsCuspForm φ,
      letI := (IntermediateField.inclusion (le_sup_left : D.K ≤ D.K ⊔ A.M)).toRingHom.toAlgebra
      ArtinGalois.Aut.WeakInd (mkF one_pos χ h) ⟨1, fun _ => mkF (show 0 < D.N from B.fp.out.pos) φ hφ, fun _ => 0⟩

def LocHyp [CanP] {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  AutomorphicInputs ∧ WeightRingProperties ∧ AxisWeightMapUnique ∧ DescentsExistUnique ∧ DescentsToralLevelZero ∧ D.SatisfiesStandingConditions ∧ D.S0p ∧ IsOfFinOrder η ∧ A.IsDescE η D.K φ ∧ A.ExactAE η φ ∧
    ∃ (_ : NumberField ↥(D.K ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.K ⊔ A.M) 1 → ℂ) (h : RamanujanSelberg.IsCuspForm χ) (hφ : RamanujanSelberg.IsCuspForm φ),
      ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, h⟩ (A.psiEta η) ∧
      letI := (IntermediateField.inclusion (le_sup_left : D.K ≤ D.K ⊔ A.M)).toRingHom.toAlgebra
      ArtinGalois.Aut.WeakInd (mkF one_pos χ h) ⟨1, fun _ => mkF (show 0 < D.N from B.fp.out.pos) φ hφ, fun _ => 0⟩

def InducedLocalGlobalCompatOffP : Prop := ∀ [CanP] (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (φ : RamanujanSelberg.G D.K D.N → ℂ),
  LocHyp A η φ → ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (v : RamanujanSelberg.Pl D.K) (σ : LocalCorrespondence.Irr (lf v) D.N) (i : Qb →+* (lf v).Kb),
    ArtinGalois.Aut.Loc v φ σ → RegularReciprocity.St.Over v i → (B.p : 𝓞 D.K) ∉ v.asIdeal → RegularReciprocity.St.IsWeilDeligneAwayFromP B.iC (inducedCharacterRep A η) i (r _ _ σ) 0

def InducedLocalGlobalCompatAboveP : Prop := ∀ [CanP] (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (φ : RamanujanSelberg.G D.K D.N → ℂ),
  LocHyp A η φ → ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (v : RamanujanSelberg.Pl D.K) (σ : LocalCorrespondence.Irr (lf v) D.N) (i : Qb →+* (lf v).Kb),
    ArtinGalois.Aut.Loc v φ σ → RegularReciprocity.St.Over v i → (B.p : 𝓞 D.K) ∈ v.asIdeal → RegularReciprocity.St.IsWeilDeligneAtP True B.iC (inducedCharacterRep A η) i (r _ _ σ) 0

def N_join : Prop := PHk → PWk → InducedLocalGlobalCompatOffP → InducedLocalGlobalCompatAboveP → ArtinGalois.Fam.DescentsExistUnique.N_wt → FamilyLocalImplication
end ArtinGalois.Fam.DescentLocalParameters
