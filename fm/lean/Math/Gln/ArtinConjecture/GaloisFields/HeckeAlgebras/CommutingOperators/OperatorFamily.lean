import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.CommutingOperators.LinearCombinations
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.FiniteLevel
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.sum3n
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}

abbrev CommutingOperatorFamily₂ (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
    (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))) :=
  Sum.elim (U3 D c W0 n 𝔞 cc ψU ψP) (N3 D c W0 n 𝔞 cc ψP ψM)

def Good (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
    (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
    (f : LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) : Prop :=
  ∀ a, f ≫ CommutingOperatorFamily₂ ψU ψP ψM a = CommutingOperatorFamily₂ ψU ψP ψM a ≫ f

theorem cm {ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (h : ψ ≫ ψ' = ψ' ≫ ψ) : cochainMapOfHom D ψ ≫ cochainMapOfHom D ψ' = cochainMapOfHom D ψ' ≫ cochainMapOfHom D ψ := by
  have h2 := congrArg (fun x => (groupCohomology.cochainsFunctor (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (GL (Fin D.N) D.K)).map x) h
  simp only [Functor.map_comp] at h2
  exact h2

section
variable {ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))}
    {ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))}

set_option maxHeartbeats 200000 in
theorem good_cmap_of_comm (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
    (hU : ∀ w, ψ ≫ ψU w = ψU w ≫ ψ) (hP : ∀ w i, i ≤ B.b + 1 → ψ ≫ ψP w i = ψP w i ≫ ψ)
    (hM : ∀ w i, i ≤ B.b → ψ ≫ ψM w i = ψM w i ≫ ψ) : Good ψU ψP ψM (cochainMapOfHom D ψ) := by
  intro a
  rcases a with (w | w) | (⟨w, i⟩ | ⟨w, i⟩)
  · exact cm (hU w)
  · exact cm (hP w _ le_rfl)
  · have h1 := cm (hP w i.val (by omega))
    simp only [CommutingOperatorFamily₂, Sum.elim_inr, N3, Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp, h1,
      Category.comp_id, Category.id_comp]
  · have h1 := cm (hM w i.val (by omega))
    have h2 := cm (hP w _ le_rfl)
    simp only [CommutingOperatorFamily₂, Sum.elim_inr, N3, Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp, h1, h2]

set_option maxHeartbeats 200000 in
theorem good_lin {f g : LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (a b : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (hf : Good ψU ψP ψM f) (hg : Good ψU ψP ψM g) : Good ψU ψP ψM (a • f - b • g) :=
  fun x => by
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp, hf x, hg x]

theorem good_id : Good ψU ψP ψM (𝟙 _) := fun x => by simp only [Category.comp_id, Category.id_comp]

theorem ops_comm (h : ∀ a, Good ψU ψP ψM (CommutingOperatorFamily₂ ψU ψP ψM a)) (a b) :
    CommutingOperatorFamily₂ ψU ψP ψM a ≫ CommutingOperatorFamily₂ ψU ψP ψM b = CommutingOperatorFamily₂ ψU ψP ψM b ≫ CommutingOperatorFamily₂ ψU ψP ψM a := h a b

theorem good_ops (hU0 : ∀ w, Good ψU ψP ψM (cochainMapOfHom D (ψU w))) (hP0 : ∀ w i, i ≤ B.b + 1 → Good ψU ψP ψM (cochainMapOfHom D (ψP w i)))
    (hM0 : ∀ w i, i ≤ B.b → Good ψU ψP ψM (cochainMapOfHom D (ψM w i))) (a) : Good ψU ψP ψM (CommutingOperatorFamily₂ ψU ψP ψM a) := by
  rcases a with (w | w) | (⟨w, i⟩ | ⟨w, i⟩)
  · exact hU0 w
  · exact hP0 w _ le_rfl
  · exact good_lin _ _ (hP0 w i.val (by omega)) good_id
  · exact good_lin _ _ (hM0 w i.val (by omega)) (hP0 w _ le_rfl)
end

end ArtinGaloisProofs.sum3n
