import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.CommutingOperators.OperatorFamily
set_option autoImplicit false
set_option maxHeartbeats 400000
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.sum3n
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}

theorem ne_P_G {w w' : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) (hw' : D.LiesAbovePlaceSet₂ D.P w') : w' ≠ w := by
  rintro rfl
  obtain ⟨v, hv, h⟩ := hw'
  exact hw ⟨v, Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv), h⟩

theorem ne_R_G {w w' : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) (hw' : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w') : w' ≠ w := by
  rintro rfl
  obtain ⟨v, hv, h⟩ := hw'
  exact hw ⟨v, Or.inr hv, h⟩

theorem ne_P_R {w w' : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) (hw' : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w') : w' ≠ w := by
  rintro rfl
  exact ArtinGaloisProofs.CochainHomotopyLifting.not_mem_both_place_sets D n w' hw hw'

section
variable (h9 : OperatorsAtDistinctPlacesCommute (B := B)) (h11 : PositiveOperatorsCommute) (hop : OpHyp D c W0 n 𝔞 cc)
  {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K}
  {ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))}
  {ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))}
  (hU : ∀ w, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (πU w) (normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (πU w)) (ψU w))
  (hP : ∀ w (i : ℕ), i ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψP w i))
  (hM : ∀ w (i : ℕ), i ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψM w i))
include hU in
theorem atU (w) : IsLocalOperatorOnDomain D c W0 n 𝔞 cc w.1 (ψU w) := Or.inr (Or.inl ⟨w.2, πU w, hU w⟩)
include hP in
theorem atP (w) (i : ℕ) (hi : i ≤ B.b + 1) : IsLocalOperatorOnDomain D c W0 n 𝔞 cc w.1 (ψP w i) := Or.inr (Or.inr ⟨w.2, Or.inl ⟨i, hP w i hi⟩⟩)
include hM in
theorem atM (w) (i : ℕ) (hi : i ≤ B.b) : IsLocalOperatorOnDomain D c W0 n 𝔞 cc w.1 (ψM w i) :=
  Or.inr (Or.inr ⟨w.2, Or.inr (Or.inl ⟨i, hM w i hi⟩)⟩)

include h9 hop in
theorem c9 {ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)} {w w' : RamanujanSelberg.Pl D.K}
    (hψ : IsLocalOperatorOnDomain D c W0 n 𝔞 cc w ψ) (hψ' : IsLocalOperatorOnDomain D c W0 n 𝔞 cc w' ψ') (hne : w' ≠ w) : ψ ≫ ψ' = ψ' ≫ ψ :=
  h9 D c W0 n 𝔞 cc ψ ψ' w hop hψ (Or.inl ⟨w', hne, hψ'⟩)

include h9 hop hU hP hM in
theorem good_G {w0 : RamanujanSelberg.Pl D.K} (hw0 : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w0)
    {ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (hψ : IsLocalOperatorOnDomain D c W0 n 𝔞 cc w0 ψ) : Good ψU ψP ψM (cochainMapOfHom D ψ) :=
  good_cmap_of_comm ψ (fun w => c9 h9 hop hψ (atU hU w) (ne_P_G hw0 w.2))
    (fun w i hi => c9 h9 hop hψ (atP hP w i hi) (ne_R_G hw0 w.2))
    (fun w i hi => c9 h9 hop hψ (atM hM w i hi) (ne_R_G hw0 w.2))

include h9 hop hU hP hM in
theorem good_H {hh : RamifiedHeckeFunction D c W0}
    {ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (hψ : IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ) : Good ψU ψP ψM (cochainMapOfHom D ψ) :=
  good_cmap_of_comm ψ (fun w => (h9 D c W0 n 𝔞 cc (ψU w) ψ w.1 hop (atU hU w) (Or.inr ⟨hh, hψ⟩)).symm)
    (fun w i hi => (h9 D c W0 n 𝔞 cc (ψP w i) ψ w.1 hop (atP hP w i hi) (Or.inr ⟨hh, hψ⟩)).symm)
    (fun w i hi => (h9 D c W0 n 𝔞 cc (ψM w i) ψ w.1 hop (atM hM w i hi) (Or.inr ⟨hh, hψ⟩)).symm)

include h9 hop hU hP hM in
theorem good_U (w0) : Good ψU ψP ψM (cochainMapOfHom D (ψU w0)) :=
  good_cmap_of_comm _ (fun w => by
      by_cases h : w = w0
      · subst h; rfl
      · exact c9 h9 hop (atU hU w0) (atU hU w) (fun e => h (Subtype.ext e)))
    (fun w i hi => c9 h9 hop (atU hU w0) (atP hP w i hi) (ne_P_R w0.2 w.2))
    (fun w i hi => c9 h9 hop (atU hU w0) (atM hM w i hi) (ne_P_R w0.2 w.2))

include h9 h11 hop hU hP hM in
theorem good_R {w0 : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}}
    {ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (hψ : IsLocalOperatorOnDomain D c W0 n 𝔞 cc w0.1 ψ) (hb : IsPositiveOperatorAt D c W0 n 𝔞 cc w0.1 ψ) : Good ψU ψP ψM (cochainMapOfHom D ψ) :=
  good_cmap_of_comm _ (fun w => c9 h9 hop hψ (atU hU w) (ne_P_R w.2 w0.2).symm)
    (fun w i hi => by
      by_cases h : w = w0
      · subst h
        exact h11 B D c W0 n 𝔞 cc ψ (ψP w i) w.1 hop w.2 hb (Or.inl ⟨i, hP w i hi⟩)
      · exact c9 h9 hop hψ (atP hP w i hi) (fun e => h (Subtype.ext e)))
    (fun w i hi => by
      by_cases h : w = w0
      · subst h
        exact h11 B D c W0 n 𝔞 cc ψ (ψM w i) w.1 hop w.2 hb (Or.inr (Or.inl ⟨i, hM w i hi⟩))
      · exact c9 h9 hop hψ (atM hM w i hi) (fun e => h (Subtype.ext e)))
end

end ArtinGaloisProofs.sum3n
