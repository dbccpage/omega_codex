import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LevelInclusion
import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.InvertibleOperators
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.UnramifiedPlaces
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.Existence
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.Part04
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelMatchingDescent
open ArtinGalois.Fam

theorem map_fold {C D' : Type*} [Category C] [Category D'] (F : C ⥤ D') {X : C} {α : Type} (φ : α → (X ⟶ X))
    (l : List α) : F.map (l.foldr (fun a g => φ a ≫ g) (𝟙 X)) = l.foldr (fun a g => F.map (φ a) ≫ g) (𝟙 (F.obj X)) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem fmap_comm {C D' : Type*} [Category C] [Category D'] (F : C ⥤ D') {X Y Z W : C} {f : X ⟶ Y} {g : Y ⟶ W}
    {f' : X ⟶ Z} {g' : Z ⟶ W} (h : f ≫ g = f' ≫ g') : F.map f ≫ F.map g = F.map f' ≫ F.map g' := by
  rw [← F.map_comp, h, F.map_comp]

theorem smul_sub_smul_id_comp_comm {R : Type} [CommRing R] {X Y : CochainComplex (ModuleCat R) ℕ} (a : X ⟶ Y) (p : X ⟶ X)
    (p' : Y ⟶ Y) (h : p ≫ a = a ≫ p') (s t : R) : (s • p - t • 𝟙 X) ≫ a = a ≫ (s • p' - t • 𝟙 Y) := by
  rw [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp,
    Linear.comp_smul, h, Category.id_comp, Category.comp_id]

theorem smul_sub_smul_comp_comm {R : Type} [CommRing R] {X Y : CochainComplex (ModuleCat R) ℕ} (a : X ⟶ Y) (p q : X ⟶ X)
    (p' q' : Y ⟶ Y) (h : p ≫ a = a ≫ p') (h' : q ≫ a = a ≫ q') (s t : R) :
    (s • p - t • q) ≫ a = a ≫ (s • p' - t • q') := by
  rw [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp,
    Linear.comp_smul, h, h']

theorem inj_congr {R : Type} [CommRing R] {X : CochainComplex (ModuleCat R) ℕ} (g g' : X ⟶ X) (h : g = g') {i : ℕ}
    (S : Set (X.homology i)) (hg : Set.InjOn (HomologicalComplex.homologyMap g i).hom S) :
    Set.InjOn (HomologicalComplex.homologyMap g' i).hom S := h ▸ hg

theorem onto_congr {R : Type} [CommRing R] {X : CochainComplex (ModuleCat R) ℕ} (g g' : X ⟶ X) (h : g = g') {i : ℕ}
    (S : Set (X.homology i)) (hg : ∀ x ∈ S, ∃ y ∈ S, (HomologicalComplex.homologyMap g i).hom y = x) :
    ∀ x ∈ S, ∃ y ∈ S, (HomologicalComplex.homologyMap g' i).hom y = x := h ▸ hg

set_option maxHeartbeats 800000 in
theorem reduce (hN1 : LevIncl) (hN2 : FinCc) (hN3 : UCommP) : LevDownM2 := by
  intro B D c W0 C hyp226 hNS _ πU hπ n 𝔞 hO cc h1 h2 hM
  have hT := fun (w : PlaceOutsideLevel D n) (i : Fin D.N) =>
    (sphericalHeckeOperatorsExistAllBases_holds B D c W0 n 𝔞 cc h1 w.1 w.2).1 (i.val + 1) (by omega) (by omega)
  choose ψT hψT using hT
  have hU := fun (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}) => upOperatorsExistAllBases_holds B D c W0 n 𝔞 cc h1 w.1 w.2 (πU w) (hπ w)
  choose ψU hψU using hU
  have hP : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc,
      i ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ := by
    intro w i
    by_cases hi : i ≤ B.b + 1
    · obtain ⟨ψ, hψ⟩ := (positiveOperatorsExistAllBases_holds B D c W0 n 𝔞 cc h1 w.1 w.2).1 i hi
      exact ⟨ψ, fun _ => hψ⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose ψP hψP using hP
  have hMm : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc,
      i ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ := by
    intro w i
    by_cases hi : i ≤ B.b
    · obtain ⟨ψ, hψ⟩ := (positiveOperatorsExistAllBases_holds B D c W0 n 𝔞 cc h1 w.1 w.2).2.1 i hi
      exact ⟨ψ, fun _ => hψ⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose ψM hψM using hMm
  have hok : HasOperatorPropertiesAt W0 πU 𝔞 cc ψT ψU ψP ψM := ⟨hψT, hψU, hψP, hψM⟩
  obtain ⟨ψT', ψU', ψP', ψM', hok', hmat⟩ := hM
  obtain ⟨ι, ρ, l, l', e1, e2, hTi, hUi, hPi, hMi⟩ :=
    hN1 B D c W0 πU hπ n 𝔞 hO cc h1 h2 ψT ψU ψP ψM hok ψT' ψU' ψP' ψM' hok'
  obtain ⟨cU, cP, cM⟩ := hN3 B D c W0 πU hπ n 𝔞 cc h1 ψT ψU ψP ψM hok
  obtain ⟨cU', cP', cM'⟩ := hN3 B D c W0 πU hπ n 𝔞 (cc + 1) h2 ψT' ψU' ψP' ψM' hok'
  refine ⟨ψT, ψU, ψP, ψM, hok, ?_⟩
  let F := groupCohomology.cochainsFunctor (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (GL (Fin D.N) D.K)
  have hfin := fun k (hk : OpHyp D c W0 n 𝔞 k) => hN2 B D c W0 hyp226 hNS n 𝔞 hO k hk
  have hcomm : ∀ {k : ℕ} (u : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (CoefficientModuleCochains W0 n 𝔞 k ⟶ CoefficientModuleCochains W0 n 𝔞 k))
      (p m : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (CoefficientModuleCochains W0 n 𝔞 k ⟶ CoefficientModuleCochains W0 n 𝔞 k)),
      (∀ w w', u w ≫ u w' = u w' ≫ u w) → (∀ w w' i, i ≤ B.b + 1 → u w ≫ p w' i = p w' i ≫ u w) →
      (∀ w w' i, i ≤ B.b → u w ≫ m w' i = m w' i ≫ u w) →
      (∀ w j, InvertibleOperatorFamily u p (Sum.inl w) ≫ InvertibleOperatorFamily u p j = InvertibleOperatorFamily u p j ≫ InvertibleOperatorFamily u p (Sum.inl w)) ∧
      (∀ w j, InvertibleOperatorFamily u p (Sum.inl w) ≫ NilpotentOperatorFamily p m j = NilpotentOperatorFamily p m j ≫ InvertibleOperatorFamily u p (Sum.inl w)) := by
    intro k u p m hu hp hm
    refine ⟨fun w j => ?_, fun w j => ?_⟩
    · rcases j with w' | w'
      · exact fmap_comm F (hu w w')
      · exact fmap_comm F (hp w w' (B.b + 1) le_rfl)
    · rcases j with ⟨w', i⟩ | ⟨w', i⟩
      · exact (smul_sub_smul_id_comp_comm _ _ _ (fmap_comm F (hp w w' i.val (by omega))).symm _ _).symm
      · exact (smul_sub_smul_comp_comm _ _ _ _ _ (fmap_comm F (hm w w' i.val (by omega))).symm
          (fmap_comm F (hp w w' (B.b + 1) le_rfl)).symm _ _).symm
  obtain ⟨hc1, hc2⟩ := hcomm ψU ψP ψM cU cP cM
  obtain ⟨hc1', hc2'⟩ := hcomm ψU' ψP' ψM' cU' cP' cM'
  refine matches_down (InvertibleOperatorFamily ψU ψP) (NilpotentOperatorFamily ψP ψM) (InvertibleOperatorFamily ψU' ψP') (NilpotentOperatorFamily ψP' ψM') _ _ _ (F.map ι) (F.map ρ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hmat
  · rintro (w | w)
    · exact fmap_comm F (hUi w).1
    · exact fmap_comm F (hPi w (B.b + 1) le_rfl).1
  · rintro (⟨w, i⟩ | ⟨w, i⟩)
    · exact smul_sub_smul_id_comp_comm _ _ _ (fmap_comm F (hPi w i.val (by omega)).1) _ _
    · exact smul_sub_smul_comp_comm _ _ _ _ _ (fmap_comm F (hMi w i.val (by omega)).1) (fmap_comm F (hPi w (B.b + 1) le_rfl).1) _ _
  · rintro (w | w)
    · exact fmap_comm F (hUi w).2
    · exact fmap_comm F (hPi w (B.b + 1) le_rfl).2
  · rintro (⟨w, i⟩ | ⟨w, i⟩)
    · exact smul_sub_smul_id_comp_comm _ _ _ (fmap_comm F (hPi w i.val (by omega)).2) _ _
    · exact smul_sub_smul_comp_comm _ _ _ _ _ (fmap_comm F (hMi w i.val (by omega)).2) (fmap_comm F (hPi w (B.b + 1) le_rfl).2) _ _
  · rintro ⟨w, i⟩
    exact fmap_comm F (hTi w i).2
  · intro i
    have := hfin _ h2 i
    have : IsArtinian (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((LevelCochainComplex₃ D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1))).homology i) :=
      isArtinian_of_finite
    have e : F.map ρ ≫ F.map ι = l'.foldr (fun w g => InvertibleOperatorFamily ψU' ψP' (Sum.inl w) ≫ g) (𝟙 _) := by
      rw [← F.map_comp, e2, map_fold]; rfl
    exact inj_congr _ _ e.symm _ (fold_good (InvertibleOperatorFamily ψU' ψP') (NilpotentOperatorFamily ψP' ψM') Sum.inl hc1' hc2' i l').2
  · intro i
    have := hfin _ h1 i
    have : IsArtinian (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)).homology i) :=
      isArtinian_of_finite
    have e : F.map ι ≫ F.map ρ = l.foldr (fun w g => InvertibleOperatorFamily ψU ψP (Sum.inl w) ≫ g) (𝟙 _) := by
      rw [← F.map_comp, e1, map_fold]; rfl
    exact onto_congr _ _ e.symm _ (fold_onto (InvertibleOperatorFamily ψU ψP) (NilpotentOperatorFamily ψP ψM) Sum.inl hc1 hc2 i l)

end ArtinGaloisProofs.LevelMatchingDescent
