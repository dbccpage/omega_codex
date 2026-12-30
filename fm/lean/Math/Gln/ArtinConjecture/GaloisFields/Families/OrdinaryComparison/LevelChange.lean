import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.MinimalModels
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.OpenIdeals
import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryComparison.CochainNaturality
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.levelComparisonOfInclusion_holds : ArtinGalois.Fam.LevelComparisonOfInclusion := by
  unfold ArtinGalois.Fam.LevelComparisonOfInclusion ArtinGalois.Fam.SummandModelIndependentOfLevel
  intro hops hGS _ hFin hUC B D c W0 hyp226 hNS πU hπU n 𝔞 hO
  have hid : ArtinGalois.Fam.OpenId 𝔞 := (ArtinGalois.Fam.openFin_holds B D c n 𝔞 hO).1
  obtain ⟨-, -, h7, h8T, h8U, h8H, h8R, h8G, -⟩ := hops
  obtain ⟨c7, hc7⟩ := h7 B D c W0 n 𝔞 hid
  obtain ⟨c8, hc8⟩ := h8G B D c W0 n 𝔞 hid
  refine ⟨c7 + c8 + 1, fun cc hcc rk d dd t ht hM => ?_⟩
  have hop : ArtinGalois.Fam.OpHyp D c W0 n 𝔞 cc := ⟨hid, by omega, hc7 cc (by omega)⟩
  have hop' : ArtinGalois.Fam.OpHyp D c W0 n 𝔞 (cc + 1) := ⟨hid, by omega, hc7 (cc + 1) (by omega)⟩
  intro ψT' ψI' ψH' ψU' ψP' ψM' ψG' hT' hI' hH' hU' hP' hM' hG'
  let U := ArtinGalois.Fam.LevelSubgroup D n cc
  let ρc := ArtinGalois.Fam.coefficientModuleRep D c W0 n 𝔞 cc
  choose ψT hT using fun (w : ArtinGalois.Fam.PlaceOutsideLevel D n) (i : Fin D.N) =>
    (h8T B D c W0 n 𝔞 cc hop w.1 w.2).1 (i.val + 1) (by omega) (by omega)
  choose ψI hI using fun w : ArtinGalois.Fam.PlaceOutsideLevel D n => (h8T B D c W0 n 𝔞 cc hop w.1 w.2).2
  choose ψH hH using h8H B D c W0 n 𝔞 cc hop
  choose ψU hU using fun w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} => h8U B D c W0 n 𝔞 cc hop w.1 w.2 _ (hπU w)
  have eP : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ, i ≤ B.b + 1 →
      ArtinGalois.Fam.IsPositiveDiagonalOperator D U ρc w.1 i (ArtinGalois.Fam.positiveMonoidAction D c W0 n 𝔞) ψ := fun w i =>
    if h : i ≤ B.b + 1 then ((h8R B D c W0 n 𝔞 cc hop w.1 w.2).1 i h).imp fun ψ hψ _ => hψ
    else ⟨0, fun h' => absurd h' h⟩
  choose ψP hP using eP
  have eM : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ, i ≤ B.b →
      ArtinGalois.Fam.IsShiftedNegativeDiagonalOperator D U ρc w.1 i (ArtinGalois.Fam.positiveMonoidAction D c W0 n 𝔞) ψ := fun w i =>
    if h : i ≤ B.b then ((h8R B D c W0 n 𝔞 cc hop w.1 w.2).2.1 i h).imp fun ψ hψ _ => hψ
    else ⟨0, fun h' => absurd h' h⟩
  choose ψM hMm using eM
  have eG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : ArtinGalois.Fam.GalK D γ⁻¹), ∃ ψ, ∀ hγ : ArtinGalois.Fam.GalK D γ,
      ArtinGalois.Fam.IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' ψ := by
    intro γ hγ'
    by_cases hγ : ArtinGalois.Fam.GalK D γ
    · obtain ⟨φ, hφ⟩ := hc8 cc (by omega) hop γ hγ hγ' (hGS B D n cc γ hγ hop.2.1)
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨0, fun h' => absurd h' hγ⟩
  choose ψG hG using eG
  have hmat := hM ψT ψI ψH ψU ψP ψM ψG hT hI hH hU hP hMm (fun γ hγ hγ' => hG γ hγ' hγ)
  have hψ : ArtinGalois.Fam.HasOperatorPropertiesAt W0 πU 𝔞 cc ψT ψU ψP ψM := ⟨hT, hU, hP, hMm⟩
  have hψ' : ArtinGalois.Fam.HasOperatorPropertiesAt W0 πU 𝔞 (cc + 1) ψT' ψU' ψP' ψM' := ⟨hT', hU', hP', hM'⟩
  obtain ⟨cU, cP, cM⟩ := hUC B D c W0 πU hπU n 𝔞 cc hop ψT ψU ψP ψM hψ
  obtain ⟨cU', cP', cM'⟩ := hUC B D c W0 πU hπU n 𝔞 (cc + 1) hop' ψT' ψU' ψP' ψM' hψ'
  letI : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} :=
    (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.subset ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub)).fintype
  let l := (Finset.univ : Finset {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}).toList
  have hl : ∀ a, a ∈ l := fun a => Finset.mem_toList.2 (Finset.mem_univ a)
  let R : ArtinGaloisProofs.LevelInclusion.UProductDescentData hop hop' :=
    { πU := πU, hπU := hπU, ψU' := ψU', hψ := hU', Fd := l.foldr (fun w g => ψU' w ≫ g) (𝟙 _),
      hlast := fun a => ArtinGaloisProofs.LevelInclusion.fold_last ψU' cU' l a (hl a), l := l, hl := hl }
  let ι := ArtinGaloisProofs.LevelInclusion.incl hop hop'
  let ρ := ArtinGaloisProofs.LevelInclusion.uProductDescentHom R
  have hUc : ∀ w, ψU w ≫ ι = ι ≫ ψU' w := fun w => ArtinGaloisProofs.LevelInclusion.U_comm hop hop' w.2 (hU w) (hU' w)
  have hPc : ∀ w i, i ≤ B.b + 1 → ψP w i ≫ ι = ι ≫ ψP' w i :=
    fun w i hi => ArtinGaloisProofs.LevelInclusion.K_comm hop hop' w.2 i (hP w i hi).2 (hP' w i hi).2
  have hMc : ∀ w i, i ≤ B.b → ψM w i ≫ ι = ι ≫ ψM' w i :=
    fun w i hi => ArtinGaloisProofs.LevelInclusion.K_comm hop hop' w.2 (B.b + 1 + i) (hMm w i hi).2 (hM' w i hi).2
  have hrU : ∀ w, ψU' w ≫ ρ = ρ ≫ ψU w := fun w => ArtinGaloisProofs.LevelInclusion.rho_comm R (hUc w)
    (ArtinGaloisProofs.LevelInclusion.fold_comm ψU' _ l fun a _ => cU' w a)
  have hrP : ∀ w i, i ≤ B.b + 1 → ψP' w i ≫ ρ = ρ ≫ ψP w i := fun w i hi => ArtinGaloisProofs.LevelInclusion.rho_comm R (hPc w i hi)
    (ArtinGaloisProofs.LevelInclusion.fold_comm ψU' _ l fun a _ => (cP' a w i hi).symm)
  have hrM : ∀ w i, i ≤ B.b → ψM' w i ≫ ρ = ρ ≫ ψM w i := fun w i hi => ArtinGaloisProofs.LevelInclusion.rho_comm R (hMc w i hi)
    (ArtinGaloisProofs.LevelInclusion.fold_comm ψU' _ l fun a _ => (cM' a w i hi).symm)
  have e1 : ι ≫ ρ = l.foldr (fun w g => ψU w ≫ g) (𝟙 _) := by
    apply ArtinGaloisProofs.LevelInclusion.incl_cancel hop hop'
    rw [Category.assoc, ArtinGaloisProofs.LevelInclusion.rho_incl]
    exact (ArtinGaloisProofs.LevelInclusion.fold_incl ψU ψU' _ hUc l).symm
  have e2 : ρ ≫ ι = l.foldr (fun w g => ψU' w ≫ g) (𝟙 _) := ArtinGaloisProofs.LevelInclusion.rho_incl R
  let F := groupCohomology.cochainsFunctor (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (GL (Fin D.N) D.K)
  have hcomm : ∀ {k : ℕ} (u : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (ArtinGalois.Fam.CoefficientModuleCochains W0 n 𝔞 k ⟶ ArtinGalois.Fam.CoefficientModuleCochains W0 n 𝔞 k))
      (p m : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (ArtinGalois.Fam.CoefficientModuleCochains W0 n 𝔞 k ⟶ ArtinGalois.Fam.CoefficientModuleCochains W0 n 𝔞 k)),
      (∀ w w', u w ≫ u w' = u w' ≫ u w) → (∀ w w' i, i ≤ B.b + 1 → u w ≫ p w' i = p w' i ≫ u w) →
      (∀ w w' i, i ≤ B.b → u w ≫ m w' i = m w' i ≫ u w) →
      (∀ w j, ArtinGalois.Fam.InvertibleOperatorFamily u p (Sum.inl w) ≫ ArtinGalois.Fam.InvertibleOperatorFamily u p j = ArtinGalois.Fam.InvertibleOperatorFamily u p j ≫ ArtinGalois.Fam.InvertibleOperatorFamily u p (Sum.inl w)) ∧
      (∀ w j, ArtinGalois.Fam.InvertibleOperatorFamily u p (Sum.inl w) ≫ ArtinGalois.Fam.NilpotentOperatorFamily p m j = ArtinGalois.Fam.NilpotentOperatorFamily p m j ≫ ArtinGalois.Fam.InvertibleOperatorFamily u p (Sum.inl w)) := by
    intro k u p m hu hp hm
    refine ⟨fun w j => ?_, fun w j => ?_⟩
    · rcases j with w' | w'
      · exact ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hu w w')
      · exact ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hp w w' (B.b + 1) le_rfl)
    · rcases j with ⟨w', i⟩ | ⟨w', i⟩
      · exact (ArtinGaloisProofs.LevelMatchingDescent.smul_sub_smul_id_comp_comm _ _ _ (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hp w w' i.val (by omega))).symm _ _).symm
      · exact (ArtinGaloisProofs.LevelMatchingDescent.smul_sub_smul_comp_comm _ _ _ _ _ (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hm w w' i.val (by omega))).symm
          (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hp w w' (B.b + 1) le_rfl)).symm _ _).symm
  obtain ⟨hc1, hc2⟩ := hcomm ψU ψP ψM cU cP cM
  obtain ⟨hc1', hc2'⟩ := hcomm ψU' ψP' ψM' cU' cP' cM'
  refine ArtinGaloisProofs.CochainMapHeckeGaloisComparison.matches_up (ArtinGalois.Fam.InvertibleOperatorFamily ψU ψP) (ArtinGalois.Fam.NilpotentOperatorFamily ψP ψM) (ArtinGalois.Fam.InvertibleOperatorFamily ψU' ψP')
    (ArtinGalois.Fam.NilpotentOperatorFamily ψP' ψM') _ _ _ (F.map ι) (F.map ρ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hmat
  · rintro (w | w)
    · exact ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hUc w)
    · exact ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hPc w (B.b + 1) le_rfl)
  · rintro (⟨w, i⟩ | ⟨w, i⟩)
    · exact ArtinGaloisProofs.LevelMatchingDescent.smul_sub_smul_id_comp_comm _ _ _ (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hPc w i.val (by omega))) _ _
    · exact ArtinGaloisProofs.LevelMatchingDescent.smul_sub_smul_comp_comm _ _ _ _ _ (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hMc w i.val (by omega)))
        (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hPc w (B.b + 1) le_rfl)) _ _
  · rintro (w | w)
    · exact ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hrU w)
    · exact ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hrP w (B.b + 1) le_rfl)
  · rintro (⟨w, i⟩ | ⟨w, i⟩)
    · exact ArtinGaloisProofs.LevelMatchingDescent.smul_sub_smul_id_comp_comm _ _ _ (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hrP w i.val (by omega))) _ _
    · exact ArtinGaloisProofs.LevelMatchingDescent.smul_sub_smul_comp_comm _ _ _ _ _ (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hrM w i.val (by omega)))
        (ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hrP w (B.b + 1) le_rfl)) _ _
  · rintro (⟨w, i⟩ | w | h | w | ⟨w, j⟩ | ⟨w, j⟩ | γ)
    · exact ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (ArtinGaloisProofs.LevelInclusion.T_comm hop hop' w.2 (i.val + 1) (hT w i) (hT' w i))
    · exact ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (ArtinGaloisProofs.CochainMapHeckeGaloisComparison.comp_levelInclusion_comm hop hop' w.2 (hI w) (hI' w))
    · exact ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (ArtinGaloisProofs.CochainMapHeckeGaloisComparison.heckeOperator_comm_levelInclusion hop hop' h (hH h) (hH' h))
    · exact ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hUc w)
    · exact ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hPc w j.val (by omega))
    · exact ArtinGaloisProofs.LevelMatchingDescent.fmap_comm F (hMc w j.val (by omega))
    · exact ArtinGaloisProofs.CochainMapHeckeGaloisComparison.gal_comm hop hop' γ.1 γ.2.1 γ.2.2 (hG γ.1 γ.2.2 γ.2.1) (hG' γ.1 γ.2.1 γ.2.2)
  · intro i
    have := hFin B D c W0 hyp226 hNS n 𝔞 hO _ hop i
    have : IsArtinian (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((ArtinGalois.Fam.LevelCochainComplex₃ D (ArtinGalois.Fam.LevelSubgroup D n cc) (ArtinGalois.Fam.coefficientModuleRep D c W0 n 𝔞 cc)).homology i) :=
      isArtinian_of_finite
    have e : F.map ι ≫ F.map ρ = l.foldr (fun w g => ArtinGalois.Fam.InvertibleOperatorFamily ψU ψP (Sum.inl w) ≫ g) (𝟙 _) := by
      rw [← F.map_comp, e1, ArtinGaloisProofs.LevelMatchingDescent.map_fold]; rfl
    exact ArtinGaloisProofs.LevelMatchingDescent.inj_congr _ _ e.symm _ (ArtinGaloisProofs.LevelMatchingDescent.fold_good (ArtinGalois.Fam.InvertibleOperatorFamily ψU ψP) (ArtinGalois.Fam.NilpotentOperatorFamily ψP ψM) Sum.inl hc1 hc2 i l).2
  · intro i
    have := hFin B D c W0 hyp226 hNS n 𝔞 hO _ hop' i
    have : IsArtinian (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
        ((ArtinGalois.Fam.LevelCochainComplex₃ D (ArtinGalois.Fam.LevelSubgroup D n (cc + 1)) (ArtinGalois.Fam.coefficientModuleRep D c W0 n 𝔞 (cc + 1))).homology i) :=
      isArtinian_of_finite
    have e : F.map ρ ≫ F.map ι = l.foldr (fun w g => ArtinGalois.Fam.InvertibleOperatorFamily ψU' ψP' (Sum.inl w) ≫ g) (𝟙 _) := by
      rw [← F.map_comp, e2, ArtinGaloisProofs.LevelMatchingDescent.map_fold]; rfl
    exact ArtinGaloisProofs.LevelMatchingDescent.onto_congr _ _ e.symm _
      (ArtinGaloisProofs.LevelMatchingDescent.fold_onto (ArtinGalois.Fam.InvertibleOperatorFamily ψU' ψP') (ArtinGalois.Fam.NilpotentOperatorFamily ψP' ψM') Sum.inl hc1' hc2' i l)
