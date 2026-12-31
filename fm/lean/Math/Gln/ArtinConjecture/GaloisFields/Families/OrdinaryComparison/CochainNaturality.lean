import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.LevelLoweringReduction
import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.LevelInclusion
import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.MinimalModels
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.OperatorExistence
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.AdelicExtension
import Gln.ArtinConjecture.GaloisFields.Families.FactorPermutation.Main
import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.HeckeConvolution
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainMapHeckeGaloisComparison
open ArtinGalois.Fam

section alg
variable {R : Type} [CommRing R]

theorem matches_up {P X X' : CochainComplex (ModuleCat R) ℕ} {ι κ Ω : Type}
    (U : ι → (X ⟶ X)) (N : κ → (X ⟶ X)) (U' : ι → (X' ⟶ X')) (N' : κ → (X' ⟶ X'))
    (opP : Ω → (P ⟶ P)) (opX : Ω → (X ⟶ X)) (opX' : Ω → (X' ⟶ X')) (a : X ⟶ X') (b : X' ⟶ X)
    (haU : ∀ j, U j ≫ a = a ≫ U' j) (haN : ∀ k, N k ≫ a = a ≫ N' k)
    (hbU : ∀ j, U' j ≫ b = b ≫ U j) (hbN : ∀ k, N' k ≫ b = b ≫ N k)
    (haO : ∀ ω, opX ω ≫ a = a ≫ opX' ω)
    (hinj : ∀ i, Set.InjOn (HomologicalComplex.homologyMap (a ≫ b) i).hom (InvertibleNilpotentSummand X ι κ U N i))
    (hsurj : ∀ i, ∀ x ∈ InvertibleNilpotentSummand X' ι κ U' N' i, ∃ y ∈ InvertibleNilpotentSummand X' ι κ U' N' i,
      (HomologicalComplex.homologyMap (b ≫ a) i).hom y = x)
    (hM : Matches P X ι κ U N Ω opP opX) : Matches P X' ι κ U' N' Ω opP opX' := by
  obtain ⟨f, hf, hh⟩ := hM
  have hmem : ∀ i x, (HomologicalComplex.homologyMap f i).hom x ∈ InvertibleNilpotentSummand X ι κ U N i := fun i x => by
    rw [← (hf i).2]; exact ⟨x, rfl⟩
  refine ⟨f ≫ a, fun i => ⟨?_, ?_⟩, fun ω => ?_⟩
  · intro x y hxy
    rw [ArtinGaloisProofs.LevelMatchingDescent.homologyMap_comp_apply, ArtinGaloisProofs.LevelMatchingDescent.homologyMap_comp_apply] at hxy
    refine (hf i).1 (hinj i (hmem i x) (hmem i y) ?_)
    rw [ArtinGaloisProofs.LevelMatchingDescent.homologyMap_comp_apply, ArtinGaloisProofs.LevelMatchingDescent.homologyMap_comp_apply, hxy]
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [ArtinGaloisProofs.LevelMatchingDescent.homologyMap_comp_apply]
      exact ArtinGaloisProofs.LevelMatchingDescent.part3_map U N U' N' a haU haN i _ (hmem i x)
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := hsurj i x hx
      have hby : (HomologicalComplex.homologyMap b i).hom y ∈ LinearMap.range (HomologicalComplex.homologyMap f i).hom := by
        rw [(hf i).2]; exact ArtinGaloisProofs.LevelMatchingDescent.part3_map U' N' U N b hbU hbN i y hy
      obtain ⟨z, hz⟩ := hby
      refine ⟨z, ?_⟩
      rw [ArtinGaloisProofs.LevelMatchingDescent.homologyMap_comp_apply, ArtinGaloisProofs.LevelMatchingDescent.homologyMap_comp_apply, hz]
  · obtain ⟨H⟩ := hh ω
    refine ⟨(Homotopy.ofEq (Category.assoc _ _ _).symm).trans ((H.compRight a).trans (Homotopy.ofEq ?_))⟩
    rw [Category.assoc, Category.assoc, haO]

theorem cochainsMap_naturality_endomorphism {G : Type} [Group G] {A A' : Rep R G} (f : G →* G) (φ : Rep.res f A ⟶ A) (φ' : Rep.res f A' ⟶ A')
    (ι : A ⟶ A') (h : ∀ x, ι.hom.toLinearMap (φ.hom.toLinearMap x) = φ'.hom.toLinearMap (ι.hom.toLinearMap x)) :
    groupCohomology.cochainsMap f φ ≫ (groupCohomology.cochainsFunctor R G).map ι =
      (groupCohomology.cochainsFunctor R G).map ι ≫ groupCohomology.cochainsMap f φ' := by
  apply HomologicalComplex.hom_ext
  intro i
  ext x
  funext y
  exact h _

end alg

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}

theorem comp_levelInclusion_comm (hop : OpHyp D c W0 n 𝔞 cc) (hop' : OpHyp D c W0 n 𝔞 (cc + 1)) {w : RamanujanSelberg.Pl D.K}
    (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) {ψ : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc}
    {ψ' : CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1)}
    (h : IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w ψ)
    (h' : IsInverseCentralHeckeOperator D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1)) w ψ') :
    ψ ≫ ArtinGaloisProofs.LevelInclusion.incl hop hop' = ArtinGaloisProofs.LevelInclusion.incl hop hop' ≫ ψ' := by
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_unif (D := D) w
  have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
  have ht := ArtinGaloisProofs.OperatorSupportExpansion.isLocAt_diagonal_loc w (fun _ : Fin D.N => π⁻¹) (fun _ => inv_ne_zero hπ0)
  obtain ⟨Rs, hR, hR', hRt⟩ := ArtinGaloisProofs.LevelInclusion.reps_off (n := n) hop.2.1 (ArtinGaloisProofs.LevelInclusion.notP_of_G hw) ht.2
  exact ArtinGaloisProofs.LevelInclusion.doubleCosetOp_comm₂ hop hop' hR hR' hRt (h π hπ _ ht) (h' π hπ _ ht)

theorem heckeOperator_comm_levelInclusion (hop : OpHyp D c W0 n 𝔞 cc) (hop' : OpHyp D c W0 n 𝔞 (cc + 1)) (hh : RamifiedHeckeFunction D c W0)
    {ψ : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc} {ψ' : CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1)}
    (h : IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ) (h' : IsHeckeAlgebraOperator D c W0 n 𝔞 (cc + 1) hh ψ') :
    ψ ≫ ArtinGaloisProofs.LevelInclusion.incl hop hop' = ArtinGaloisProofs.LevelInclusion.incl hop hop' ≫ ψ' := by
  obtain ⟨Rs, hR⟩ := ArtinGaloisProofs.HeckeConvolutionHomotopy.exists_valid (@levelSubgroupOpenCompact_holds B) hh
  apply Rep.hom_ext
  ext f g
  show (Rep.fn D ψ f).1 g = (Rep.fn D ψ' ((ArtinGaloisProofs.LevelInclusion.incl hop hop').hom.toLinearMap f)).1 g
  rw [h Rs hR.1 hR.2, h' Rs hR.1 hR.2]
  exact Finset.sum_congr rfl fun x _ => by rw [ArtinGaloisProofs.LevelInclusion.incl_apply]

theorem gal_comm (hop : OpHyp D c W0 n 𝔞 cc) (hop' : OpHyp D c W0 n 𝔞 (cc + 1)) (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ)
    (hγ' : GalK D γ⁻¹)
    {φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶
      FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    {φ' : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1))) ⟶
      FuR D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1))}
    (h : IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ) (h' : IsGalOpI D c W0 n 𝔞 (cc + 1) γ hγ hγ' φ') :
    galMapI D c W0 n 𝔞 cc γ hγ' φ ≫
        (groupCohomology.cochainsFunctor (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (GL (Fin D.N) D.K)).map (ArtinGaloisProofs.LevelInclusion.incl hop hop') =
      (groupCohomology.cochainsFunctor (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (GL (Fin D.N) D.K)).map (ArtinGaloisProofs.LevelInclusion.incl hop hop') ≫
        galMapI D c W0 n 𝔞 (cc + 1) γ hγ' φ' := by
  obtain ⟨a, ha⟩ := (adUniqEx_holds B D γ hγ).1
  obtain ⟨P, hPm, hP⟩ := (permUniqEx_holds B D c W0 γ hγ).1
  have key : ∀ f, (ArtinGaloisProofs.LevelInclusion.incl hop hop').hom.toLinearMap (φ.hom.toLinearMap f) =
      φ'.hom.toLinearMap ((ArtinGaloisProofs.LevelInclusion.incl hop hop').hom.toLinearMap f) := by
    intro f
    apply Subtype.ext
    funext g
    rw [← ArtinGaloisProofs.GaloisOperatorOnForms.gA_gA_symm_apply a γ g]
    rw [ArtinGaloisProofs.LevelInclusion.incl_apply, h a P hP ha.1 ha.2 hPm, h' a P hP ha.1 ha.2 hPm, ArtinGaloisProofs.LevelInclusion.incl_apply]
  exact cochainsMap_naturality_endomorphism (gK D γ⁻¹ hγ') φ φ' (ArtinGaloisProofs.LevelInclusion.incl hop hop') key

end ArtinGaloisProofs.CochainMapHeckeGaloisComparison
