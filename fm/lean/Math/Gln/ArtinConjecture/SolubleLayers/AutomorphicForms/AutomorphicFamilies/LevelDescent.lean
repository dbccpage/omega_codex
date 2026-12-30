import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LevelGaloisAction
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LevelHomologicalAlgebra
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.QuotientCoefficients
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RamifiedPlaces
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryOperators.DistinctPlacesCommute
open ArtinGalois.Fam CategoryTheory ArtinGaloisProofs.LevelInclusion ArtinGaloisProofs.LevelMatchingDescent
open scoped Classical
set_option maxHeartbeats 1600000
noncomputable section
namespace ArtinSoluble.X.Fr
namespace LevelHomologicalAlgebra
variable {B : ArtinGalois.Fam.Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)}
  (op : OpHyp D c W0 n 𝔞 cc) (op' : OpHyp D c W0 n 𝔞 (cc + 1)) {ψ : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc} {ψ' : CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1)}

theorem I_comm (w : PlaceOutsideLevel D n) (h : IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 ψ)
    (h' : IsInverseCentralHeckeOperator D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1)) w.1 ψ') : ψ ≫ incl op op' = incl op op' ≫ ψ' := by
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_unif (D := D) w.1
  obtain ⟨t, ht⟩ := ArtinGaloisProofs.GaloisPOperator.loc_diag (D := D) w.1 (fun _ => π⁻¹) fun _ => inv_ne_zero (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ)
  obtain ⟨Rs, a, b, e⟩ := reps_off (n := n) op.2.1 (notP_of_G w.2) ht.2
  exact doubleCosetOp_comm₂ op op' a b e (h π hπ _ ht) (h' π hπ _ ht)

theorem H_comm {x} (h : IsHeckeAlgebraOperator D c W0 n 𝔞 cc x ψ) (h' : IsHeckeAlgebraOperator D c W0 n 𝔞 (cc + 1) x ψ') : ψ ≫ incl op op' = incl op op' ≫ ψ' := by
  obtain ⟨Rs, a, b⟩ := ArtinGaloisProofs.CosetRepsScalarAction.reps_exists n cc x
  apply Rep.hom_ext
  ext f g
  exact (h Rs a b f g).trans (h' Rs a b (levelInclusionLinear op op' f) g).symm

end LevelHomologicalAlgebra
open LevelHomologicalAlgebra

theorem LevMatch_holds : ArtinGalois.Fam.LevMatch := by
  intro B D c W0 C π hπ n 𝔞 cc ho op op' mat T I H U P M G hT hI hH hU hP hM hG
  choose T' hT' using fun (w : PlaceOutsideLevel D n) (i : Fin D.N) => (sphericalHeckeOperatorsExistAllBases_holds B D c W0 n 𝔞 _ op' w.1 w.2).1 (i.1 + 1) (Nat.succ_pos _) i.2
  choose I' hI' using fun w : PlaceOutsideLevel D n => (sphericalHeckeOperatorsExistAllBases_holds B D c W0 n 𝔞 _ op' w.1 w.2).2
  choose H' hH' using heckeAlgebraOperatorsExistAllBases_holds B D c W0 n 𝔞 _ op'
  choose U' hU' using fun w : {w // D.LiesAbovePlaceSet₂ D.P w} => upOperatorsExistAllBases_holds B D c W0 n 𝔞 _ op' w.1 w.2 (π w) (hπ w)
  choose P' hP' using fun (w : {w // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) i => guard_ex ((positiveOperatorsExistAllBases_holds B D c W0 n 𝔞 _ op' w.1 w.2).1 i)
  choose M' hM' using fun (w : {w // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) i => guard_ex ((positiveOperatorsExistAllBases_holds B D c W0 n 𝔞 _ op' w.1 w.2).2.1 i)
  choose G' hG' using fun γ h' => guard_ex fun h => gal_up op (hG γ h h') op'
  replace mat := mat T' I' H' U' P' M' G' hT' hI' hH' hU' hP' hM' fun γ h h' => (hG' γ h' h).1
  obtain ⟨cU, cP, cM⟩ := uCommP_holds B D c W0 π hπ n 𝔞 _ op' T' U' P' M' ⟨hT', hU', hP', hM'⟩
  have : Finite {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} := ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.subset ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub)
  have : Finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) := (openFin_holds B D c n 𝔞 ho).2
  have := (descendedLatticeFreeSpanning_holds D c W0).2.1
  have : Finite (LatticeCoefficientModule D c W0 n 𝔞) := Module.finite_of_finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
  have fin (k h i) : Finite ((LevelCochainComplex₃ D (LevelSubgroup D n k) (coefficientModuleRep D c W0 n 𝔞 k)).homology i) := ArtinGaloisProofs.LevelCohomologyFinite.finite_level D n k h i _ (coefficientModuleRep D c W0 n 𝔞 k)
  let F := groupCohomology.cochainsFunctor (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (GL (Fin D.N) D.K)
  obtain ⟨l, hl, gl⟩ := exists_list (fun w => cochainMapOfHom D (U' w)) fun a b => fmap_comm F (cU a b)
  let R : UProductDescentData op op' := ⟨π, hπ, U', hU', _, fun a => fold_last U' cU l a (hl a), l, hl⟩
  have iU (w) := fmap_comm F (U_comm op op' w.2 (hU w) (hU' w))
  have iP (w i h) := fmap_comm F (K_comm op op' w.2 _ (hP w i h).2 (hP' w i h).2)
  have iM (w i h) := fmap_comm F (K_comm op op' w.2 _ (hM w i h).2 (hM' w i h).2)
  have fc {Y} (h : ∀ w, U' w ≫ Y = Y ≫ U' w) := fold_comm (fun w => cochainMapOfHom D (U' w)) (cochainMapOfHom D Y) l fun w _ => fmap_comm F (h w).symm
  have nw (w Y) := distinctPlacesCommuteAllBases_holds B D c W0 n 𝔞 _ (U' w) Y w.1 op' (.inr (.inl ⟨w.2, _, hU' w⟩))
  refine descend mat (F.map (incl op op')) (F.map (uProductDescentHom R)) Sum.inl l (mono_cochains _ ⟨fun _ _ => incl_cancel op op'⟩) (fin _ op.2.1) (fin _ op'.2.1)
    ((F.map_comp _ _).symm.trans ((congrArg F.map (rho_incl R)).trans (map_fold F U' l))) ?_ ?_ ?_
  · rintro (w | w)
    exacts [⟨iU w, fun a => fmap_comm F (cU w a)⟩, ⟨iP w _ le_rfl, fun a => fmap_comm F (cP a w _ le_rfl).symm⟩]
  · rintro (⟨w, i⟩ | ⟨w, i⟩)
    · exact ⟨smul_sub_smul_id_comp_comm _ _ _ (iP w i i.is_le) _ _, fun a => smul_sub_smul_id_comp_comm _ _ _ (fmap_comm F (cP a w i i.is_le).symm) _ _⟩
    · exact ⟨smul_sub_smul_comp_comm _ _ _ _ _ (iM w i i.is_le) (iP w _ le_rfl) _ _,
        fun a => smul_sub_smul_comp_comm _ _ _ _ _ (fmap_comm F (cM a w i i.is_le).symm) (fmap_comm F (cP a w _ le_rfl).symm) _ _⟩
  · rintro (⟨w, i⟩ | w | x | w | ⟨w, i⟩ | ⟨w, i⟩ | ⟨γ, h, h'⟩)
    · exact ⟨fmap_comm F (T_comm op op' w.2 _ (hT w i) (hT' w i)),
        fc fun a => nw a _ (.inl ⟨w.1, fun e => notP_of_G w.2 (e ▸ a.2), .inl ⟨w.2, .inl ⟨_, Nat.succ_pos _, i.2, hT' w i⟩⟩⟩)⟩
    · exact ⟨fmap_comm F (I_comm op op' w (hI w) (hI' w)), fc fun a => nw a _ (.inl ⟨w.1, fun e => notP_of_G w.2 (e ▸ a.2), .inl ⟨w.2, .inr (hI' w)⟩⟩)⟩
    · exact ⟨fmap_comm F (H_comm op op' (hH x) (hH' x)), fc fun a => nw a _ (.inr ⟨x, hH' x⟩)⟩
    · exact ⟨iU w, fc (cU · w)⟩
    · exact ⟨iP w i i.is_le, fc (cP · w i i.is_le)⟩
    · exact ⟨iM w i i.is_le, fc (cM · w i i.is_le)⟩
    · exact ⟨cochains_comm _ _ _ _ (hG' γ h' h).2, gl _ (gal_perm op' (hG' γ h' h).1 hU')⟩

end ArtinSoluble.X.Fr
