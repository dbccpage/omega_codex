import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.RelatedElements
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.NaturalBasis
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.NaturalityAndBaseChange
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.StabilizerResolution
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainMatrixModelNaturality
open ArtinGalois.Fam ArtinGalois.Fam.FiniteModelHeckeGalois
open DworkFamily.St (Ql)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem main : FiniteModelNaturality := by
  unfold FiniteModelNaturality
  intro _ _ _ _ B D c W0 hyp226 _ n χ f hfin _ _ hev hle hunit
  have hiff : ∀ a : (chS f).range, a ∈ nonunits _ ↔ ‖(a : Ql B.p)‖ < 1 := fun a => by
    refine ⟨fun ha => lt_of_le_of_ne (hle a) fun h => ha (hunit a h), fun ha hu => ?_⟩
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h1 : ‖(a : Ql B.p)‖ * ‖(v : Ql B.p)‖ = 1 := by
      rw [← norm_mul, ← Subring.coe_mul, hv, Subring.coe_one, norm_one]
    have := mul_le_of_le_one_right (norm_nonneg (a : Ql B.p)) (hle v)
    linarith
  haveI hloc : IsLocalRing (chS f).range := IsLocalRing.of_nonunits_add fun a b ha hb => by
    rw [hiff] at ha hb ⊢
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max (a : Ql B.p) b) (max_lt ha hb)
  obtain ⟨c0, hc0⟩ := ArtinGaloisProofs.ProductLevelExistence.invNebentypusAtPoint_hom hfin hev
  refine ⟨c0, fun cc hcc => ?_⟩
  obtain ⟨hcc1, hm⟩ := hc0 cc hcc
  obtain ⟨w, hw, htf⟩ := hyp226
  have hTF : HasTorsionFreeLocalFactor (LevelSubgroup D n cc) := levelHasTorsionFreeFactor_holds D n cc w hw htf
  obtain ⟨r0, g0, hg0⟩ := double_coset_decomposition_holds B D (LevelSubgroup D n cc) (levelSubgroupOpenCompactAllBases_holds B D n cc hcc1).2.1 (levelSubgroupOpenCompactAllBases_holds B D n cc hcc1).2.2
  obtain ⟨r, g, hcov, hdis⟩ := ArtinGaloisProofs.NaturalModelLevels.reps (iK D) (LevelSubgroup D n cc) g0 hg0
  have hF := fun i : Fin r => levelStabiliserTypeFPInfinity_holds B D n cc (g i) hcc1 hTF
  choose Fr nn hcd using hF
  have hex := fun i : Fin r => ArtinGaloisProofs.HomComplexMatrixModel.exists_differential_inner_inverse (Fr i) (nn i) (hcd i)
  let εA : LevelSubgroup D n cc →* ((chS f).range)ˣ :=
    MonoidHom.mk' (fun u => Units.map (chS f).rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u.1)) fun u v =>
      Units.ext (Subtype.ext (by
        have h := congrArg Units.val (hm u.1 u.2 v.1 v.2)
        exact h))
  let act : LevelSubgroup D n cc →* PadicGeneralLinearProduct D :=
    MonoidHom.mk' (fun u => pPart D u.1) fun u v => by funext w; simp [pPart]
  have := (descendedLatticeFreeSpanning_holds D c W0).1
  have := (descendedLatticeFreeSpanning_holds D c W0).2.1
  have hp : ∀ u, ∀ x ∈ DescendedBasicLattice c W0, WeylModulePadicRepresentation (WFb W0) (act u) x ∈ DescendedBasicLattice c W0 := fun u x hx =>
    descendedLatticeIntegralStableAllBases_holds B D c W0 _ (ArtinGaloisProofs.TwistedLevelAction.isIntegralAboveP_of_levelSubgroup levelSubgroupOpenCompactAllBases_holds hcc1 u.2) x hx
  letI := imageRingAlgebra f
  let bb := (Module.Free.chooseBasis c.O (DescendedBasicLattice c W0)).reindex (Fintype.equivFin _)
  obtain ⟨M, hM⟩ := twNat (DescendedBasicLattice c W0) ((chS f).rangeRestrict.comp (algebraMap c.O (LevelWeightDiamondAlgebra D c n))) act hp εA bb
  let ρA := fun i : Fin r => M.comp (stabMap D (LevelSubgroup D n cc) (g i))
  let eA := (Algebra.TensorProduct.basis (chS f).range bb).equivFun
  have hMA := hM (chS f).range (RingHom.id _) (fun o => rfl) (fun u : LevelSubgroup D n cc => epsA f u.1)
    fun u => Units.ext rfl
  have heA : ∀ i γ x, eA (stabRep D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) (g i) γ x) =
      matRep (ρA i) (RingHom.id _) γ (eA x) := fun i γ x => hMA (stabMap D _ (g i) γ) x
  refine ⟨ArtinGaloisProofs.MatrixComplexDirectSum.rkS (partRank g Fr nn hex ρA), ArtinGaloisProofs.MatrixComplexDirectSum.dS (dI g Fr nn hex ρA),
    ArtinGaloisProofs.MatrixComplexDirectSum.dS_mul_dS_eq_zero _ (matrixModel_differential_mul_self g Fr nn hex ρA), ⟨Finset.univ.sup nn, fun i hi => Finset.sum_eq_zero fun j _ =>
      ArtinGaloisProofs.NaturalModelCochainIso.rk_gt (Fr j) (nn j) (hex j) (ρA j) (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ j)) hi)⟩,
    aC _ g hcov hdis Fr nn hex ρA (RingHom.id _) eA heA, bC _ g Fr nn hex ρA (RingHom.id _) eA heA,
    matrixModel_comparison_comp_homotopic_id _ g hcov hdis Fr nn hex ρA (RingHom.id _) eA heA, nonempty_homotopy_bC_comp_aC_id _ g hcov hdis Fr nn hex ρA (RingHom.id _) eA heA, ?_⟩
  intro R _ _ φR hφ ε hε
  let eR := (Algebra.TensorProduct.basis R bb).equivFun
  have hMR := hM R φR hφ (fun u : LevelSubgroup D n cc => ε u.1) fun u => hε u.1
  have heR : ∀ i γ x, eR (stabRep D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) (g i) γ x) =
      matRep (ρA i) φR γ (eR x) := fun i γ x => hMR (stabMap D _ (g i) γ) x
  let β : MaW D c (DescendedBasicLattice c W0) (chS f).range →+ MaW D c (DescendedBasicLattice c W0) R :=
    (LinearMap.rTensor (DescendedBasicLattice c W0) (bcO f φR hφ)).toAddMonoidHom
  have hb : ∀ x, eR (β x) = fun k => φR (eA x k) := fun x =>
    basis_nat (DescendedBasicLattice c W0) bb φR (bcO f φR hφ) (fun _ => rfl) hφ x
  have hβ : ∀ u x, β (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f) u x) =
      twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε u (β x) := fun u x => eR.injective (by
    refine (hb _).trans (Eq.trans ?_ (hMR u (β x)).symm)
    funext k
    refine (congrArg φR (congrFun (hMA u x) k)).trans ?_
    show φR (((M u).map (RingHom.id _) *ᵥ eA x) k) = ((M u).map φR *ᵥ eR (β x)) k
    rw [hb, RingHom.map_mulVec]
    rfl)
  refine ⟨aC _ g hcov hdis Fr nn hex ρA φR eR heR, bC _ g Fr nn hex ρA φR eR heR,
    matrixModel_comparison_comp_homotopic_id _ g hcov hdis Fr nn hex ρA φR eR heR, nonempty_homotopy_bC_comp_aC_id _ g hcov hdis Fr nn hex ρA φR eR heR, ?_⟩
  intro ΨA ΨR hΨ q v
  have h1 := hΨ q _ _ fun s z => aC_rel β hβ g Fr nn hex ρA φR eA heA eR heR hb hcov hdis q v s z
  exact bC_map_of_related β hβ g Fr nn hex ρA φR eA heA eR heR hb q _ _ fun s z => h1 s z

end ArtinGaloisProofs.CochainMatrixModelNaturality

theorem ArtinGalois.Fam.FiniteModelHeckeGalois.hecke_galois_model_naturality_holds : ArtinGalois.Fam.FiniteModelHeckeGalois.FiniteModelNaturality := ArtinGaloisProofs.CochainMatrixModelNaturality.main
