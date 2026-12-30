import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.ConvolutionOperator
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.FiniteCosets
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CosetRepsScalarAction
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

theorem reps_exists (n cc : ℕ) (hh : RamifiedHeckeFunction D c W0) :
    ∃ Rs : Finset (FiniteAdelicGL₁₁ D), (∀ x ∈ Rs, hh.h x ≠ 0) ∧ ∀ y, hh.h y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ LocalLevelProductSet D := by
  have h6 := ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc
  obtain ⟨R0, hR0⟩ := hh.cpt
  have hrep : ∀ t : FiniteAdelicGL₁₁ D, ∃ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D (LevelSubgroup D n cc) t Rs := fun t => by
    obtain ⟨Rs, h⟩ := ArtinGalois.Fam.repsEx_holds B D (LevelSubgroup D n cc) h6.2.1 h6.2.2 t
    exact ⟨Rs, h.1⟩
  choose Rt hRt using hrep
  let q : FiniteAdelicGL₁₁ D → FiniteAdelicGL₁₁ D ⧸ LevelSubgroup D n cc := fun y => (y : FiniteAdelicGL₁₁ D ⧸ LevelSubgroup D n cc)
  let T : Set (FiniteAdelicGL₁₁ D ⧸ LevelSubgroup D n cc) := q '' {y | hh.h y ≠ 0}
  have hfin : T.Finite := by
    refine ((R0.biUnion Rt).finite_toSet.image q).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨t, ht, u, hu, u', hu', e⟩ := hR0 y hy
    obtain ⟨x, ⟨hx, hxy⟩, -⟩ := (hRt t).2 y
      ⟨u, ArtinGaloisProofs.LocalLevelHeckeOperator.mem_levelSubgroup_of_mem_tameLevelSet D hu, u', ArtinGaloisProofs.LocalLevelHeckeOperator.mem_levelSubgroup_of_mem_tameLevelSet D hu', e⟩
    exact ⟨x, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨t, ht, hx⟩), QuotientGroup.eq.2 hxy⟩
  have hsel : ∀ a ∈ T, ∃ y, hh.h y ≠ 0 ∧ q y = a := fun a ⟨y, hy, e⟩ => ⟨y, hy, e⟩
  choose! sel hsel1 hsel2 using hsel
  have hloc : ∀ x y, hh.h x ≠ 0 → hh.h y ≠ 0 → x⁻¹ * y ∈ LevelSubgroup D n cc → x⁻¹ * y ∈ LocalLevelProductSet D := by
    intro x y hx hy hxy w
    refine ⟨fun hw => ArtinGaloisProofs.LocalLevelHeckeOperator.localComponent_mem_congruenceSubgroup_outsideP D hxy w hw, fun hw => ?_⟩
    rw [map_mul, map_inv, hh.supp x hx w hw, hh.supp y hy w hw, inv_one, one_mul]
  refine ⟨hfin.toFinset.image sel, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact hsel1 a (hfin.mem_toFinset.1 ha)
  · have hqy : q y ∈ T := ⟨y, hy, rfl⟩
    refine ⟨sel (q y), ⟨Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hqy),
      hloc _ y (hsel1 _ hqy) hy (QuotientGroup.eq.1 (hsel2 _ hqy))⟩, ?_⟩
    rintro z ⟨hz, hzy⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    have e : q (sel a) = q y := QuotientGroup.eq.2 (ArtinGaloisProofs.LocalLevelHeckeOperator.mem_levelSubgroup_of_mem_tameLevelSet D hzy)
    rw [hsel2 a (hfin.mem_toFinset.1 ha)] at e
    rw [e]

theorem latticeBaseChangeMap_scaledAction (r : Ql B.p) (g : PadicGeneralLinearProduct D) (hg : ∀ y ∈ DescendedBasicLattice c W0, (r • WeylModulePadicRepresentation (WFb W0) g) y ∈ DescendedBasicLattice c W0)
    (m : LatticeScalarExtension W0 (c := c)) :
    latticeBaseChangeMap W0 (scAct D (DescendedBasicLattice c W0) (Ql B.p) r g m) = r • WeylModulePadicRepresentation (WFb W0) g (latticeBaseChangeMap W0 m) := by
  unfold scAct
  rw [dif_pos hg]
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul a v =>
    show latticeBaseChangeMap W0 (a ⊗ₜ[c.O] (((r • WeylModulePadicRepresentation (WFb W0) g).restrictScalars c.O).restrict hg v)) = _
    simp only [latticeBaseChangeMap, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply, map_smul]
    rw [smul_comm r a]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

end ArtinGaloisProofs.CosetRepsScalarAction

theorem ArtinGalois.Fam.phiMatchesHeckeAlgebraAtPoint_holds : ArtinGalois.Fam.PhiMatchesHeckeAlgebraAtPoint := by
  unfold ArtinGalois.Fam.PhiMatchesHeckeAlgebraAtPoint
  intro B D c W0 n χ f _ cc U' Uw _ Mp _ _ σp k _ Φ hΦ hh ψ0 ψ hψ0 hψ
  obtain ⟨Rs, h1, h2⟩ := ArtinGaloisProofs.CosetRepsScalarAction.reps_exists n cc hh
  refine Rep.hom_ext (DFunLike.ext _ _ fun x => ?_)
  apply Subtype.ext
  funext g
  apply k.injective
  apply Subtype.ext
  show ((k ((Φ.hom (ψ0.hom x)).1 g) : WeylModuleTensorSpan (WFb W0)) : AmbientWeightTensorSpace (WFb W0)) = k ((ψ.hom (Φ.hom x)).1 g)
  refine (hΦ (ψ0.hom x) g).trans ?_
  rw [hψ Rs h1 h2 (Φ.hom x) g]
  rw [show (ψ0.hom x).1 g = _ from hψ0 Rs h1 h2 x g, map_sum, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [ArtinGaloisProofs.CosetRepsScalarAction.latticeBaseChangeMap_scaledAction _ _ (hh.integ y), map_smul, map_smul, Submodule.coe_smul, hΦ x (g * y),
    ArtinGaloisProofs.LocalLevelHeckeOperator.pPart_mul, map_mul]
  rfl
