import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisImplications
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.FiniteLevel
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.TwistedAction
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.IntegralStability
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory HomologicalComplex ArtinGalois.Fam ArtinGaloisProofs.CochainHomotopyLifting
open DworkFamily.St (Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeUnitHomotopy
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

theorem VRep_pPart_mem_descendedBasicLattice (h6 : LevelSubgroupOpenCompactAllBases) {g : FiniteAdelicGL₁₁ D} (hg : g ∈ LocalLevelProductSet D) :
    ∀ x ∈ DescendedBasicLattice c W0, WeylModulePadicRepresentation (WFb W0) (pPart D g) x ∈ DescendedBasicLattice c W0 :=
  descendedLatticeIntegralStableAllBases_holds B D c W0 _ (ArtinGaloisProofs.TwistedLevelAction.isIntegralAboveP_of_levelSubgroup (n := 0) (cc := 1) h6 le_rfl (ArtinGaloisProofs.LocalLevelHeckeOperator.mem_levelSubgroup_of_mem_tameLevelSet D hg))

def h0 (h6 : LevelSubgroupOpenCompactAllBases) : RamifiedHeckeFunction D c W0 where
  h g := if g ∈ LocalLevelProductSet D then 1 else 0
  supp g hg := by
    split_ifs at hg with h
    · exact fun w hw => (h w).2 hw
    · exact absurd rfl hg
  cpt := by
    refine ⟨{1}, fun g hg => ?_⟩
    split_ifs at hg with h
    · exact ⟨1, Finset.mem_singleton_self _, g, h, 1, (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).one_mem, by group⟩
    · exact absurd rfl hg
  binv g u u' hu hu' := by
    have h1 : u * g * u' ∈ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D ↔ g ∈ ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D := by
      rw [(ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).mul_mem_cancel_right hu', (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).mul_mem_cancel_left hu]
    exact if_congr h1 rfl rfl
  integ g x hx := by
    split_ifs with h
    · rw [OneMemClass.coe_one, one_smul]; exact VRep_pPart_mem_descendedBasicLattice h6 h x hx
    · rw [ZeroMemClass.coe_zero, zero_smul, LinearMap.zero_apply]; exact Submodule.zero_mem _

theorem scAct_one (A : Type) [CommRing A] [Algebra c.O A] :
    scAct D (DescendedBasicLattice c W0) A (1 : Ql B.p) (1 : PadicGeneralLinearProduct D) = LinearMap.id := by
  have h : ∀ x ∈ DescendedBasicLattice c W0, ((1 : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (1 : PadicGeneralLinearProduct D)) x ∈ DescendedBasicLattice c W0 := fun x hx => by
    rw [one_smul, map_one]; exact hx
  unfold scAct
  rw [dif_pos h]
  have e : (((1 : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (1 : PadicGeneralLinearProduct D)).restrictScalars c.O).restrict h = LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    show ((1 : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (1 : PadicGeneralLinearProduct D)) x.1 = x.1
    rw [one_smul, map_one]; rfl
  rw [e, LinearMap.baseChange_id]

theorem heckeOperator_unit_eq_id (h6 : LevelSubgroupOpenCompactAllBases) {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}
    (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
    (hψ : IsHeckeAlgebraOperator D c W0 n 𝔞 cc (h0 h6) ψ) : ψ = 𝟙 _ := by
  have h1 : (h0 (D := D) (c := c) (W0 := W0) h6).h 1 = 1 := if_pos (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).one_mem
  have := hψ {1} (fun x hx => by rw [Finset.mem_singleton.1 hx, h1]; exact one_ne_zero)
    (fun y hy => ⟨1, ⟨Finset.mem_singleton_self _, by
      rw [inv_one, one_mul]; by_contra h; exact hy (if_neg h)⟩, fun x hx => Finset.mem_singleton.1 hx.1⟩)
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext fun g => ?_)))
  refine (this f g).trans ?_
  rw [Finset.sum_singleton, h1, ArtinGaloisProofs.LocalLevelHeckeOperator.pPart_one, OneMemClass.coe_one, scAct_one, mul_one]
  rfl

end ArtinGaloisProofs.HeckeUnitHomotopy
