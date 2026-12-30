import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.DoubleCosetRepresentatives
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UOperatorLatticeComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.CohomologicalHeckeSystems (comp IsProd)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

theorem latticeBaseChangeMap_tmul_eq_smul (a : Ql B.p) (v : DescendedBasicLattice c W0) :
    latticeBaseChangeMap W0 (a ⊗ₜ[c.O] v) = a • (v : AmbientWeightTensorSpace (WFb W0)) := by
  simp [latticeBaseChangeMap]

theorem latticeBaseChangeMap_scaled_rep (r : Ql B.p) (g : PadicGeneralLinearProduct D) (h : ∀ x ∈ DescendedBasicLattice c W0, (r • WeylModulePadicRepresentation (WFb W0) g) x ∈ DescendedBasicLattice c W0)
    (m : LatticeScalarExtension W0 (c := c)) :
    latticeBaseChangeMap W0 (scAct D (DescendedBasicLattice c W0) (Ql B.p) r g m) = r • WeylModulePadicRepresentation (WFb W0) g (latticeBaseChangeMap W0 m) := by
  rw [ArtinGaloisProofs.UOperatorCommutation.scAct_eq _ _ _ _ h]
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul a v =>
    rw [LinearMap.baseChange_tmul, latticeBaseChangeMap_tmul_eq_smul, latticeBaseChangeMap_tmul_eq_smul, map_smul, smul_comm]
    rfl

variable {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}

theorem latticeBaseChangeMap_level_action (hT : TwIsAct (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1))
    (u : LevelSubgroup D n cc) (m : LatticeScalarExtension W0 (c := c)) :
    latticeBaseChangeMap W0 (twistedLevelRepAtPoint₂ W0 f cc u m) = (invNebentypusAtPoint f u.1 : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D u.1) (latticeBaseChangeMap W0 m) := by
  unfold twistedLevelRepAtPoint₂ twRep
  rw [dif_pos hT.2]
  show latticeBaseChangeMap W0 (twAct (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1) u m) = _
  rw [ArtinGaloisProofs.UOperatorCommutation.twAct_eq (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1) u (hT.1 u),
    LinearMap.smul_apply, map_smul]
  congr 1
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
    rw [LinearMap.baseChange_tmul, latticeBaseChangeMap_tmul_eq_smul, latticeBaseChangeMap_tmul_eq_smul, map_smul]
    rfl

theorem ops {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    (hlev : IsAdmissibleComparisonLevel W0 f cc U' Uw) {Mp : Type} [AddCommGroup Mp] [Module (Ql B.p) Mp]
    {σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp} {k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0)}
    {Φ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σp)}
    (hΦ : IsPhi W0 f cc U' σp k Φ) {w : RamanujanSelberg.Pl D.K} (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) (hw : D.LiesAbovePlaceSet₂ D.P w)
    {π : w.adicCompletion D.K}
    {ψ0 : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)}
    {ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σp) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σp)} {t : FiniteAdelicGL₁₁ D}
    (h0 : IsUpOperator D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) w π (zF W0 w π) ψ0)
    (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t) (hψ : IsHeckeOperatorOverRing D U' σp t ψ) :
    ψ0 ≫ Φ = (lowestWeightEigenvalue (basic D) ⟨w, hp⟩ π)⁻¹ • (Φ ≫ ψ) := by
  obtain ⟨hP, hU, hle, hnorm, hT⟩ := hlev
  obtain ⟨hπ, h0⟩ := h0
  obtain ⟨Rs, hR, hform, horb⟩ := reps_z hP hU hw hπ ht hle hnorm
  have hRt : ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n cc := fun x hx => by
    obtain ⟨a, ha, -, rfl⟩ := hform x hx
    rw [mul_inv_cancel_right]; exact hle ha
  have hsum := h0 t ht Rs hR hRt
  have hz : IsUniformiserDiagonalElement ⟨w, hp⟩ π (pPart D t) := ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht
  have hzF : zF (c := c) W0 w π =
      scAct D (DescendedBasicLattice c W0) (Ql B.p) (lowestWeightEigenvalue (basic D) ⟨w, hp⟩ π)⁻¹ (pPart D t) := by
    unfold zF
    rw [dif_pos hp, ArtinGaloisProofs.UOperatorCommutation.isZ_unique (Classical.epsilon_spec ⟨_, hz⟩) hz]
  have hpres := normalisedDiagonalPreservesLattice_holds D c W0 ⟨w, hp⟩ π (pPart D t) hw hπ hz
  refine Rep.hom_ext (DFunLike.ext _ _ fun x => ?_)
  apply Subtype.ext
  funext g
  apply k.injective
  apply Subtype.ext
  show ((k ((Φ.hom (ψ0.hom x)).1 g) : WeylModuleTensorSpan (WFb W0)) : AmbientWeightTensorSpace (WFb W0)) =
    k ((lowestWeightEigenvalue (basic D) ⟨w, hp⟩ π)⁻¹ • (ψ.hom (Φ.hom x)).1 g)
  refine (hΦ (ψ0.hom x) g).trans ?_
  rw [hψ (Φ.hom x) g, horb _ (fun y => (Φ.hom x).1 (g * y)) (fun u hu y => by
    show (Φ.hom x).1 (g * (y * u)) = (Φ.hom x).1 (g * y)
    rw [← mul_assoc]; exact (Φ.hom x).2 u hu (g * y))]
  rw [show (ψ0.hom x).1 g = _ from hsum x g, Finset.smul_sum, map_sum, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨a, ha, hneb, rfl⟩ := hform y hy
  rw [map_smul, Submodule.coe_smul, hΦ x (g * (a * t)), dif_pos (hRt _ hy), LinearMap.comp_apply, hzF,
    latticeBaseChangeMap_level_action hT, latticeBaseChangeMap_scaled_rep _ _ hpres]
  simp only [mul_inv_cancel_right, hneb, Units.val_one, one_smul, map_smul, ArtinGaloisProofs.LocalLevelHeckeOperator.pPart_mul, map_mul,
    Module.End.mul_apply]

end ArtinGaloisProofs.UOperatorLatticeComparison

namespace ArtinGalois.Fam

theorem phiMatchesUOperatorsAtPoint_holds : ArtinGalois.Fam.PhiMatchesUOperatorsAtPoint := by
  unfold ArtinGalois.Fam.PhiMatchesUOperatorsAtPoint
  intro B D c W0 n χ f _ cc U' Uw hlev Mp _ _ σp k _ Φ hΦ w hp hw π ψ0 ψ t h0 ht1 ht hψ
  exact ArtinGaloisProofs.UOperatorLatticeComparison.ops hlev hΦ hp hw h0 ⟨ht, fun v hv => Units.ext (ht1 v hv)⟩ hψ

end ArtinGalois.Fam
