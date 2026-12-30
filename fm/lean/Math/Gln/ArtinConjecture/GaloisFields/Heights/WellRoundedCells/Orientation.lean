import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.GeneralLinearGeometry
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.HermitianMatrixCells
set_option autoImplicit false
open NumberField Matrix ArithmeticGroupCohomology.PowerSubgroupHom
open scoped ComplexOrder
open ArithmeticGroupCohomology (GLq atC)
open UnitaryCusps.UnitarySymmetricSpace₂ (congruenceByInverse PosDefHermitianCell congruenceByInverse_one congruenceByInverse_mul normSq_det_mul_det_congruenceByInverse)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.CellActionOrientation
theorem pi_mem_powSubgroup {ι G : Type} [Finite ι] [Group G] {m : ℕ} (hG : ∀ g : G, g ∈ powSub G m) (x : ι → G) :
    x ∈ powSub (ι → G) m := by
  classical
  exact Subgroup.pi_mem_of_mulSingle_mem x fun i => map_mem_powSub (MonoidHom.mulSingle (fun _ => G) i) (hG (x i))
theorem powSub_eq (G : Type) [Group G] (m : ℕ) :
    powSub G m = Subgroup.closure (Set.range fun h : G => h ^ m) := by
  rw [powSub]
  congr 1
  ext x
  exact ⟨fun ⟨y, e⟩ => ⟨y, e.symm⟩, fun ⟨y, e⟩ => ⟨y, e.symm⟩⟩
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
def prodNormSqDet (h : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : ℝ := ∏ w, ‖(h w).val.det‖ ^ 2
def complexNormalisingFactor (h : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : ℝ := prodNormSqDet h ^ ((N * Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ))⁻¹
theorem prodNormSqDet_pos (h : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : 0 < prodNormSqDet h :=
  Finset.prod_pos fun _ _ => pow_pos (ArithmeticGroupCohomology.CMEmbeddingDeterminant.norm_det_pos _) 2
theorem prodNormSqDet_mul (a b : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : prodNormSqDet (a * b) = prodNormSqDet a * prodNormSqDet b := by
  simp only [prodNormSqDet, Pi.mul_apply, Units.val_mul, det_mul, norm_mul, mul_pow, Finset.prod_mul_distrib]
theorem complexNormalisingFactor_pos (h : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : 0 < complexNormalisingFactor h := Real.rpow_pos_of_pos (prodNormSqDet_pos h) _
theorem complexNormalisingFactor_one : complexNormalisingFactor (1 : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) = 1 := by simp [complexNormalisingFactor, prodNormSqDet]
theorem complexNormalisingFactor_mul (a b : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : complexNormalisingFactor (a * b) = complexNormalisingFactor a * complexNormalisingFactor b := by
  rw [complexNormalisingFactor, prodNormSqDet_mul, Real.mul_rpow (prodNormSqDet_pos a).le (prodNormSqDet_pos b).le]; rfl
theorem complexNormalisingFactor_pow (h : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : complexNormalisingFactor h ^ (N * Fintype.card (AutomorphicRepresentationsGL.CP E)) = prodNormSqDet h := by
  rcases Nat.eq_zero_or_pos (N * Fintype.card (AutomorphicRepresentationsGL.CP E)) with h0 | h0
  · rw [h0, pow_zero]
    rcases Nat.mul_eq_zero.1 h0 with rfl | h'
    · simp [prodNormSqDet]
    · have := Fintype.card_eq_zero_iff.1 h'
      simp [prodNormSqDet]
  · rw [complexNormalisingFactor, ← Nat.cast_mul, Real.rpow_inv_natCast_pow (prodNormSqDet_pos h).le h0.ne']
def complexCellAction (h : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) (Q : PosDefHermitianCell E N) : PosDefHermitianCell E N :=
  ⟨fun w => (complexNormalisingFactor h : ℂ) • congruenceByInverse (h w) (Q.1 w), fun w =>
    (ArithmeticGroupCohomology.CMEmbeddingDeterminant.posDef_conj (Q.2.1 w) _).smul (Complex.zero_lt_real.2 (complexNormalisingFactor_pos h)), by
      simp only [det_smul, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      rw [← pow_mul, ← Complex.ofReal_pow, complexNormalisingFactor_pow, prodNormSqDet, Complex.ofReal_prod, ← Finset.prod_mul_distrib,
        Finset.prod_congr rfl fun w _ => normSq_det_mul_det_congruenceByInverse (h w) (Q.1 w)]
      exact Q.2.2⟩
theorem complexCellAction_one (Q : PosDefHermitianCell E N) : complexCellAction 1 Q = Q := Subtype.ext (funext fun w => by
  show (complexNormalisingFactor (1 : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : ℂ) • congruenceByInverse 1 _ = _
  rw [complexNormalisingFactor_one, congruenceByInverse_one]; simp)
theorem complexCellAction_mul (a b : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) (Q : PosDefHermitianCell E N) : complexCellAction (a * b) Q = complexCellAction a (complexCellAction b Q) :=
  Subtype.ext (funext fun w => by
    show (complexNormalisingFactor (a * b) : ℂ) • congruenceByInverse (a w * b w) _ = (complexNormalisingFactor a : ℂ) • congruenceByInverse (a w) ((complexNormalisingFactor b : ℂ) • congruenceByInverse (b w) _)
    rw [complexNormalisingFactor_mul, congruenceByInverse_mul]
    simp only [congruenceByInverse, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.ofReal_mul])
theorem continuous_complexCellAction (h : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : Continuous (complexCellAction (E := E) (N := N) h) := by
  refine continuous_induced_rng.2 (continuous_pi fun w => ?_)
  have h0 : Continuous fun Q : PosDefHermitianCell E N => Q.1 w := (continuous_apply w).comp continuous_subtype_val
  have h1 : Continuous fun Q : PosDefHermitianCell E N => ((h w)⁻¹).valᴴ * Q.1 w * ((h w)⁻¹).val :=
    (continuous_const.matrix_mul h0).matrix_mul continuous_const
  exact h1.const_smul ((complexNormalisingFactor h : ℝ) : ℂ)
def complexCellHomeomorphHom : (AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) →* (PosDefHermitianCell E N ≃ₜ PosDefHermitianCell E N) := MonoidHom.mk' (fun h =>
  { toFun := complexCellAction h
    invFun := complexCellAction h⁻¹
    left_inv := fun Q => by rw [← complexCellAction_mul, inv_mul_cancel, complexCellAction_one]
    right_inv := fun Q => by rw [← complexCellAction_mul, mul_inv_cancel, complexCellAction_one]
    continuous_toFun := continuous_complexCellAction h
    continuous_invFun := continuous_complexCellAction h⁻¹ })
  fun a b => Homeomorph.ext fun Q => complexCellAction_mul a b Q
end ArtinGaloisProofs.CellActionOrientation
namespace ArtinGalois.RCt
open ArtinGaloisProofs.CellActionOrientation
theorem cell_orientation_holds : OrientationGL := by
  intro E _ _ _ N
  refine ⟨⟨fun γ => (complexCellHomeomorphHom (fun w => atC w γ)).continuous⟩, fun m hm γ => ?_⟩
  refine ⟨complexCellHomeomorphHom (fun w => atC w γ), ?_, fun x => rfl⟩
  rw [← powSub_eq]
  exact map_mem_powSub complexCellHomeomorphHom (pi_mem_powSubgroup (gl_mem hm) _)
end ArtinGalois.RCt
