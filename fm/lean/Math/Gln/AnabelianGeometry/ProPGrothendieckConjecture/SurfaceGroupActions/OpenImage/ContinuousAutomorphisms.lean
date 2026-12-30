import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.UnitAutomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PlaceValues

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions.A AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
section
variable {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p)
theorem innerAutomorphismUnit_injective : Function.Injective (innerAutomorphismUnit : Y.Q → (meM Y.Q)ˣ) := by
  refine (injective_iff_map_eq_one _).2 fun q h => ?_
  refine (NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (proP_su_group Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.2.2 q fun s => ?_
  have h2 : q * s * q⁻¹ = s := by rw [← innerAutomorphismUnit_apply, h]; rfl
  rw [mul_inv_eq_iff_eq_mul] at h2; exact h2.symm
theorem unitsToMulAut_injective : Function.Injective (meK : (meM Y.Q)ˣ → MulAut Y.Q) := fun _ _ h =>
  Units.ext (endomorphism_coe_injective (funext fun x => DFunLike.congr_fun h x))
theorem totallyDisconnectedSpace_units_meM : TotallyDisconnectedSpace (meM Y.Q)ˣ :=
  ⟨isTotallyDisconnected_of_image (f := fun e : (meM Y.Q)ˣ => (meF e.1 : Y.Q → Y.Q)) (isEmbedding_meF.continuous.comp Units.continuous_val).continuousOn
    (fun _ _ k => Units.ext (endomorphism_coe_injective k)) (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
def continuousAutGaloisAction : Ac Y :=
  haveI := continuousMul_meM_of_equicontinuous (endomorphismsEquicontinuous_of_proP (proP_su_group Y) Y.sf)
  haveI := compactSpace_meM_of_equicontinuous (endomorphismsEquicontinuous_of_proP (proP_su_group Y) Y.sf)
  haveI := totallyDisconnectedSpace_units_meM Y
  { E := (meM Y.Q)ˣ × padicAbsGaloisGroup p
    j := (MonoidHom.inl _ _).comp innerAutomorphismUnit
    κ := meK.comp (MonoidHom.fst _ _)
    pr := MonoidHom.snd _ _
    con := ⟨continuous_innerAutomorphismUnit.prodMk continuous_const, fun _ _ h => innerAutomorphismUnit_injective Y (congrArg Prod.fst h), continuous_snd⟩
    inn := fun e q => ⟨Prod.ext (Units.ext (endomorphism_coe_injective (funext fun x => by
      change meF e.1.1 q * x * (meF e.1.1 q)⁻¹ = meF e.1.1 (q * meF (e.1⁻¹).1 x * q⁻¹)
      rw [map_mul, map_mul, map_inv, endomorphism_unit_apply_inv_apply]))) (show (1 : padicAbsGaloisGroup p) = e.2 * 1 * e.2⁻¹ by group), rfl⟩ }
variable {Y}
theorem continuous_action_uncurry (Z : Ac Y) : Continuous fun x : Z.E × Y.Q => Z.κ x.1 x.2 :=
  have := Z.con.1
  (Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff.2 (by
    simp only [Function.comp_def, fun e q => (Z.inn e q).1]; fun_prop)
def actionEndomorphismUnit (Z : Ac Y) (e : Z.E) : (meM Y.Q)ˣ :=
  unitOfContinuousMulAut (Z.κ e) ((continuous_action_uncurry Z).comp (continuous_const.prodMk continuous_id)) (by
    have : Continuous (Z.κ e⁻¹) := (continuous_action_uncurry Z).comp (continuous_const.prodMk continuous_id)
    rwa [map_inv] at this)
theorem meK_actionUnit_eq_kappa (Z : Ac Y) (e : Z.E) : meK (actionEndomorphismUnit Z e) = Z.κ e := rfl
theorem continuous_actionUnit (Z : Ac Y) : Continuous (actionEndomorphismUnit Z) := by
  refine Units.continuous_iff.2 ⟨continuous_of_continuous_meF_apply fun x => (continuous_action_uncurry Z).comp (continuous_id.prodMk continuous_const), continuous_of_continuous_meF_apply fun x => ?_⟩
  have : Continuous fun e : Z.E => Z.κ e⁻¹ x := (continuous_action_uncurry Z).comp (continuous_inv.prodMk continuous_const)
  simp only [map_inv] at this
  exact this
end
theorem ua_holds₂ : UniversalActionExists := by
  intro p _ Y
  refine ⟨continuousAutGaloisAction Y, fun c σ hc => ⟨(unitOfContinuousMulAut c hc (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := c.toEquiv) hc), σ), ⟨rfl, rfl⟩,
    fun e h => Prod.ext (unitsToMulAut_injective Y h.1) h.2⟩, fun Z => ?_⟩
  let u : Z.E →* (meM Y.Q)ˣ := .mk' (actionEndomorphismUnit Z) fun e f => unitsToMulAut_injective Y (by rw [map_mul, meK_actionUnit_eq_kappa, meK_actionUnit_eq_kappa, meK_actionUnit_eq_kappa, map_mul])
  exact ⟨u.prod Z.pr, (continuous_actionUnit Z).prodMk Z.con.2.2, fun _ => ⟨rfl, rfl⟩⟩
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
