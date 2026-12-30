import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part05.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
open PadicSections.B PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G ProPGrothendieck.FreeCase
open PadicSections.G.ArtinSchreierPicard (PicardTorsionBasis)
theorem KC_holds : FreeCase.TorsionBasesCyclotomicTwist := by
  intro p hp k F _ _ _ _ _ _ C B m c hB
  obtain ⟨⟨ξ, z⟩, -⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p k (RatFunc k) (AlgebraicClosure (RatFunc k)) ∅
  obtain ⟨ff, ke⟩ := isFunField_and_exists_comparison c completeCurveMapsFreeValues_holds m
  refine ⟨?_, fun w b h => ?_⟩
  · obtain ⟨T⟩ := Pf.tb_holds₂ p k C (Or.inl inferInstance) ff (Nat.cast_ne_zero.2 hp.out.ne_zero)
    exact ⟨_, ((kuE k C).toAddMonoidHom.comp T.b).codRestrict _ fun v => (exists_pow_smul_norm_le_one v).elim fun n o => isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, pow_pos hp.1.pos n, (map_nsmul ..).symm.trans ((kuE k C).map_eq_zero_iff.2 ((T.ker _).2 o))⟩,
      (hB ..).2 ⟨fun v => Subtype.ext_iff.trans ((kuE k C).map_eq_zero_iff.trans (T.ker v)), fun x n o => (T.rng ((kuE k C).symm x) n ((map_nsmul ..).symm.trans ((kuE k C).symm.map_eq_zero_iff.2 (congrArg Subtype.val o)))).imp fun v q => Subtype.ext ((kuE k C).eq_symm_apply.1 q)⟩⟩
  obtain ⟨h, h'⟩ := (hB ..).1 h
  let T : PicardTorsionBasis p k C := ⟨w, (kuE k C).symm.toAddMonoidHom.comp ((AddSubgroup.subtype _).comp b), fun v => (kuE k C).symm.map_eq_zero_iff.trans (Subtype.ext_iff.symm.trans (h v)), fun x n o =>
    have q : p ^ n • kuE k C x = 0 := (map_nsmul ..).symm.trans ((kuE k C).map_eq_zero_iff.2 o)
    (h' ⟨_, isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, pow_pos hp.1.pos n, q⟩⟩ n (Subtype.ext q)).imp fun v e => (kuE k C).symm_apply_eq.2 (congrArg Subtype.val e)⟩
  obtain ⟨e, K⟩ := ke ξ z T
  refine ⟨e, fun a s hs v v' y o ⟨E, r, r1, r2, r3⟩ => Subtype.ext ((kuE k C).symm.injective ?_)⟩
  have l z (o : z ∈ C) : a.1.1 z ∈ C := hs ⟨z, o⟩ ▸ Subtype.prop _
  obtain ⟨S, hS⟩ := exists_restriction_aut_of_stable a l fun z o => a.1.1.symm_apply_eq.2 ((hs (s.symm ⟨z, o⟩)).trans (congrArg Subtype.val (s.apply_symm_apply _))).symm ▸ Subtype.prop _
  obtain rfl : s = S.σ := RingEquiv.ext fun z => Subtype.ext ((hs z).symm.trans (hS z))
  obtain rfl : r = HPlace.push S := funext fun W => Subtype.ext (r1 W)
  refine .trans ?_ (congrArg T.b ((injective_comparison_and_mem_iff_range e c).1 ((comparison_aut_eq_cyclotomic_smul_action c K a S hs v).trans ((congrArg (_ • ·) ((g_mv c c l _ _).1 o)).trans (map_smul (th e) _ v').symm))))
  rw [← map_torsion_basis_eq_matrix_apply Pf.tm_holds₂, r3]
  exact congrArg (Pic.push S <| (kuE k C).symm ·) r2.symm
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
