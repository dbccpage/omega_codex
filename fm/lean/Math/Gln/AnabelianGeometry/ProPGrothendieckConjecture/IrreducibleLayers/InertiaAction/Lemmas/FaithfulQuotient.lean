import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.FaithfulQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.InertiaCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.OpenSubgroupLift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp

noncomputable section
namespace ProPGrothendieck.IR.J2
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem faithfulQuotientExists_holds : ProPGrothendieck.IR.J2.FaithfulQuotientExists := fun p _ Y Z => by
  have : Pf Z.E := {}
  have : Pf Y.Q := {}
  obtain ⟨χ, cχ, hχ⟩ := MarkedSurfaceGroups.hi_z Z
  simp only [h2_action_iff_forall_om_comp_eq_mul] at hχ
  have hK : IsClosed (Z.κ.ker : Set Z.E) := by
    have : (Z.κ.ker : Set Z.E) = ⋂ q, {e | Z.κ e q = q} := by ext e; simp [MulEquiv.ext_iff]
    rw [this]
    exact isClosed_iInter fun q => isClosed_eq ((continuous_kappa_uncurry Z).comp (Continuous.prodMk_left q)) continuous_const
  obtain ⟨E, _, _, _, m, ms, mk⟩ := CuspidalExtension.exists_profinite_quotient_ker_eq (Z.κ.ker ⊓ Z.pr.ker) inferInstance (hK.inter (isClosed_eq Z.con.2.2 continuous_const))
  let j : Y.Q →ₜ* E := m.comp ⟨Z.j, Z.con.1⟩
  have cj : ∀ e q, j (Z.κ e q) = m e * j q * (m e)⁻¹ := fun e q => (congrArg m (Z.inn e q).1).trans (by rw [map_mul, map_mul, map_inv]; rfl)
  have ij : Function.Injective j := (injective_iff_map_eq_one _).2 fun q h => NodalSurfaceGroup.as_center (proP_su_group Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf) fun s =>
    (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun ((kappa_j_eq_mulAut_conj Z q).symm.trans (mk.le h).1) s)).symm
  obtain ⟨B, _, _, _, π, πs, πk⟩ := CuspidalExtension.exists_profinite_quotient_ker_eq j.toMonoidHom.range ⟨by
    rintro _ ⟨q, rfl⟩ e
    obtain ⟨e, rfl⟩ := ms e
    exact ⟨_, cj e q⟩⟩ (isCompact_range j.continuous).isClosed
  obtain ⟨ψ, cψ, hψ⟩ := CurveSurfaceGroup.as_lift (π.comp m).toMonoidHom χ (π.comp m).continuous (πs.comp ms) cχ fun e o => by
    obtain ⟨q, z⟩ := πk.le (show m e ∈ _ from o)
    have : ∀ y, Z.κ e y = q * y * q⁻¹ := fun y => ij (by rw [cj, map_mul, map_mul, map_inv, ← z]; rfl)
    exact (hχ e 1).1 fun l l' _ _ => by simp [om, this]
  let S : CuspidalExtension.ProPSurfaceGroup p Y.g 0 Y.Q := ⟨Y.a, Y.b, Fin.elim0, Y.pro, by simpa [CuspidalExtension.rel, rel] using Y.sf.2.1, fun D _ _ o x y z r => by
    simpa [funext_iff] using Y.sf.2.2 D o x y (by simpa [CuspidalExtension.rel, rel] using r)⟩
  let M : CuspidalExtension.Mx ψ Y.g 0 Y.Q E := ⟨S, j, π, ij, πs, fun e => SetLike.ext_iff.1 πk e, ms.forall.2 fun e σ h => ⟨fun i => i.elim0, fun l l' _ _ => by
    obtain rfl : σ = Z.κ e := funext fun q => ij ((h q).trans (cj e q).symm)
    exact (hχ e _).2 (hψ e).symm l.toMonoidHom l'.toMonoidHom l.continuous l'.continuous⟩⟩
  exact ⟨{ B := B, F := Y.Q, E := E, χ := ψ, M := M, hy := by have := Y.sf.1; omega, ct := cψ }, m.toMonoidHom, m.continuous, ms, mk, ⟨.refl _, fun _ => rfl⟩,
    fun e => ⟨Z.κ e, fun y => (Z.inn e y).1, (hχ e _).2 (hψ e).symm⟩⟩
end ProPGrothendieck.IR.J2
