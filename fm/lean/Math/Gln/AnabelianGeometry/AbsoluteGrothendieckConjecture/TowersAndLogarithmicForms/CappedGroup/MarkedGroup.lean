import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.QuotientWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.FillingHypotheses

namespace AbsoluteGrothendieck.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace GmDat
variable (D : GmDat p)

def cappedProjectionHom : D.U →* D.gm_Q := QuotientGroup.mk' D.gm_K

theorem continuous_cappedProjectionHom : Continuous D.cappedProjectionHom := QuotientGroup.continuous_mk
theorem cappedProjectionHom_surjective : Function.Surjective D.cappedProjectionHom := QuotientGroup.mk'_surjective _

theorem cappedProjectionHom_action (σ : D.cappedInertiaSubgroup₂) (z : D.U) : D.cappedProjectionHom (D.restrictedInertiaAction₂ σ z) = D.gm_ρY σ (D.cappedProjectionHom z) :=
  (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_rho_mk D.restrictedInertiaAction₂ _ D.y _ D.gm_S σ z).symm

theorem cappedGroup_action_properties : openSubgroupHomologyHodgeTate p D.cappedInertiaSubgroup₂ D.gm_Q D.gm_ρY ∧ (∀ d ∈ GaloisEigenclassElements p D.restrictedInertiaAction₂, D.cappedProjectionHom d ∈ GaloisEigenclassElements p D.gm_ρY) ∧
    (OnlyWeightsZeroOne p D.restrictedInertiaAction₂ → OnlyWeightsZeroOne p D.gm_ρY) := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.g1q_main D.cappedInertiaSubgroup₂ D.U D.restrictedInertiaAction₂ D.gm_Q D.gm_ρY D.cappedProjectionHom D.continuous_cappedProjectionHom D.cappedProjectionHom_surjective D.cappedProjectionHom_action D.restrictedInertiaAction_marked_hypotheses.1

theorem gm_hkill : ∀ b, b ∉ Set.range (Fin.castSucc : Fin D.m → Fin (D.m + 1)) → D.cappedProjectionHom (D.y b) = 1 := by
  intro b hb
  exact (QuotientGroup.eq_one_iff _).2 ((AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_N_mem D.y D.gm_S _).2 fun W _ _ hW => hW b hb)

theorem cappedGroup_marked_hypotheses : MarkedGaloisHypotheses p D.cappedInertiaSubgroup₂ D.gm_Q D.gm_ρY (fun j => D.cappedProjectionHom (D.αU j)) (fun j => D.cappedProjectionHom (D.βU j))
    (fun a => D.cappedProjectionHom (D.y (Fin.castSucc a))) := by
  refine AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_transfer D.restrictedInertiaAction₂ D.gm_ρY D.cappedProjectionHom D.continuous_cappedProjectionHom D.cappedProjectionHom_surjective D.cappedProjectionHom_action D.αU D.βU D.y Fin.castSucc
    (Fin.strictMono_castSucc) (by have := D.hm; omega) (by have := D.hm; omega) D.restrictedInertiaAction_marked_hypotheses D.cappedGroup_action_properties.1
    (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_rho_act D.restrictedInertiaAction₂ _ D.y _ D.gm_S) D.gm_hkill ?_
  intro P _ _ _ t0 h00 h0x z hz
  have hz' : z ∈ D.gm_K := (QuotientGroup.eq_one_iff z).1 hz
  exact (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_N_mem D.y D.gm_S z).1 hz' t0.ker (h00 {1}) inferInstance fun b hb => h0x b hb

theorem gm_hWY : OnlyWeightsZeroOne p D.gm_ρY := D.cappedGroup_action_properties.2.2 (weights_zero_one_restrict_action D.cappedInertiaSubgroup_le₂ D.ρU D.hWU)

def padicMulLeftHom (a : ℤ_[p]) : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p] :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft a)

theorem continuous_padicMulLeftHom (a : ℤ_[p]) : Continuous (padicMulLeftHom a) :=
  continuous_ofAdd.comp ((continuous_const.mul continuous_id).comp continuous_toAdd)

theorem atCusp_cappedProjectionHom : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p D.gm_ρY (D.cappedProjectionHom (D.y D.e1.castSucc)) := by
  obtain ⟨e, hec, he1, heσ⟩ := D.hAt0
  obtain ⟨a, ha⟩ := exists_padicHom_eq_of_mem_procyclic e hec _ he1 D.he1
  have hmem : ∀ b, (e.comp (padicMulLeftHom a)) b ∈ D.U := by
    intro b
    have h1 : (e.comp (padicMulLeftHom a)) (Multiplicative.ofAdd 1) = (D.y D.e1.castSucc : D.X.F) := by
      simp [padicMulLeftHom, ha]
    have := padicHom_apply_mem_procyclic (e.comp (padicMulLeftHom a)) (hec.comp (continuous_padicMulLeftHom a)) _ h1 (Multiplicative.toAdd b)
    exact procyclic_le_of_isClosed₂ (Subgroup.isClosed_of_isOpen _ D.hU) (D.y D.e1.castSucc).2 this
  let eU : Multiplicative ℤ_[p] →* D.U := (e.comp (padicMulLeftHom a)).codRestrict D.U hmem
  have heU : Continuous eU := (hec.comp (continuous_padicMulLeftHom a)).subtype_mk _
  refine ⟨D.cappedProjectionHom.comp eU, D.continuous_cappedProjectionHom.comp heU, ?_, fun τ => ?_⟩
  · show D.cappedProjectionHom (eU (Multiplicative.ofAdd 1)) = _
    congr 1
    apply Subtype.ext
    simp [eU, padicMulLeftHom, ha]
  · rw [← D.cappedProjectionHom_action]
    show D.cappedProjectionHom _ = D.cappedProjectionHom (eU _)
    congr 1
    apply Subtype.ext
    have hX : ∀ σ : D.X.H0, Continuous (D.X.ρ σ) := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_cont D.X.ρ D.X.hyp.1.2.2.2.2.1
    let τ' : D.X.H0 := ⟨τ, D.hH1 (D.cappedInertiaSubgroup_le₂ τ.2)⟩
    have hh := padicHom_eq_of_apply_one_eq ((D.X.ρ τ').toMonoidHom.comp e) (e.comp (padicMulLeftHom (inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p))))
      ((hX τ').comp hec) (hec.comp (continuous_padicMulLeftHom _)) (by
        show D.X.ρ τ' (e (Multiplicative.ofAdd 1)) = e (padicMulLeftHom _ (Multiplicative.ofAdd 1))
        rw [he1, heσ τ']
        simp [padicMulLeftHom]
        rfl) a
    show ((D.ρU (Subgroup.inclusion D.cappedInertiaSubgroup_le₂ τ) (D.y D.e1.castSucc) : D.U) : D.X.F) = e (padicMulLeftHom a _)
    rw [D.hρU]
    change D.X.ρ τ' _ = _
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hh
    rw [← ha, hh]
    show e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p) * a)) = e (Multiplicative.ofAdd (a * inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p)))
    rw [mul_comm]

end GmDat
end
end AbsoluteGrothendieck.CrossedProductTowers.GM
