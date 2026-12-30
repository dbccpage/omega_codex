import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.RelationModule.DifferenceBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.RelationModule.TrivialCokernelAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.RelationModule.FibreAtIdentity

namespace AbsoluteGrothendieck.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem augmentationKillsRelationCokernel_holds : augmentationKillsRelationCokernel p := by
  classical
  rintro X V h R f act ab b D U q ⟨hV, hP, -, hb, hF, hq⟩ r k
  have hWo := isOpen_comap_projection X hV
  have hab := isHom_comap_abelianisation X hP
  obtain ⟨m, c, hB⟩ := AbsoluteGrothendieck.W72.Th.th_bas hWo le_top hb
  set E := OpenGroupFoxCalculus.foxDerivation hB.2.1 (fun y => ab (X.pr y)) ⊤ c with hEd
  have hE : ∀ v ∈ V.comap X.pr, ∀ y, E (v * y) = E v + th p (ab (X.pr v)) • E y := fun v hv y =>
    OpenGroupFoxCalculus.D_crossed hB.2.1 hB hab hv trivial
  have hlc : ∀ (k : ℕ) (i : Fin (R + m)), IsLocallyConstant fun y => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (E y i) :=
    fun k i => (OpenGroupFoxCalculus.isLocallyConstant_foxDerivation hB.2.1 hB hab hWo k i).comp_continuous
      (f := fun y : X.Ph => (⟨y, trivial⟩ : (⊤ : Subgroup X.Ph))) (continuous_id.subtype_mk _)
  have hadd : ∀ v ∈ V.comap X.pr, ∀ w ∈ V.comap X.pr, ab (X.pr (v * w)) = ab (X.pr v) + ab (X.pr w) :=
    fun v hv w hw => OpenGroupFoxCalculus.abelianCoords_mul hab hv hw
  obtain ⟨lam, hl⟩ := acts_trivially_on_relation_cokernel (a := fun y => ab (X.pr y)) hE hlc X.gen (⟨0, by have := two_le_genus₃ X; omega⟩, 0)
    (fun y => (existsUnique_coset_cons hB y).exists) (exists_linearMap_fox_differences X hV hB hab) (eq_univ_of_isClosed_of_mul_gen X) q ((q k)⁻¹ * b r * q k)
    (inducedCosetDelta₂ _ _ hadd (q k))
  have hD : ∀ v : V.comap X.pr, lam (E v) = ∑ i, lam (Pi.single (Fin.castAdd m i) 1) * D v i := by
    let mu : (Fin R → padicIntMvPowerSeries p h) →ₗ[padicIntMvPowerSeries p h] padicIntMvPowerSeries p h :=
      ∑ i, lam (Pi.single (Fin.castAdd m i) 1) • LinearMap.proj i
    have hmu : ∀ z, mu z = ∑ i, lam (Pi.single (Fin.castAdd m i) 1) * z i := fun z => by
      simp [mu, LinearMap.sum_apply]
    have h1 : ∀ v ∈ V.comap X.pr, ∀ y ∈ V.comap X.pr, D (v * y) = D v + th p (ab (X.pr v)) • D y := hF.1
    intro v
    rw [← hmu]
    refine OpenGroupFoxCalculus.crossedMap_ext_of_basis hb (a := fun v : V.comap X.pr => ab (X.pr v)) (fun v w => hadd v v.2 w w.2)
      (fun k => OpenGroupFoxCalculus.isLocallyConstant_pi_fin (f := fun v : V.comap X.pr => fun j => PadicInt.toZModPow k (ab (X.pr v) j))
        fun j => (AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.isLocallyConstant_toZModPow₃ k).comp_continuous (hab j).1.domRestrict)
      (E1 := fun v => lam (E v)) (E2 := fun v => mu (D v)) (fun v w => ?_) (fun v w => ?_)
      (fun k => (isLocallyConstant_linearMap_quotient _ (hlc k) lam).comp_continuous continuous_subtype_val)
      (fun k => isLocallyConstant_linearMap_quotient _ (E := fun v : V.comap X.pr => D v) (hF.2.2.2.1 k) mu) (fun s => ?_) v
    · rw [Subgroup.coe_mul, hE v v.2, map_add, map_smul, smul_eq_mul]
    · rw [Subgroup.coe_mul, h1 v v.2 w w.2, map_add, map_smul, smul_eq_mul]
    · have h2 : D (b s) = Pi.single s 1 := by simpa using hF.2.1 s
      rw [hmu, h2, hEd, OpenGroupFoxCalculus.foxDerivation_basis]
      simp [Pi.single_apply]
  refine ⟨fun i => -lam (Pi.single (Fin.castAdd m i) 1), fun l => ?_⟩
  have hw : X.pr (q l * SenOperatorDepthTwo.w21_x X.gen * (q l)⁻¹) = 1 := by simp [projection_relator_eq_one X]
  have hwW : q l * SenOperatorDepthTwo.w21_x X.gen * (q l)⁻¹ ∈ V.comap X.pr := by
    rw [Subgroup.mem_comap, hw]; exact V.one_mem
  have hab1 : ab 1 = 0 := OpenGroupFoxCalculus.abelianCoords_one hP.2.2.1
  have e1 := hE _ hwW (q l)
  rw [inv_mul_cancel_right, hw, hab1, OpenGroupFoxCalculus.binomialMonomial_zero, one_smul] at e1
  have e2 := hl l
  rw [e1, add_sub_cancel_right, hD ⟨_, hwW⟩] at e2
  simp only [neg_mul, Finset.sum_neg_distrib]
  rw [e2, neg_sub]
  have e3 : q l * ((q k)⁻¹ * b r * q k) * (q k)⁻¹ = q l * (q k)⁻¹ * b r := by group
  show (if q l * ((q k)⁻¹ * b r * q k) * (q k)⁻¹ ∈ V.comap X.pr then
      th p (ab (X.pr (q l * ((q k)⁻¹ * b r * q k) * (q k)⁻¹))) else 0) -
    (if q l * (q k)⁻¹ ∈ V.comap X.pr then th p (ab (X.pr (q l * (q k)⁻¹))) else 0) = _
  rw [e3]
  by_cases hlk : l = k
  · subst hlk
    rw [mul_inv_cancel, one_mul, if_pos (b r).2, if_pos (one_mem _), if_pos rfl, map_one, hab1,
      OpenGroupFoxCalculus.binomialMonomial_zero]
  · have hn : q l * (q k)⁻¹ ∉ V.comap X.pr := fun h' => hlk ((hq (q l)).unique (by simp) h')
    rw [if_neg hn, if_neg fun h' => hn ((Subgroup.mul_mem_cancel_right _ (b r).2).mp h'), if_neg hlk,
      sub_zero]

theorem relation_module_properties (p : ℕ) [Fact p.Prime] : Rel_Cut p := relation_properties_of_cokernel_of_fibre p augmentationKillsRelationCokernel_holds relationFibreAtOne_holds

end
end AbsoluteGrothendieck.OpenSubgroupModule.Rel
