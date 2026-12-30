import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.ConjugatorsNearOne
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.TreeStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements

namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem stab_main_atEveryPrime : StabilityStepAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM c H hHo hH hk V hV hcV
  have hP : ProP p F := hM.1.2.2.1
  by_cases hc1 : c = 1
  · obtain ⟨H', h1, h2, h3, -⟩ := hM.1.2.2.2.2.2 V hV
    exact ⟨H', h1, h2, h3, fun σ _ => ⟨1, fun l _ => by rw [hc1, map_one, one_mul]⟩⟩
  obtain ⟨c0, hm, hc0⟩ := (DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p F g n α β x hP hM.2.1).1 c hc1
  obtain ⟨e, he, rfl, -⟩ := exists_padicInt_hom_range_cyc p hP c
  obtain ⟨H', h1, h2, h3⟩ := exists_conjugator_mem_near_one p ρ hM.1.2.1 hM.1.2.2.2.2.1 e he hc0
    (mem_procyclic_of_conj_eq p hP hM.2.1 e he hm hc1 hc0) V.normalCore V.normalCore_normal (isOpen_normalCore_of_isOpen₄ V hV)
  refine ⟨H ⊓ H', by rw [Subgroup.coe_inf]; exact hHo.inter h1, inf_le_left.trans hH,
    fun σ hσ => mulAut_mem_iff_of_inv_mul_mem V.normalCore_le _ (h3 σ hσ.2).1, fun σ hσ => ?_⟩
  obtain ⟨t, ht⟩ := hk σ hσ.1
  obtain ⟨u, hu⟩ := CuspWeights.cyc_range p e he t _ (ht ▸ grp_self _)
  obtain ⟨s, hs, hu⟩ := (h3 σ hσ.2).2 t u hu
  refine ⟨u, fun l hl => ?_⟩
  have := hom_padicPower_mul p (V.isClosed_of_isOpen hV) hl e he 1 hcV u
  rw [mul_one] at this
  rw [hu, isHom_conj_eq p hl (V.normalCore_le hs) this.1, this.2]

theorem cyclotomicActionWeightOne_holds_atEveryPrime : CyclotomicActionWeightOne₂AtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM c hm ⟨e, he, he1, H, hHo, hH, hχ⟩ W hWn hWo y ⟨t, hy⟩
  have hP : ProP p F := hM.1.2.2.1
  subst he1
  obtain ⟨H', h1, h2, h3⟩ := exists_conjugator_mem_near_one p ρ hM.1.2.1 hM.1.2.2.2.2.1 e he (grp_self _)
    (mem_procyclic_of_conj_eq p hP hM.2.1 e he hm hm.1 (grp_self _)) W hWn hWo
  have hyy : y ∈ Cyc (t * e (Multiplicative.ofAdd 1) * t⁻¹) ⊓ W := hy ▸ grp_self y
  obtain ⟨a, ha⟩ := CuspWeights.cyc_range p e he t y hyy.1
  refine ⟨H ⊓ H', 1, by rw [Subgroup.coe_inf]; exact hHo.inter h1, inf_le_left.trans hH,
    fun σ hσ => mulAut_mem_iff_of_inv_mul_mem le_rfl _ (h3 σ hσ.2).1, one_ne_zero, fun σ hσ =>
      ⟨inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p), ?_, fun l hl => ?_⟩⟩
  · rw [zpow_one]
    congr 1
    exact (map_one (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] (σ : padicInertiaSubgroup p))).symm
  · obtain ⟨t', ht'⟩ := hχ σ hσ.1
    obtain ⟨s, hs, hu⟩ := (h3 σ hσ.2).2 t' _ ht'
    have h4 := grp_loc_ext p (ρ σ) (hM.1.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)) e he _ s hu a
    have h5 := hom_padicPower_mul p (W.isClosed_of_isOpen hWo) hl ((MulAut.conj t).toMonoidHom.comp e)
      ((continuous_const.mul he).mul continuous_const) a (by
        change t * e _ * t⁻¹ ∈ W
        rw [← ha]; exact hyy.2) (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))
    change t * e _ * t⁻¹ ∈ W ∧ l (t * e _ * t⁻¹) = _ * l (t * e _ * t⁻¹) at h5
    have hw : t * (t⁻¹ * ρ σ t * s) * t⁻¹ ∈ W := hWn.conj_mem _ (W.mul_mem ((h3 σ hσ.2).1 t) hs) t
    rw [ha, ← h5.2, ← isHom_conj_eq p hl hw h5.1, map_mul, map_mul, map_inv, h4]
    congr 1
    group

end

end AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
