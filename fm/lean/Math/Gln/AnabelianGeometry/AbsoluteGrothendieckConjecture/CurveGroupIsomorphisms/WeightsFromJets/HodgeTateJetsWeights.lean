import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.HodgeTateJetsStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.WeightsFromJets.ActionRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.SufficientConditions.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.JetConditionStatements

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.WeightsFromJets
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
variable (p : ℕ) [Fact p.Prime]

theorem weight_hypotheses_of_hodgeTateJetHypothesesAt (hUp : Up_Cut) (hT : OpenSubgroupProPQuotientType p) (hZ : PuncturedLineInertia.ProPPadicPowers p) (hA : UniformWeights.AllP p (UniformWeights.cM p)) (hp : p ≠ 2)
    {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) {g n : ℕ} (α β : Fin g → π.ker) (x : Fin n → π.ker)
    (U : Subgroup π.ker) (hπ : Continuous π) (h1 : 1 ≤ n) (h3 : 3 ≤ 2 * g + n) (hP : PreAll α β x)
    (hMk : MkAll p π x) (hN : IsOpenNormalInExtension p π U) (hH : HodgeTateJetHypothesesAt p π x U) : HypW p π x U := by
  obtain ⟨EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, n1, y0, cb, tb0, ρ, hQ, hL0, hI0, hO, hG, hJ, hS0⟩ := hH
  refine ⟨EU, Γ1, E1, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π1, Q, q, n1, y0, cb, tb0,
    hQ, hL0, hI0, ?_, hS0⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hQ
  have := TowerChain.as_cpt p hπ
  have := TowerChain.as_cpt p q4
  obtain ⟨hpro, g1, α1, β1, y, u, hL, hI, hM, -⟩ := (hT π.ker g n α β x U h1 h3 hP hN.1).2.2 π1.ker q n1 cb tb0 q10 hL0
  obtain ⟨-, -, -, u4, -⟩ := (hUp p π.ker U hN.1).2 π1.ker q q10
  have hNn : (QuotientKernel q).Normal := ⟨fun m hm f => by
    obtain ⟨κ, -, hκ⟩ := u4 (MulAut.conjNormal (f : E)) (TowerChain.as_cont p π _) (TowerChain.as_iff p hN _)
    have h := (mem_quotientKernel_iff_mulAut_mem _ κ (TowerChain.as_iff p hN _) hκ m).1 hm
    rwa [show MulAut.conjNormal (f : E) m = f * m * f⁻¹ from Subtype.ext (by simp)] at h⟩
  have hy : ∀ b : Fin n1, y b ≠ 1 := fun b => (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max p hp hpro hM b).1
  let C : Set E1 := ⋃ b : Fin n1, ⋃ b' : Fin n1, ⋃ _ : b' ≠ b,
    {e : E1 | ∃ t : π1.ker, MulAut.conjNormal e (y b) ∈ Cyc (t * y b' * t⁻¹)}
  have hC : IsClosed C := by
    refine isClosed_iUnion_of_finite fun b => isClosed_iUnion_of_finite fun b' => isClosed_iUnion_of_finite fun _ => ?_
    have k1 : IsCompact ((fun a : π1.ker × π1.ker => a.1 * a.2 * a.1⁻¹) '' (Set.univ ×ˢ (Cyc (y b') : Set π1.ker))) :=
      (isCompact_univ.prod (Subgroup.isClosed_topologicalClosure _).isCompact).image (by fun_prop)
    have k2 : Continuous fun e : E1 => (MulAut.conjNormal e (y b) : π1.ker) := by
      refine continuous_induced_rng.2 ?_
      change Continuous fun e : E1 => e * (y b : E1) * e⁻¹
      fun_prop
    convert k1.isClosed.preimage k2 using 1
    ext e
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨(t, _), ⟨trivial, (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 ht⟩, by simp [mul_assoc]⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, h⟩
      refine ⟨t, (mem_cyc_conj_iff_conj_mem_cyc _ _ _).2 ?_⟩
      rw [← show t * w * t⁻¹ = MulAut.conjNormal e (y b) from h]
      simpa [mul_assoc] using hw
  let pr : E1 →* padicAbsGaloisGroup p := Γ1.subtype.comp π1
  have hpr : Continuous pr := continuous_subtype_val.comp q4
  obtain ⟨W0, hW0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hC.isCompact.image hpr).isClosed.isOpen_compl (by
      rintro ⟨e, he, h⟩
      simp only [C, Set.mem_iUnion] at he
      obtain ⟨b, b', hb, t, ht⟩ := he
      let f : π1.ker := ⟨e, Subtype.ext h⟩
      rw [show MulAut.conjNormal e (y b) = f * y b * f⁻¹ from Subtype.ext (by simp [f])] at ht
      exact hb (cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p hp hpro hM b' b t f _ (by simpa using hy b) ht (self_mem_procyclic _)).1)
  let W : Subgroup (padicAbsGaloisGroup p) := W0.toSubgroup
  have hWo : IsOpen (W : Set (padicAbsGaloisGroup p)) := W0.isOpen
  have hFr := CrossedProductExtension.InertiaSection.freeP_top_of_markSys p hM
  let H1 : Subgroup (padicInertiaSubgroup p) := ClosedSurfaceGroups.InertiaOfOpenSubgroup p (Γ1 ⊓ W)
  have h10 : H1 ≤ ClosedSurfaceGroups.InertiaOfOpenSubgroup p Γ1 := fun σ hσ => hσ.1
  have ho : IsOpen (H1 : Set (padicInertiaSubgroup p)) := ClosedSurfaceGroups.InertiaExtension.isOpen_inertiaOfOpenSubgroup p (q3.inter hWo)
  refine weightCondition_of_free_of_weights_zero_one p π1 ρ q4 hpro hFr hO hG (weights_zero_one_of_comp_inclusion p h10 ρ ho (hA H1 π1.ker _ g1 n1 α1 β1 y
    ⟨⟨hp, ho, hpro, hFr, inertia_action_comp_inclusion p h10 ρ (CrossedProductExtension.InertiaSection.inertia_action_of_overI p π1 ρ hO), inertia_action_condition_comp_inclusion_of_isOpen p h10 ρ ho hG⟩, hM, fun b => ?_⟩
    (hasHodgeTateMetabelianJets_comp_inclusion p h10 ρ ho hJ)))
  obtain ⟨uu, hu1, hu2⟩ := hZ π1.ker (y b) hpro
  refine ⟨uu, hu1, hu2, fun σ => ?_⟩
  obtain ⟨s, -, hs, hρ⟩ := hO
  obtain ⟨e, he⟩ := q7 (s (Subgroup.inclusion h10 σ))
  have hpe : pr (Q e) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := by
    rw [he]; exact hs _
  obtain ⟨t, ht⟩ := exists_conj_padicCyclotomicChar_power p hpro hMk hN.1 q10.1 hL hI (e : E) (MulAut.conjNormal (Q e))
    (fun v v' hv => Subtype.ext (by
      let v0 : EU := ⟨((v : π.ker) : E), (q2 _).2 v.2⟩
      rw [← q9 v' (e * v0 * e⁻¹) (by rw [hv]; rfl), MulAut.conjNormal_apply, ← q9 v v0 rfl, map_mul, map_mul, map_inv]))
    (hN.2 _) b
    (fun b' t ht => by
      by_contra hb
      refine hW0 (show pr (Q e) ∈ W by rw [hpe]; exact σ.2.2) ⟨Q e, ?_, rfl⟩
      simp only [C, Set.mem_iUnion]
      exact ⟨b, b', hb, t, ht⟩) uu hu1 hu2
  refine ⟨t, Subtype.ext ?_⟩
  have h2 := congrArg Subtype.val ht
  rw [← q8 e, show ((π1 (Q e) : Γ1) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) from hpe, he,
    MulAut.conjNormal_apply] at h2
  exact (hρ _ _).trans h2

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.WeightsFromJets
