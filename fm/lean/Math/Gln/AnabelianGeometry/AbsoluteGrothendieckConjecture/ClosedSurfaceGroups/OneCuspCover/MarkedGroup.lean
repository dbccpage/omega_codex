import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspCover.LiftedAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.JetStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.OneCuspCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.DepthThreeHigherOrderDivision AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble AbsoluteGrothendieck.InertiaProjectiveLifting
  AbsoluteGrothendieck.InertiaProjectiveLifting.Lift Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  (ρ : H0 →* MulAut F) {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph]
  [CompactSpace Ph] [T2Space Ph] [TotallyDisconnectedSpace Ph] {g : ℕ} (gen : Fin g × Fin 2 → Ph)
  (pr : Ph →* F) (e : Multiplicative ℤ_[p] →* Ph) (hpre : SurfaceFreeCoverData p ρ gen pr e)

include hpre in
theorem exists_lifted_action_cyclotomic (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hPF : ProP p F) :
    ∃ ρt : H0 →* MulAut Ph, isJointlyContinuousAction p H0 Ph ρt ∧ (∀ (σ : H0) (v : Ph), pr (ρt σ v) = ρ σ (pr v)) ∧
      ∀ σ : H0, ρt σ (w21_x gen) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) := by
  have hc := compactSpace_compatiblePairGroup p ρ gen pr e hpre hH0 hPF
  have hg := isTopologicalGroup_compatiblePairGroup p ρ gen pr e hpre hH0 hPF
  let E := cyclotomicPowerPairSubgroup p ρ gen pr e hpre
  have hcE : CompactSpace E := isCompact_iff_compactSpace.1 (isClosed_cyclotomicPowerPairSubgroup p ρ gen pr e hpre).isCompact
  let π : E →* H0 := (compatiblePairProj p ρ gen pr e hpre).comp E.subtype
  have hπc : Continuous π := (continuous_compatiblePairProj p ρ gen pr e hpre).comp continuous_subtype_val
  have hπs : Function.Surjective π := by
    intro σ
    obtain ⟨u, hu1, hu2⟩ := exists_lift_commutator_product_eq_pow p ρ gen pr e hpre hPF σ
    have h : (σ, u) ∈ Set.range (compatiblePairCoords p ρ gen pr e hpre) := by
      rw [range_compatiblePairCoords p ρ gen pr e hpre hPF]
      exact ⟨hu1, by
        show w21_x u * (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))))⁻¹ ∈ _
        rw [hu2, mul_inv_cancel]; exact Subgroup.one_mem _⟩
    obtain ⟨q, hq⟩ := h
    have h1 : q.1.1 = σ := congrArg Prod.fst hq
    refine ⟨⟨q, ?_⟩, h1⟩
    show q.1.2 (w21_x gen) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (q.1.1 : padicInertiaSubgroup p)))
    rw [compatiblePair_commutator_product, hq, h1]
    exact hu2
  have hKc : CompactSpace (compatiblePairProj p ρ gen pr e hpre).ker := isCompact_iff_compactSpace.1
    (IsClosed.isCompact (by
      rw [MonoidHom.coe_ker]
      exact isClosed_singleton.preimage (continuous_compatiblePairProj p ρ gen pr e hpre)))
  have hKc' : CompactSpace π.ker := isCompact_iff_compactSpace.1
    (IsClosed.isCompact (by
      rw [MonoidHom.coe_ker]
      exact isClosed_singleton.preimage hπc))
  let f : π.ker →* (compatiblePairProj p ρ gen pr e hpre).ker :=
    { toFun := fun k => ⟨k.1.1, k.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hker : ProP p π.ker := proP_inj p f
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    (fun a b h => Subtype.ext (Subtype.ext (congrArg Subtype.val h : (f a).1 = (f b).1))) (proP_ker_compatiblePairProj p ρ gen pr e hpre hH0 hPF)
  obtain ⟨s, hsc, hs⟩ := inertiaProjectiveProP_holds p H0 E π hH0 hπc hπs hker
  let ρt : H0 →* MulAut Ph :=
    (MonoidHom.snd H0 (MulAut Ph)).comp ((compatiblePairGroup p ρ gen pr e hpre).subtype.comp (E.subtype.comp s))
  have hfst : ∀ σ, (s σ).1.1.1 = σ := hs
  refine ⟨ρt, ?_, fun σ v => ?_, fun σ => ?_⟩
  · show Continuous fun q : H0 × Ph => (s q.1).1.1.2 q.2
    have h1 : (fun q : H0 × Ph => (s q.1).1.1.2 q.2) = fun q =>
        endOfBasisImages p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) (compatiblePairCoords p ρ gen pr e hpre (s q.1).1).2 q.2 :=
      funext fun q => compatiblePair_apply_eq_endOfBasisImages₂ p ρ gen pr e hpre (s q.1).1 q.2
    rw [h1]
    exact (continuous_endOfBasisImages_eval p gen hpre.proP (universal_property_of_freeSys p gen hpre.free)).comp
      (((continuous_snd.comp (continuous_compatiblePairCoords p ρ gen pr e hpre)).comp
        (continuous_subtype_val.comp (hsc.comp continuous_fst))).prodMk continuous_snd)
  · have h1 := (s σ).1.2.2.1 v
    rw [hfst] at h1
    exact h1
  · have h1 : (s σ).1.1.2 (w21_x gen) =
        e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p ((s σ).1.1.1 : padicInertiaSubgroup p))) := (s σ).2
    rw [hfst σ] at h1
    exact h1
end

theorem rel_one_cusp_eq {G : Type} [Group G] {g : ℕ} (v : Fin g × Fin 2 → G) (ξ : Fin 1 → G) :
    rel (fun i => v (i, 0)) (fun i => v (i, 1)) ξ = w21_x v * ξ 0 := by
  rw [rel, w21_x, List.ofFn_eq_map]
  simp

theorem markSys_one_cusp_of_free {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
    [T2Space Ph] [TotallyDisconnectedSpace Ph] {g : ℕ} (hg : 2 ≤ g) (gen : Fin g × Fin 2 → Ph)
    (hF : FreeSys p (⊤ : Subgroup Ph) (g * 2) (surfaceBasisTop gen)) :
    MarkSys p (fun i => gen (i, 0)) (fun i => gen (i, 1)) (fun _ : Fin 1 => (w21_x gen)⁻¹) := by
  refine ⟨le_rfl, by omega, by rw [rel_one_cusp_eq, mul_inv_cancel], fun P _ _ hP a b ξ hr => ?_⟩
  let z : Fin g × Fin 2 → P := fun s => if s.2 = 0 then a s.1 else b s.1
  have hr' : w21_x z * ξ 0 = 1 := by rw [← rel_one_cusp_eq]; exact hr
  obtain ⟨t, ⟨htl, hte⟩, huniq⟩ := universal_property_of_freeSys p gen hF P hP z (map_one _)
  refine ⟨t, ⟨htl, fun i => hte _, fun i => hte _, fun c => ?_⟩, fun t' h => huniq t' ⟨h.1, fun s => ?_⟩⟩
  · rw [Subsingleton.elim c 0, map_inv, map_commutator_product, funext hte]
    exact inv_eq_of_mul_eq_one_right hr'
  · obtain ⟨i, j⟩ := s
    rcases fin_two_eq_zero_or_one j with rfl | rfl
    · exact h.2.1 i
    · exact h.2.2.1 i

theorem exists_one_cusp_marked_group : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.CapEx_Cut p := by
  intro B
  obtain ⟨⟨hp2, hH0, hPF, -, hact, -⟩, hS, hchi⟩ := B.hyp
  obtain ⟨Ph, i1, i2, i3, i4, i5, i6, gen, pr, e, hPP, hfree, hprc, hprs, hker, hec, he1, hpa, hpb⟩ :=
    exists_surface_group_presentation p hPF B.g B.α B.β hS
  have honto := exists_lift_relator_pow_cyclotomic p (liftChangeFillsCommutator_holds p) B.ρ gen pr e B.α B.β hS hpa hpb hPP hfree hprc hprs hker hact hec he1 hchi
  have hpre : SurfaceFreeCoverData p B.ρ gen pr e := ⟨hPP, hfree, hprc, hprs, hker, hact, hec, he1, honto⟩
  obtain ⟨ρt, h1, h2, h3⟩ := exists_lifted_action_cyclotomic p B.ρ gen pr e hpre hH0 hPF
  have hat : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρt (w21_x gen)⁻¹ :=
    ⟨e.comp invMonoidHom, hec.comp continuous_inv, by simp [he1], fun σ => by simp [h3 σ]⟩
  have hRad : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Rad (fun _ : Fin 1 => (w21_x gen)⁻¹) = surfaceRelatorClosure gen := by
    rw [AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Rad, surfaceRelatorClosure, Set.range_const]
    congr 1
    refine le_antisymm (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_))
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_))
    · exact Subgroup.inv_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton _))
    · exact (Subgroup.inv_mem_iff _).1 (Subgroup.subset_normalClosure (Set.mem_singleton _))
  refine ⟨{ F := Ph, ρ := ρt, g := B.g, n := 1, α := fun i => gen (i, 0), β := fun i => gen (i, 1),
            x := fun _ => (w21_x gen)⁻¹,
            hyp := ⟨⟨hp2, hH0, hPP, ⟨_, _, hfree⟩, h1, hS.1⟩, markSys_one_cusp_of_free p hS.1 gen hfree, fun _ => ?_⟩,
            pr := pr, pr_cont := hprc, pr_surjective₅ := hprs, pr_ker := fun y => by rw [hRad]; exact hker y,
            pr_eq := h2 }, rfl, fun _ => hat⟩
  obtain ⟨e', a1, a2, a3⟩ := hat
  exact ⟨e', a1, a2, fun σ => ⟨1, by rw [a3 σ]; simp⟩⟩
end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.OneCuspCover
