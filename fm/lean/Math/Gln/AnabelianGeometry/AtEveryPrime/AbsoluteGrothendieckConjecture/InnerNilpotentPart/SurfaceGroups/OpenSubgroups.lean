import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.OpenSubgroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.GroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.UniformWeights

namespace AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂ AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_base_of_open_subgroup_atEveryPrime (B : BaseAtEveryPrime p) (V : Subgroup B.F) (hV : IsOpen (V : Set B.F)) :
    ∃ (B1 : BaseAtEveryPrime p) (j : B1.F →* B.F) (h10 : B1.H0 ≤ B.H0), Continuous j ∧ Function.Injective j ∧ j.range = V ∧
      (∀ (τ : B1.H0) (v : B1.F), j (B1.ρ τ v) = B.ρ ⟨τ, h10 τ.2⟩ (j v)) ∧ V.index + 1 ≤ B1.g ∧
      (UniformSymmetricWeightsAtEveryPrime p B → UniformSymmetricWeightsAtEveryPrime p B1) := by
  obtain ⟨hG, hS, hH2⟩ := B.hyp
  obtain ⟨g, a, b, hS', he⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_genus_add_index p hG.2.2.1 B.α B.β hS V hV
  obtain ⟨H1, hH1, h10, hK, -⟩ := hG.2.2.2.2.2 V hV
  let ρ1 := restrictedActionHom p V B.ρ H1 h10 hK
  have hρ1 : ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : B.F) = B.ρ ⟨σ, h10 σ.2⟩ v := fun _ _ => rfl
  have : CompactSpace V := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hV).isCompact
  have hST := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular.surf_top p V a b hS'
  refine ⟨
    { H0 := H1, F := V, ρ := ρ1, g := g, α := _, β := _
      hyp := ⟨⟨hG.1, hH1, proP_subgroup_of_isOpen p hG.2.2.1 hV, ⟨g, _, _, hST⟩, isAction_restrict_subgroup p ρ1 hρ1 hG.2.2.2.2.1,
        restriction_g1 p ρ1 hρ1 hV hH1 hG.2.2.2.2.2⟩, hST, ?_⟩
      w01 := weightsZeroOne_restrict_open p ρ1 hρ1 hV B.w01 }, V.subtype, h10, continuous_subtype_val, V.subtype_injective,
    V.range_subtype, hρ1, ?_, ?_⟩
  · intro σ l l' hl hl'
    obtain ⟨L, hL, hLv⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V l hl
    obtain ⟨L', hL', hLv'⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V l' hl'
    have h := AbsoluteGrothendieck.WeightTowerSplitting.Sub.cupForm_action_eq_cyclotomicChar_mul p hG.2.2.1 hG.2.2.2.2.1 hS hH2 hV hS' ⟨σ, h10 σ.2⟩ (hK _ σ.2) L L' hL hL'
    unfold AbsoluteGrothendieck.SecondMomentModules.om at h ⊢
    simp only [← hρ1, hLv, hLv'] at h
    exact h
  · show V.index + 1 ≤ g
    have := Nat.mul_le_mul_left V.index hS.1
    omega
  · rintro ⟨s, hU, hs⟩
    exact ⟨_, AbsoluteGrothendieck.WeightTowerSplitting.Sub.uniform_weights_restrict_index_mul_atEveryPrime p (h10 := h10) hρ1 hG hU hV hH1, fun k => by rw [hs k]⟩

section
open AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.DepthThreeHigherOrderDivision AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.InertiaProjectiveLifting.Lift AbsoluteGrothendieck.ClosedSurfaceGroupGalois.OneCuspCover

theorem exists_cap_one_cusp_genus_eq_atEveryPrime (B : BaseAtEveryPrime p) : ∃ c : CapAtEveryPrime p B, OneAtEveryPrime c ∧ c.g = B.g := by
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
            pr_eq := h2 }, ⟨rfl, fun _ => hat⟩, rfl⟩
  obtain ⟨e', a1, a2, a3⟩ := hat
  exact ⟨e', a1, a2, fun σ => ⟨1, by rw [a3 σ]; simp⟩⟩

end
variable {p}

theorem additive_eq_zero_of_pr_eq_one_atEveryPrime {B : BaseAtEveryPrime p} (c : CapAtEveryPrime p B) (hc : c.n = 1) {K : Type} [AddCommGroup K] [TopologicalSpace K]
    [T1Space K] (l : c.F → K) (hl : Continuous l) (ha : ∀ u v : c.F, l (u * v) = l u + l v) :
    ∀ r : c.F, c.pr r = 1 → l r = 0 := by
  let L : c.F →* Multiplicative K := MonoidHom.mk' (fun y => Multiplicative.ofAdd (l y)) fun u v => by
    rw [ha, ofAdd_add]
  have hle : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Rad c.x ≤ L.ker := by
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_)
      (isClosed_singleton.preimage (f := l) (t := {0}) hl)
    rintro _ ⟨i, rfl⟩
    have h := congrArg L c.hyp.2.1.2.2.1
    have hx : List.ofFn c.x = [c.x i] := by
      apply List.ext_getElem (by simp [hc])
      intro n h1 h2
      simp only [List.length_ofFn, List.length_singleton] at h1 h2
      simp only [List.getElem_ofFn, List.getElem_singleton]
      exact congrArg c.x (Fin.ext (by have := i.2; simp; omega))
    rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, hx, map_mul, map_list_prod, List.prod_eq_one (by
      intro y hy
      simp only [List.map_ofFn, List.mem_ofFn, Function.comp] at hy
      obtain ⟨k, rfl⟩ := hy
      simp only [map_mul, map_inv]
      rw [mul_inv_cancel_comm, mul_inv_cancel])] at h
    simpa using h
  exact fun r hr => hle ((c.pr_ker r).1 hr)

end

end AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
