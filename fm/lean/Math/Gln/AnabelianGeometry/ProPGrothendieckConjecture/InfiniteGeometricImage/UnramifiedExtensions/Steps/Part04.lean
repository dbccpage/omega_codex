import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Layers.FixedField

noncomputable section
namespace ProPGrothendieck.SO.A.U
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem exists_not_virtuallySoluble (fn : VirtuallySolubleAction.FiniteOrbitOfAllLayers) (th : VirtuallySolubleAction.IrreducibleLayersOfNotSoluble) (ns : VirtuallySolubleAction.SolubleNormalSubgroupFinite) (gs : GeometricGroupStatement (· ≠ 0)) (no : NoSolubleNormalData) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (hp : p ≠ 2) (ck : Cardinal.mk k ≤ Cardinal.continuum) (T : Set k) (tb : IsTranscendenceBasis ℚ ((↑) : T → k)) :
    MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q E _ _ _ _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (j.range ⊔ Subgroup.centralizer (j.range : Set E)).index = 0 → IR.SingleIrreducibleLayer.FixingSetKeepsAction j π T → SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j → ∃ O, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O ∧ ¬ VirtuallySolubleAction.IsVirtuallySolubleOnHomology p j O := by
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π a1 a2 hj hi hπ ho hk hu g a b hs hpro i ar nf
  by_contra! vs
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := ⟨Q, g, a, b, hp, hpro, hs⟩
  have kc := OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding hj hi hκ
  have k1 : ∀ e, Continuous (κ e) := fun e => kc.comp (Continuous.prodMk_right e)
  have c2 := MonoidHom.range_eq_map κ ▸ compactness_condition_map (Y := Y) hj hi hκ (D := ⊤) isClosed_univ fun _ => trivial
  have c3 : (In Y).relIndex κ.range = 0 := by
    rw [← Subgroup.index_comap]
    refine Nat.eq_zero_of_zero_dvd (i ▸ Subgroup.index_dvd_of_le fun e ⟨q, u⟩ => ?_)
    rw [← mul_inv_cancel_left (j q) e]
    refine Subgroup.mul_mem_sup ⟨q, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    rw [mul_assoc, eq_mul_of_mul_inv_eq (hκ e y).symm, ← u]; simp [mul_assoc]
  have as : ∀ {T}, IR.ForallSurfaceGroupAutomorphisms T → T p Q MulAut.conj.range := fun h => h p Q g a b _ hp (fun N o _ => hpro ⟨N, o⟩) hs le_rfl
    (by rintro _ ⟨q, rfl⟩; exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩)
  have nd : ∀ y, ¬ HoldsForPowersOnAllLayers p κ.range y := fun y h => by
    obtain ⟨N, hN⟩ := as fn _ c2.1 (by rintro _ ⟨e, rfl⟩; exact k1 e) y h
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E))
      (P := fun e q => (κ e q)⁻¹ * q ∈ N) fun q _ => ((kc.inv.mul continuous_snd).tendsto' _ 1 (by simp)).eventually_mem N.mem_nhds_one))
    obtain ⟨e, m, t⟩ := nf y h.1 U.toOpenSubgroup
    obtain ⟨q, u⟩ := hN _ ⟨e, rfl⟩ fun q => interior_subset (hU m) q trivial
    exact t q ⟨_, u, hκ e y⟩
  obtain ⟨Z, D, χ, sw, le, ix⟩ := gs p Y k T ck tb Ω Q E F A R j π a1 a2 hj hi hπ ho hk hu (.refl _) κ hκ (fun z => by
    have : Algebra.IsAlgebraic k Ω := trdeg_eq_zero_iff.1 (l1_deg F ▸ z)
    refine one_ne_zero ((Subgroup.index_eq_one.2 (eq_top_iff.2 fun e _ => Subgroup.mem_sup_left (hk.le (AlgEquiv.ext fun x => ?_ : π e = 1)))).symm.trans i)
    obtain ⟨c, rfl⟩ := l1_cst (k := k) x (Algebra.IsAlgebraic.isAlgebraic x)
    exact ((π e).restrictScalars k).commutes c) ar
  obtain ⟨s1, s2, s3, s4, -, s6, -⟩ := id sw
  have cD := compactness_condition_map Z.con.1 Z.con.2.1 (fun e q => (Z.inn e q).1) s1 fun q => s3 ⟨q, rfl⟩
  have iD : (In Y).relIndex (D.map Z.κ) = 0 := by_contra fun z => Subgroup.relIndex_ne_zero_trans z ix c3
  have nD : ∀ y, ¬ HoldsForPowersOnAllLayers p (D.map Z.κ) y := fun y h => nd y (node_of_finite_relIndex ix h)
  have ag : ∀ {T}, VirtuallySolubleAction.ForAllFrattiniTrivialCompactGroups T → T p Q Z.κ.range := fun t => as t Z.E Z.κ (OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding Z.con.1 Z.con.2.1 fun e q => (Z.inn e q).1) fun e => (s6 e).1
  unfold VirtuallySolubleAction.IrreducibleLayersOfNotSoluble VirtuallySolubleAction.ForAllNormalisersWithoutFiniteOrbit VirtuallySolubleAction.ForAllGroupsAndCharacteristicLayers at th
  have l2 := D.map_le_range Z.κ
  refine no p Y Z D χ sw (fun O c => by_contra fun v => ?_) ⟨cD, iD, ?_, nD⟩
  · refine ag ns _ l2 cD.1 (by rintro _ ⟨e, rfl⟩; exact Subgroup.le_normalizer_map Z.κ ⟨e, by rw [Subgroup.normalizer_eq_top]; trivial, rfl⟩) (ag th O (cD.1.trans l2) c _ le_rfl
      (by rintro _ ⟨e, rfl⟩; exact (s6 e).1.1) Subgroup.le_normalizer (fun y h => nD y (node_of_finite_relIndex (by rw [Subgroup.relIndex_eq_one.2 l2]; exact one_ne_zero) h)) fun ⟨P, _, d, u, w⟩ => v ⟨P.subgroupOf _, d, u, fun e m =>
        w _ ⟨_, map_derivedSeries_le_derivedSeries ((Subgroup.subtype _).subgroupComap P) d ⟨e, m, rfl⟩, rfl⟩⟩) (fun O c => ?_) iD
    obtain ⟨P, -, d, u, w⟩ := sv_range_of_vs Y (.id E) κ k1 hκ c (vs O c)
    refine ⟨P ⊓ _, inf_le_right, d, fun z => u (Subgroup.relIndex_eq_zero_of_le_right le (by rwa [Subgroup.inf_relIndex_right] at z)), ?_⟩
    rintro _ ⟨e, m, rfl⟩
    exact w _ ⟨_, map_derivedSeries_le_derivedSeries (Subgroup.inclusion inf_le_left) d ⟨e, m, rfl⟩, rfl⟩
  rintro _ ⟨e, m, rfl⟩ u t
  rw [show u = 1 from Units.ext ((multiplier_unique_of_form_scaling t (s6 e).2.2).trans (congrArg _ (s4 m)))]
  exact .one
end ProPGrothendieck.SO.A.U
