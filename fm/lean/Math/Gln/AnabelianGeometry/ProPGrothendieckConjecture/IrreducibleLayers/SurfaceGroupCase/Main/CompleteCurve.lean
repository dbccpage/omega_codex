import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SmoothStructures.Main

noncomputable section
namespace ProPGrothendieck.IR
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.HyperbolicCurves Topology
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime]
theorem eq_bot_or_top_of_span_matrices_stable {K ι : Type} [Field K] [Fintype ι] (S : Submodule K (ι → K)) (T : Set (Matrix ι ι K)) (t : Submodule.span K T = ⊤) (H : ∀ M ∈ T, ∀ v ∈ S, M *ᵥ v ∈ S) : S = ⊥ ∨ S = ⊤ := by
  classical
  have a : ∀ M ∈ Submodule.span K T, ∀ v ∈ S, M *ᵥ v ∈ S := fun M b v c => by
    induction b using Submodule.span_induction with
    | mem M b => exact H M b v c
    | zero => simp
    | add _ _ _ _ a b => rw [Matrix.add_mulVec]; exact add_mem a b
    | smul _ _ _ a => rw [Matrix.smul_mulVec]; exact S.smul_mem _ a
  refine or_iff_not_imp_left.2 fun o => eq_top_iff.2 fun w _ => ?_
  obtain ⟨v, c, e⟩ := (Submodule.ne_bot_iff _).1 o
  obtain ⟨j, f⟩ := Function.ne_iff.1 e
  refine (S.smul_mem_iff f).1 ?_
  convert a (Matrix.vecMulVec w (Pi.single j 1)) (t ▸ trivial) v c using 1
  ext k
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply, mul_comm]
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q}
theorem continuous_and_cocycle_of_mem_Zc_padic {ψ : O →* ℂ_[p]} {c : O → ℂ_[p]} (m : c ∈ ContinuousTwistedCocycles ψ) : Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v := by
  induction m using Submodule.span_induction with
  | mem c m => exact m
  | zero => exact ⟨continuous_zero, by simp⟩
  | add a b _ _ s t => exact ⟨s.1.add t.1, fun u v => by simp only [Pi.add_apply, s.2, t.2]; ring⟩
  | smul a b _ s => exact ⟨s.1.const_smul a, fun u v => by simp only [Pi.smul_apply, s.2, smul_eq_mul]; ring⟩
theorem exists_continuousTwistedCocycle_extension {ζ : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ζ 0) {c : O → ℂ_[p]} (a : Continuous c) (b : ∀ u v, c (u * v) = c u + ζ u * c v) : ∃ c', NodalCurveWithGroup.IsCharacterCocyclePair O ζ c' ∧ ∀ u : O, c' u = c u := by
  classical
  have e : ∀ u : O, (if h : u.1 ∈ O then c ⟨u, h⟩ else 0) = c u := fun u => dif_pos u.2
  refine ⟨fun u => if h : u ∈ O then c ⟨u, h⟩ else 0, ⟨z.1, continuousOn_iff_continuous_domRestrict.2 (a.congr fun u => (e u).symm), z.2.2.1, fun u m v n => ⟨(z.2.2.2 u m v n).1, ?_⟩⟩, e⟩
  simp only [dif_pos m, dif_pos n, dif_pos (mul_mem m n)]
  exact b ⟨u, m⟩ ⟨v, n⟩
variable {h r : ℕ} {x : Ix h → Q} {i : Ix h} {e : Fin r → Ix h}
theorem ir_of_spanning_point (H : analyticCocycleFamilyData p O x i) (en : EnumeratesComplementOfPair₂ i e) {N : Subgroup (MulAut Q)} {G : Set (Q → Q)} (le : ∀ n ∈ N, ⇑n ∈ G) (tv : ∀ n ∈ N, HyperbolicCurves.IsTrivialOnHoms p O n) {ζ : CharacterSpace₂ p O} (so : MatricesSpanTop O x i e N ζ) : ActsIrreduciblyOnLayer p G O := by
  have z := ζ.2.1
  have d := sub_ne_zero.2 so.1
  let ψ : O →* ℂ_[p] := ⟨⟨fun u => ζ.1 u, z.2.2.1⟩, fun u v => (z.2.2.2 _ u.2 _ v.2).1⟩
  let y : Ix h → O := fun j => ⟨x j, H.U.m j⟩
  let P : (O → ℂ_[p]) →ₗ[ℂ_[p]] Fin r → ℂ_[p] :=
    { toFun := fun c j => symplecticIndexSign (e j) * ((ζ.1 (x i) - 1) * c (y (e j).swap) - c (y i) * (ζ.1 (x (e j).swap) - 1))
      map_add' := fun _ _ => funext fun _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ => funext fun _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have eP : ∀ (c : O → ℂ_[p]) (c' : Q → ℂ_[p]), (∀ u : O, c' u = c u) → signedCocycleCoordinates x i e ζ.1 c' = P c := fun c c' a => funext fun j => by
    simp only [signedCocycleCoordinates, show ∀ j, c' (x j) = c (y j) from fun j => a (y j)]
    rfl
  have ker : ∀ c ∈ ContinuousTwistedCocycles ψ, P c = 0 → c ∈ TwistedCoboundaries ψ := fun c m o => by
    obtain ⟨c', a, b⟩ := exists_continuousTwistedCocycle_extension z (continuous_and_cocycle_of_mem_Zc_padic m).1 (continuous_and_cocycle_of_mem_Zc_padic m).2
    refine Submodule.mem_span_singleton.2 ⟨c' (x i) / (ζ.1 (x i) - 1), funext fun u => ?_⟩
    have := cocycle_eq_sum_coordinates_mul_koszulCocycle H.U en a u.2
    simp only [eP c c' b, o, Pi.zero_apply, zero_mul, Finset.sum_const_zero, b u] at this
    change _ * (ζ.1 u - 1) = _
    field_simp
    linear_combination -(mul_eq_zero.1 this).resolve_left d
  refine ⟨ψ, continuousOn_iff_continuous_domRestrict.1 z.1, fun o => so.1 (DFunLike.congr_fun o (y i)), fun W l1 l2 st => ?_⟩
  refine (eq_bot_or_top_of_span_matrices_stable (W.map P) _ so.2 ?_).imp (fun o => le_antisymm (fun c m => ker c (l2 m) (o.le ⟨c, m, rfl⟩)) l1) fun o => le_antisymm l2 fun c m => ?_
  · rintro _ ⟨n, hn, rfl⟩ _ ⟨c, m, rfl⟩
    have t := tv _ (inv_mem hn)
    let k : O → O := fun u => ⟨n⁻¹ u, (H.ch _ t.1 _).2 u.2⟩
    obtain ⟨c', a, b⟩ := exists_continuousTwistedCocycle_extension z (continuous_and_cocycle_of_mem_Zc_padic (l2 m)).1 (continuous_and_cocycle_of_mem_Zc_padic (l2 m)).2
    have w := character_comp_eq_of_tv H (tv n hn) ζ
    have K := actionMatrix_mulVec_signedCocycleCoordinates (i := i) H.U en H.ch (tv n hn).1 (w.symm ▸ a)
    rw [w, eP c c' b, eP (c ∘ k) _ fun u => b (k u)] at K
    beta_reduce
    rw [K]
    refine Submodule.smul_mem _ _ ⟨_, st k ⟨⟨_, le _ (inv_mem hn), fun _ => rfl⟩, fun l cl u => ?_⟩ c m, rfl⟩
    obtain ⟨l', a, b⟩ := exists_continuousTwistedCocycle_extension (ζ := 1) (c := fun u => zC p (l u).toAdd) ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩ (continuous_zC.comp (continuous_toAdd.comp cl)) (by simp)
    exact ((algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective : Function.Injective (zC p)) ((b (k u)).symm.trans ((t.2 l' a _ u.2).trans (b u)))
  · obtain ⟨w, a, b⟩ := o.ge (Submodule.mem_top (x := P c))
    simpa using add_mem (l1 (ker _ (sub_mem m (l2 a)) (by rw [map_sub, b, sub_self]))) a
end
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem tg_of_smooth_structure {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) (k : S.k = 0) : Cu.IsProPGroupOfCurve₂ ⟨S.t, S.B, _, _, smoothStructure_isUnramifiedContinuousMap S k 0⟩ := by
  have g := (S.curveCondition 0).2
  have al := isAlgebraic_of_gn g
  let f : S.X.PointwiseFixingSubgroup (S.M 0) →* Y.Q := .mk' (fun s => S.π 0 s) fun s t => S.mul 0 _ s.2 _ t.2
  refine ⟨S.M 0, ∅, f.comp ((algEquivMulEquivFixing _ _).toMonoidHom.comp (ProPGrothendieck.Ge _).subtype), ⟨⟨fg_of_gn g, ?_, IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _, al, Set.finite_empty⟩, ?_, fun q => ?_, ?_⟩, rfl,
    fun s m => ⟨geometricGroupEquiv₂ _ ((algEquivMulEquivFixing _ _).symm ⟨s, m⟩), fun _ => rfl, rfl⟩⟩
  · have := S.X.dim
    rwa [← trdeg_add_eq (Qb p) (S.M 0) (A := S.X.Ω), trdeg_eq_zero (R := S.M 0), add_zero] at this
  · refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one] at hU
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 hU)
    obtain ⟨T, a, b⟩ := S.con 0 N.toOpenSubgroup
    have o := (isOpen_preimage_algEquivMulEquivFixing_iff (N.toSubgroup.comap f)).2 ⟨T, a, fun s m => b s (by rw [Fx_union_eq_inf]; exact ⟨m, s.2⟩)⟩
    exact Filter.mem_of_superset ((o.preimage continuous_subtype_val).mem_nhds (by simp)) fun u m => interior_subset (hN m)
  · obtain ⟨-, _, _, -, -, o, -⟩ := weightCriterion_tw_holds p Y S k
    obtain ⟨s, m, rfl⟩ := o q
    exact ⟨geometricGroupEquiv₂ _ ((algEquivMulEquivFixing _ _).symm ⟨s, m⟩), rfl⟩
  · ext u
    refine Iff.trans ?_ ((algEquivMulEquivFixing_mem_of_stabilizers u.1).symm.trans (geometricGroupEquiv_mem_maxProPUnramifiedKernel_iff u.1))
    refine (S.ker 0 (algEquivMulEquivFixing _ _ u.1)).trans ?_
    have : IsEmpty (Fin S.k × Bool) := ⟨fun b => (b.1.cast k).elim0⟩
    simp only [IsEmpty.forall_iff, forall_const]
theorem infiniteGroupNormalisedByCurveAction_holds : InfiniteGroupNormalisedByCurveAction := by
  intro p _ Y Z A lo cf G cG _ inf nm U
  obtain ⟨we, ns, h2⟩ := weightCriterion_cw_holds p Y Z A lo cf
  obtain ⟨X, t, -⟩ := me_holds₃ p
  obtain ⟨S, fi, k⟩ := weightCriterion_fi_holds p Y Z A lo we ⟨⊤, fun e m _ => h2 e m⟩ X _ t.tr
  replace k := k ns
  let C : HyperbolicCurves.Cu S.X Y.Q := ⟨S.t, S.B, _, _, smoothStructure_isUnramifiedContinuousMap S k 0⟩
  have tg : C.IsProPGroupOfCurve₂ := tg_of_smooth_structure S k
  have nc : ∀ V, ¬ C.IsCuspPlace V := fun V ⟨v, s, m, b, n⟩ => n ((S.ker 0 ⟨s, m⟩).2 fun N _ _ _ h => h V v (fun b => (b.1.cast k).elim0) ⟨s, m⟩ b)
  obtain ⟨T, fT, hT⟩ := fi.2.1 0 ⊤
  have nm' : ∀ O, C.AutomorphismSubgroupCondition₂ O G := fun O => ⟨T, fT, fun s hs κ g n hn => ⟨1, O.one_mem, by
    obtain ⟨e, m, -, -, a⟩ := hT s hs
    obtain rfl : κ = Z.κ e := MulEquiv.ext fun q => by
      obtain ⟨u, hu, rfl⟩ := (galoisActionAndLayers_holds p S.X Y.odd _ C tg).1 q
      exact (g.2 u hu).2.2.symm.trans (a u hu).2
    rw [map_one, one_mul]
    exact nm e m n hn⟩⟩
  obtain ⟨O, le, ch, ky, n, hn, tv, sc⟩ := gc_of j_Y fourZerosIndependent_holds formInjectivity_statement_holds proSigmaSurfaceGroups_holds₂ mapOfPreservedKernels_holds automorphismSubgroupStatement_holds (j_eq4 j_p4) goodLayerNormalisedGroup_holds p S.X Y S C tg nc G cG (nm' _) inf U
  obtain ⟨h, z, sx⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 O.isOpen
  obtain ⟨r, i, e, -, en⟩ := exists_en_of_two_le (h := h) (by obtain ⟨-, _, -, f⟩ := sx; exact f.1)
  obtain ⟨δ, d1, d2, d3⟩ := (properPointwiseDichotomy_holds p Y S O h z sx ch S.X C tg nc ky r i e (trivialOnHomsSubgroup₂ (p := p) ch _ cG) en (fun n h => h.1) (normalizes_trivialOnHomsSubgroup ch cG (nm' _))).resolve_left fun h => sc (h n ⟨tv, hn⟩)
  obtain ⟨ζ, so⟩ : ∃ ζ : CharacterSpace₂ p O.toSubgroup, MatricesSpanTop O.toSubgroup z i e (trivialOnHomsSubgroup₂ (p := p) ch _ cG) ζ := by
    by_contra k
    exact (qc_holds p Y S O h z sx ch).2.1 ⟨δ, d1, d2, fun ζ t d => k ⟨ζ, d3 ζ t d⟩⟩
  exact ⟨O, le, fun κ c y m => (ch κ c y).2 m, ir_of_spanning_point (N := trivialOnHomsSubgroup₂ (p := p) ch _ cG) (analyticCocycleFamilyData_of_analytic_koszulCocycle S characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds sx ch (fun i j u => kc_apply_mem_la characterDiscOfFreeGroup_holds S sx ch properRingLawsAndGerms_holds i j) i) en
    (fun n m => ⟨n, m.2, rfl⟩) (fun n m => m.1) so⟩
end ProPGrothendieck.IR
