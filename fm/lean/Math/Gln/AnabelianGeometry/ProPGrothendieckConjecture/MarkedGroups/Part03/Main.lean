import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.SectionRetraction

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
theorem map_mem_procyclic_map₄ {F G : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (f : F →* G) (hf : Continuous f) {c z : F}
    (h : z ∈ Cyc c) : f z ∈ Cyc (f c) :=
  Subgroup.topologicalClosure_minimal (t := (Cyc (f c)).comap f) _ (Subgroup.zpowers_le.2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))
    ((Subgroup.isClosed_topologicalClosure _).preimage hf) h
theorem existsCurveFibreOfWeights_of_weightsOfDouble (cn : ProPGrothendieck.MarkedSurfaceGroups.DoubleOfMapProperties) (wd : ProPGrothendieck.MarkedSurfaceGroups.WeightsOfDouble) (sb : ProPGrothendieck.MarkedSurfaceGroups.PointWithGlobalFiniteOrbits) (lc : ProPGrothendieck.MarkedSurfaceGroups.LC) : ProPGrothendieck.MarkedSurfaceGroups.ExistsCurveFibreOfWeights := by
  rintro p _ M Z E _ _ _ _ _ j κ m ov W ⟨x0, h0⟩ nc
  obtain ⟨h2, hw⟩ := wd p M Z E j κ m ov
  have lo := fun x => (decompositionGroupConj_holds p _ Z W x).1
  have we : ∀ x, Z.HasWeightsZeroOne₂ (W.De x) := fun x => (weightsSpreadOverPoints_holds p _ Z W x0 x ⟨(hw _ (lo x0)).1 h0, ⊤, fun e _ _ => h2 e⟩).1
  obtain ⟨x, hx⟩ := sb p _ Z W we h2
  have wg := (hw _ (lo x)).2 (we x)
  refine ⟨x, ?_⟩
  obtain ⟨l1, l2, l3, l4⟩ := lo x
  generalize W.De x = A at *
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := ov
  obtain ⟨-, -, ci, -, cr, ri, -⟩ := id M.dbl
  have mj : ∀ q, m (j q) = Z.j (M.i q) := fun q => DFunLike.congr_fun o5 q
  have ki : ∀ e z, Z.κ (m e) (M.i z) = M.i (κ e z) := fun e z => by
    obtain ⟨-, _, _, -, -, h, -⟩ := o6 e
    exact (h z).1
  have kj : ∀ d z, Z.κ (Z.j d) z = d * z * d⁻¹ := fun d z => Z.con.2.1 (by rw [(Z.inn _ _).1, map_mul, map_mul, map_inv])
  have sp : ∀ z ∈ A, ∃ d, ∃ e : A.comap m, z = Z.j d * m e := fun z hz => by
    obtain ⟨d, e, rfl⟩ := o7 z
    exact ⟨d, ⟨e, (A.mul_mem_cancel_left (l2 ⟨d, rfl⟩)).1 hz⟩, rfl⟩
  have : CompactSpace (A.comap m) := isCompact_iff_compactSpace.1 (l1.preimage o3).isCompact
  let j' : M.Q →* A.comap m := j.codRestrict _ fun q => show m (j q) ∈ A from mj q ▸ l2 ⟨_, rfl⟩
  have cj := Z.con.1
  refine Exists.imp (fun k H => ⟨H.1, ?_⟩) <| lc p M.Q (A.comap m) M.g (M.n + 1) M.a M.b M.x j' (Z.pr.comp (m.comp (A.comap m).subtype)) (κ.comp (A.comap m).subtype) M.Y.odd M.pro M.mk'
    (o1.subtype_mk _) (fun a b h => o2 (congrArg Subtype.val h)) (Z.con.2.2.comp (o3.comp continuous_subtype_val)) ?_
    (fun e q => ⟨Subtype.ext (o4 e q), show Z.pr (m (j q)) = 1 from mj q ▸ (Z.inn 1 _).2⟩) (fun e he => ?_) (fun c => ⟨M.u c, (M.lop c).1, (M.lop c).2, fun e => ?_⟩) ?_ ?_
  · convert H.2 using 3
    · rfl
    exact ⟨fun ⟨e, a, b⟩ => ⟨⟨e, a⟩, b⟩, fun ⟨e, b⟩ => ⟨e.1, e.2, b⟩⟩
  · convert l3 using 2
    refine le_antisymm ?_ ?_
    · rintro _ ⟨e, rfl⟩
      exact ⟨m e, e.2, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨d, e, rfl⟩ := sp z hz
      exact ⟨e, by rw [map_mul, (Z.inn 1 d).2, one_mul]; rfl⟩
  · obtain ⟨d, hd⟩ := l4 (m e) e.2 he
    obtain ⟨q, -, hq⟩ := (((cn p M).2 _ _).2 _ (o6 e)).2.2.2.1 d hd
    exact ⟨q, hq⟩
  · obtain ⟨-, τ, -, h, -⟩ := o6 e
    exact ⟨τ c, h.2 c⟩
  · intro O f hf
    refine Submodule.span_mono ?_ (wg O f hf)
    rintro ψ ⟨a, b, n, c, d⟩
    exact ⟨a, b, n, c, ((continuous_subtype_val.tendsto (1 : A.comap m)).eventually d).mono fun e he _ => he e.2⟩
  intro y hy hc U
  by_contra! hU
  have op : IsOpen {e : A.comap m | ∃ q, (j' q)⁻¹ * e ∈ U} := by
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun q => U.isOpen.preimage (by fun_prop)
  have cK : IsCompact ((fun w : M.Y.Q × A.comap m => Z.j w.1 * m w.2) '' (Set.univ ×ˢ {e : A.comap m | ∃ q, (j' q)⁻¹ * e ∈ U}ᶜ)) :=
    (isCompact_univ.prod op.isClosed_compl.isCompact).image (by fun_prop)
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one cK.isClosed.isOpen_compl (by
    rintro ⟨⟨d, e⟩, ⟨-, he⟩, h : Z.j d * m e = 1⟩
    obtain ⟨q, hq⟩ : e.1 ∈ j.range := o8 ▸ ⟨d⁻¹, by rw [map_inv]; exact inv_eq_of_mul_eq_one_right h⟩
    exact he ⟨q, by rw [show j' q = e from Subtype.ext hq, inv_mul_cancel]; exact one_mem _⟩)
  obtain ⟨T, hT⟩ := hx (M.i y) ((CuspedSurfaceGroupWeights.CuspGroups₂.grp_main p _ _ _ _ _ _ M.pro M.mk' _ _ _ _ _ _ _ _ _ M.dbl).1 y hy) ⟨V.toOpenSubgroup, fun z hz zV => by
    obtain ⟨d, e, rfl⟩ := sp z hz
    obtain ⟨q, hq⟩ : ∃ q, (j' q)⁻¹ * e ∈ U := by_contra fun h => hV zV ⟨(d, e), ⟨trivial, h⟩, rfl⟩
    obtain ⟨s, hs⟩ := hU _ hq
    obtain ⟨u, rfl⟩ : ∃ u, e = j' q * u := ⟨(j' q)⁻¹ * e, by simp⟩
    rw [inv_mul_cancel_left] at hs
    have := map_mem_procyclic_map₄ ((MulAut.conj (d * M.i q)).toMonoidHom.comp M.i) (show Continuous fun z => d * M.i q * M.i z * (d * M.i q)⁻¹ by fun_prop) hs
    refine ⟨d * M.i q * M.i s, ?_⟩
    rw [show m (j' q * u : A.comap m) = Z.j (M.i q) * m u from mj q ▸ map_mul m (j q) u, ← mul_assoc, ← map_mul, map_mul, MulAut.mul_apply, ki, kj]
    simpa [mul_assoc] using this⟩
  obtain ⟨e, he, hq⟩ := nc y hy hc (T.comap m o3)
  obtain ⟨d, hd⟩ := hT (m e) trivial he
  have := map_mem_procyclic_map₄ M.r cr hd
  rw [ki, ri, map_mul, map_mul, map_inv, ri] at this
  exact hq (M.r d) ⟨_, this, o4 e y⟩
end ProPGrothendieck.MarkedSurfaceGroups
