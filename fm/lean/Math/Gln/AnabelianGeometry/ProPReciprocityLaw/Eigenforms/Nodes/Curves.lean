import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootsOnCover.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.VertexModel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.TargetCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.HomomorphismsDetectCusps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Library
open Filter Topology ProPGrothendieck ProPGrothendieck.HyperbolicCurves ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Matrix

variable {p : ℕ} [Fact p.Prime]

theorem eventually_le_rank {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {k : ℕ} {G : CuspidalGraphOfGroups Y.Q k 0} {y : Fin 0 → Y.Q} (graph : G.Str p y) (m : ℕ) :
    ∀ᶠ O : OpenSubgroup Y.Q in atBot, ∀ A ∈ MotivicMarkedExtensions.CurveAtEachPlace.LayerVertexGroups G O.toSubgroup, ∀ (n : ℕ) (x : Fin n → A),
      Dense (Subgroup.closure (Set.range x) : Set A) → m ≤ n := by
  have large (v) := (ProPGrothendieck.NodalFibres.marked_group_exists_commutator_ne_one (graph.1 v).2.1).elim fun a ⟨b, h⟩ =>
    (SO.A.rk_holds p Y (G.D v) m (graph.1 v).1 a a.2 b b.2).resolve_left fun e =>
      h (Subtype.ext (by simp [e.eq]))
  choose W hW l z hl det using large
  filter_upwards [eventually_all.2 fun v => eventually_le_atBot (⟨W v, (hW v).1⟩ : OpenSubgroup Y.Q)]
  rintro O le A ⟨v, g, hA⟩ n x dense
  have mem (u : A) : g⁻¹ * u * g ∈ W v := by
    simpa using (hW v).2 (MulAut.conj g⁻¹) (IsTopologicalGroup.continuous_conj g⁻¹) u (le v (hA.le u.2).1)
  suffices h : LinearIndependent ℤ_[p] fun i j => l v i (g⁻¹ * x j * g) by simpa using h.fintype_card_le_finrank
  refine Fintype.linearIndependent_iff.2 fun c hc =>
    congrFun (Matrix.eq_zero_of_vecMul_eq_zero (det v) (funext fun j => ?_))
  let f : W v →* Multiplicative ℤ_[p] := .mk' (fun u => .ofAdd (∑ i, c i * l v i u)) fun a b => by
    simp only [Subgroup.coe_mul, (hl v _).1.2.2 a a.2 b b.2, mul_add, Finset.sum_add_distrib, ofAdd_add]
  let φ : A →* W v := .mk' (fun u => ⟨_, mem u⟩) fun a b => Subtype.ext (by simp [mul_assoc])
  have continuous : Continuous fun u : A => ∑ i, c i * l v i (g⁻¹ * u * g) := by
    have := fun i => (hl v i).1.1
    fun_prop
  have zero (u : A) : f (φ u) = 1 := Subgroup.topologicalClosure_minimal _ (t := (f.comp φ).ker)
    ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun j =>
      show ∑ i, c i * l v i (g⁻¹ * x j * g) = 0 by simpa using congrFun hc j))
    ((isClosed_singleton (x := (0 : ℤ_[p]))).preimage continuous) (dense u)
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  obtain ⟨e, pos, -, he⟩ := O.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite
    (g * z v j * g⁻¹)
  have power : f (⟨z v j, (hl v j).2.2⟩ ^ e) = 1 :=
    (congrArg f (Subtype.ext (show z v j ^ e = g⁻¹ * (g * z v j * g⁻¹) ^ e * g by rw [conj_pow]; group))).trans
      (zero ⟨_, hA.ge ⟨he, pow_mem (Subgroup.mem_map_of_mem _ (hl v j).2.1) e⟩⟩)
  rw [map_pow] at power
  exact (smul_eq_zero.1 (show e • ∑ i, c i * l v i (z v j) = 0 from power)).resolve_left pos.ne'

variable {F : SenTheoryCharts.ClosedCurveField p} {W : CurveWithCusps F}

theorem mem_kernel_iff {M : IntermediateField (PadicAlgCl p) F.Ω} [Algebra.IsAlgebraic M F.Ω]
    (range : (restrictScalarsToAutOnGe M).range = W.J) (keeps : ∀ g, W.NormalisesGroupAndCusps (restrictScalarsToAut M g)) (u : ProPGrothendieck.Ge M) :
    restrictScalarsToAutOnGe M u ∈ K.ProPQuotientKernel₂ W ↔ u ∈ ProPGrothendieck.MaxProPUnramifiedKernel M (CurvesOverTowers.diC M W) p := by
  refine ⟨fun hu => Subgroup.mem_sInf.2 fun U ⟨normal, isOpen, index, unramified⟩ => ?_, fun hu =>
    Subgroup.mem_sInf.2 fun H ⟨o, normal, _, index⟩ =>
      unramified_kernel_le_comap_of_relIndex_prime_pow range keeps o normal index ((proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ (Fact.out : p.Prime)).ge hu)⟩
  refine (Subgroup.mem_map_iff_mem (restrictScalarsToAutOnGe_injective M)).1 (Subgroup.mem_sInf.1 hu _
    ⟨⟨(U.map_le_range _).trans range.le, ?_, fun V hV cusp s hs fixes => ?_⟩, ⟨fun s ⟨v, hv, e⟩ g => ?_⟩, ?_⟩)
  · obtain ⟨N, hN, le⟩ := (mem_nhds_subtype _ _ _).1 (isOpen.mem_nhds U.one_mem)
    obtain ⟨T, hT⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 hN
    refine (Gm_and (go_geo W).2 (Q := (· ∈ F.PointwiseFixingSubgroup T))
      ⟨T, T.finite_toSet, fun _ h => Fx_le_Fx_of_subset Set.subset_union_left h⟩).imp fun R h => ⟨h.1, fun s hs => ?_⟩
    obtain ⟨s, rfl⟩ := range.ge (h.2 s hs).1
    exact ⟨s, le (hT _ (mem_Fx_iff_forall_apply_eq.1 (h.2 _ hs).2)), rfl⟩
  · obtain ⟨s, rfl⟩ := range.ge hs
    exact ⟨s, unramified V (Pl_iff_Pl_padic.2 hV) (mt (comap_mem_cusps_iff keeps V).1 cusp) s ((inertia_iff_restrictScalarsToAutOnGe_smul_eq hV s).2 fixes), rfl⟩
  · obtain ⟨w, hw⟩ := range.ge g.2
    exact ⟨_, normal.conj_mem v hv w, by rw [map_mul, map_mul, map_inv, e, hw]; rfl⟩
  · rwa [← range, MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ (restrictScalarsToAutOnGe_injective M),
      Subgroup.relIndex_top_right]

theorem two_le_genus (complete : MotivicMarkedExtensions.CurveAtEachPlace.V.SecondAutomorphismAuxCondition W) {Q : Type} [Group Q] [TopologicalSpace Q] {C : HyperbolicCurves.Cu F Q}
    (hJ : C.J = W.J) {g n : ℕ} {a b : Fin g → Q} {y : Fin (n + 1) → Q} (marking : C.IsCuspMarking ⊤ a b y) : 2 ≤ g := by
  obtain ⟨Y, -, E, ⟨M, S, k, G, J, I⟩, none, hE⟩ := complete
  obtain ⟨L, hL, genus⟩ := marking.2.1
  obtain rfl : L = M := SetLike.coe_injective (by simp only [hL, coe_field_eq_fibreSums_top G J, Cu.LayerFunctionSet, Cu.LayerAutomorphismSet, hJ, hE, Subgroup.mem_top])
  have closed := ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion.gn_of_gq (Y := Y) (show IsProPCurveGroup p ∅ k from ⟨⟨G.1.1, G.1.2.1, G.1.2.2.1, G.1.2.2.2.1, Set.finite_empty⟩,
    G.2.1, G.2.2.1, G.2.2.2.trans (by_contra fun e => (exists_cusp_of_nu_ne G J I e).elim none)⟩)
  exact Y.sf.1.trans (genus_unique₂ genus closed).le

theorem exists_marking (odd : p ≠ 2) {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] {k : ℕ} {G : CuspidalGraphOfGroups Q k 0}
    {α : E →* MulAut Q} {P : Set (E × padicAbsGaloisGroup p)} {h : F.Au → Q} {A : Subgroup Q} (vertex : MotivicMarkedExtensions.CurveAtEachPlace.IsProPGroupOfCurve G α P W h A)
    (cusps : W.C4) : CompactSpace A ∧ ∃ (C : HyperbolicCurves.Cu F A) (g n : ℕ) (a b : Fin g → A) (y : Fin (n + 1 + 1) → A),
      C.IsProPGroupOfCurve₂ ∧ C.J = W.J ∧ (∀ s ∈ W.J, (C.π s).1 = h s) ∧ C.IsCuspMarking ⊤ a b y ∧ 2 ≤ n := by
  obtain ⟨-, hom, image, levels, -⟩ := vertex
  obtain ⟨S, finite, hS, u, mem, transcendental⟩ := W.lv
  lift S to Finset F.Ω using finite
  obtain ⟨fg, trdeg, constants, algebraic, -⟩ := isCurve_adjoin_of_transcendental F.dim S (Set.empty_subset _) mem transcendental
  have range := (range_adjoin_eq_Fx_union_Cs (K := PadicAlgCl p) (S : Set F.Ω)).trans hS.symm
  have hJ : W.J = F.PointwiseFixingSubgroup (IntermediateField.adjoin (PadicAlgCl p) (S : Set F.Ω)) := by
    refine le_antisymm (fun s hs => ?_) ((Fx_le_Fx_of_subset (Set.union_subset (IntermediateField.subset_adjoin _ _)
      (t := F.ConstantField₃) fun _ ⟨z, e⟩ => e ▸ IntermediateField.algebraMap_mem _ z)).trans hS.ge)
    obtain ⟨w, rfl⟩ := range.ge hs
    exact mem_Fx_iff_forall_apply_eq.2 fun z hz => w.1.commutes ⟨z, hz⟩
  generalize IntermediateField.adjoin (PadicAlgCl p) (S : Set F.Ω) = M at *
  have keeps (g) : W.NormalisesGroupAndCusps (restrictScalarsToAut M g) := geometric_le_curveStabilizer W (hJ.ge (mem_Fx_iff_forall_apply_eq.2 fun z hz => g.commutes ⟨z, hz⟩))
  have geometric (u) : restrictScalarsToAutOnGe M u ∈ W.J := range.le ⟨u, rfl⟩
  let f : ProPGrothendieck.Ge M →* Q := .mk' (fun u => h (restrictScalarsToAutOnGe M u)) fun a b => by
    rw [map_mul, (hom _ (geometric a)).2 _ (geometric b)]
  have continuous : Continuous f := continuous_of_continuousAt_one f fun U hU => by
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
      (mem_interior_iff_mem_nhds.2 (f.map_one ▸ hU))
    obtain ⟨H, isOpen, hH⟩ := levels N.toOpenSubgroup
    exact mem_of_superset (x := (H.comap (restrictScalarsToAutOnGe M) : Set (ProPGrothendieck.Ge M))) ((isOpen_comap_restrictScalarsToAutOnGe isOpen.2.1).mem_nhds (one_mem _))
      fun u hu => interior_subset (s := U) (hN ((hH _).1 hu).2)
  let q : ProPGrothendieck.Ge M →* A := f.codRestrict A fun u => image.le ⟨_, geometric u, rfl⟩
  have quotient : IsProPCurveGroup p (CurvesOverTowers.diC M W) q := by
    refine ⟨⟨fg, trdeg, constants, algebraic, finite_comap_cusps range⟩, continuous.subtype_mk _, fun y => ?_,
      Subgroup.ext fun u => Subtype.ext_iff.trans ((hom _ (geometric u)).1.trans (mem_kernel_iff range keeps u))⟩
    obtain ⟨s, hs, e⟩ := image.ge y.2
    obtain ⟨u, rfl⟩ := range.ge hs
    exact ⟨u, Subtype.ext e⟩
  obtain ⟨compact, -, t, B, π, map, hI⟩ := HyperbolicCurves.existsUnramifiedContinuousMap_holds p F odd _ _ _ q quotient
  obtain ⟨V, hV⟩ := cusps
  obtain ⟨g, n, a, b, y, marking, -, hn⟩ := exists_cusps_of_two_missing_points (A := ⟨t, B, _, π, map⟩) odd (g := 0) (l := Fin.elim0)
    (linearIndependent_empty_type (ι := Fin 0)) (·.elim0) quotient rfl hI (V := V)
    (fun i => ⟨Pl_iff_Pl_padic.2 (W.st _ (hV i).1).1, (comap_mem_cusps_iff keeps _).2 (hV i).1, fun j u hu e =>
      ((hV j).2 i _ (geometric ⟨u, hu⟩) (smul_valuationSubring_eq_iff₂.2 fun z => SetLike.ext_iff.1 e z)).symm⟩) (by omega)
  refine ⟨compact, ⟨t, B, _, π, map⟩, g, n, a, b, y, ⟨M, _, q, quotient, rfl, hI⟩, hJ.symm, fun s hs => ?_, marking,
    by omega⟩
  obtain ⟨u, e, hu⟩ := hI s (hJ.le hs)
  exact (congrArg Subtype.val hu).symm.trans (congrArg h (AlgEquiv.ext fun z => (e z).symm))

def IsLargeCurve {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (α : E →* MulAut Q)
    (P : Set (E × padicAbsGaloisGroup p)) (A : Subgroup Q) : Prop :=
  CompactSpace A ∧ ∃ (F : SenTheoryCharts.ClosedCurveField p) (C : HyperbolicCurves.Cu F A) (g n : ℕ) (a b : Fin g → A) (y : Fin (n + 1 + 1) → A),
    C.IsProPGroupOfCurve₂ ∧ C.IsCuspMarking ⊤ a b y ∧ 2 ≤ g ∧ 1 ≤ n ∧ 5 ≤ g + n ∧
      ∀ U ∈ 𝓝 (1 : E), HyperbolicCurves.HoldsNearIdentity₃ F fun s => ∃ e ∈ U, (e, F.res s) ∈ P ∧ ∀ κ, C.IsCompatibleAutomorphismPair s κ → ∀ u, (κ u).1 = α e u

theorem eventually_isLargeCurve : MotivicMarkedExtensions.CurveAtEachPlace.ForallTailData fun _ _ Y _ _ _ _ G α P _ =>
    ∀ᶠ O : OpenSubgroup Y.Q in atBot, ∀ A ∈ MotivicMarkedExtensions.CurveAtEachPlace.LayerVertexGroups G O.toSubgroup, IsLargeCurve α P A := by
  intro p _ Y k G pos good rigid K Ω E _ _ _ _ _ _ _ _ X ι α ha hb hα curves
  obtain ⟨N, deep⟩ := MotivicMarkedExtensions.CurveAtEachPlace.V.dp_of (MotivicMarkedExtensions.CurveAtEachPlace.V.marked_group_row_of_levels MotivicMarkedExtensions.CurveAtEachPlace.V.markedGroup_levels) MotivicMarkedExtensions.CurveAtEachPlace.V.marked_level_lemma_one_holds p Y k G pos good rigid K Ω E
    X ι α ha hb hα curves
  filter_upwards [eventually_le_atBot N, eventually_le_rank good.1 10] with O le rank A hA
  obtain ⟨F, W, h, vertex⟩ := MotivicMarkedExtensions.CurveAtEachPlace.curvesOfLayer_holds p Y k G pos good rigid K Ω E X ι α ha hb hα curves O A hA
  obtain ⟨cusps, complete⟩ := deep O le A hA F W h vertex
  obtain ⟨compact, C, g, n, a, b, y, curve, hJ, hπ, marking, hn⟩ := exists_marking Y.odd vertex cusps
  have := rank A hA _ _ (dense_closure_basis marking.1.1)
  refine ⟨compact, F, C, g, n, a, b, y, curve, marking, two_le_genus complete hJ marking, by omega, by omega,
    fun U hU => nearOne_mono (vertex.2.2.2.2.2 U hU) fun s ⟨e, he, _, pair, acts⟩ => ⟨e, he, pair, fun κ hκ u => ?_⟩⟩
  obtain ⟨v, hv, rfl⟩ := (galoisActionAndLayers_holds p F Y.odd A C curve).1 u
  rw [← (hκ.2 v hv).2.2, hπ _ (hJ.le (hκ.2 v hv).1), hπ _ (hJ.le hv), acts v (hJ.le hv), one_mul, inv_one, mul_one]

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Library
