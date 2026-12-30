import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.Zeros.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField Topology
theorem continuous_uncurry_action_of_eventually_mem_open {E Q : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (κ : E →* MulAut Q)
    (c : ∀ g, Continuous (κ g)) (h : ∀ N : OpenSubgroup Q, ∀ᶠ g in 𝓝 1, ∀ u, u⁻¹ * κ g u ∈ N) : Continuous fun z : E × Q => κ z.1 z.2 := continuous_iff_continuousAt.2 fun z => by
  have t : Tendsto (fun w : E × Q => w.2⁻¹ * κ (z.1⁻¹ * w.1) w.2) (𝓝 z) (𝓝 1) := fun V v => by
    obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 v)
    exact (((continuous_fst.const_mul z.1⁻¹).tendsto' z 1 (by simp)).eventually (h N.toOpenSubgroup)).mono fun w a => interior_subset (n (a _))
  simpa [ContinuousAt, Function.comp_def] using ((c z.1).tendsto _).comp ((continuous_snd.tendsto z).mul t)
theorem ge_gal {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (S : Set Ω) [Algebra.IsAlgebraic (adjoin K S) Ω] : ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E)
    (_ : CompactSpace E) (_ : TotallyDisconnectedSpace E) (ι : E →* (Ω ≃ₐ[K] Ω)), ι.range = fixingSubgroup _ S ∧ (∀ g x, ∀ᶠ s in 𝓝 g, ι s x = ι g x) ∧
      ∀ U ∈ 𝓝 (1 : E), ∃ T : Finset Ω, ∀ g, (∀ x ∈ T, ι g x = x) → g ∈ U := by
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K S)
  have l : fixingSubgroup (Ω ≃ₐ[K] Ω) S ≤ (adjoin K S).fixingSubgroup := (le_iff_le _ _).1 (adjoin_le_iff.2 fun x a g => g.2 ⟨x, a⟩)
  exact ⟨Ω ≃ₐ[adjoin K S] Ω, _, _, inferInstance, inferInstance, inferInstance, .mk' (·.restrictScalars _) fun _ _ => rfl,
    Subgroup.ext fun s => ⟨by rintro ⟨g, rfl⟩ x; exact g.commutes ⟨x, subset_adjoin _ _ x.2⟩, fun m => ⟨(adjoin K S).fixingSubgroupEquiv ⟨s, l m⟩, rfl⟩⟩, fun g x => RestrictedRamification.eventually_algEquiv_apply_eq₃ g x, fun _ => hs_fin⟩
theorem ge_ex {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : HyperbolicCurves.Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) {R : X.Au → Prop} (hR : HyperbolicCurves.HoldsNearIdentity₃ X R) : ∃ (S : Set X.Ω) (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
    (_ : TotallyDisconnectedSpace E) (ι : E →* X.Au) (κ : E →* MulAut Y.Q), S.Finite ∧ ι.range = X.PointwiseFixingSubgroup S ∧ (∀ g, R (ι g) ∧ A.IsCompatibleAutomorphismPair (ι g) (κ g)) ∧ (Continuous fun z : E × Y.Q => κ z.1 z.2) ∧ Continuous (X.res.comp ι) ∧
      ∀ P : E → Prop, (∀ᶠ g in 𝓝 1, P g) ↔ HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ g, ι g = s → P g := by
  have ga := galoisActionAndLayers_holds p X Y.odd _ A tg
  obtain ⟨S, f, hS⟩ := nearOne_inter hR (ga.2.2.1 ⊤).1
  have d : Algebra.trdeg ℚ_[p] X.Ω = 1 := by rw [← trdeg_add_eq ℚ_[p] (Qb p) (A := X.Ω), X.dim, trdeg_eq_zero, zero_add]
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d (adjoin ℚ_[p] (insert A.t S)) (subset_adjoin _ _ (Set.mem_insert _ _)) fun a => A.mp.rc.1 (a.tower_top _)).2
  obtain ⟨E, _, _, _, _, _, ι, r, l, u⟩ := ge_gal (K := ℚ_[p]) (insert A.t S)
  have h := fun g => hS (ι g) (Fx_le_Fx_of_subset (Set.subset_insert _ _) (r.le ⟨g, rfl⟩))
  choose k hk _ using fun g => (h g).2
  have ev : ∀ P : E → Prop, (∀ᶠ g in 𝓝 1, P g) ↔ HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ g, ι g = s → P g := fun P =>
    ⟨fun a => (u _ a).elim fun T b => ⟨T, T.finite_toSet, by rintro _ m g rfl; exact b g (mem_Fx_iff_forall_apply_eq.1 m)⟩, fun ⟨T, a, b⟩ =>
      ((eventually_all_finite a).2 fun x _ => l 1 x).mono fun g m => b (ι g) (mem_Fx_iff_forall_apply_eq.2 (by simpa using m)) g rfl⟩
  let κ : E →* MulAut Y.Q := .mk' k fun a b => ga.2.1 _ _ _ (hk _) (map_mul ι a b ▸ galois_action_graph_mul (hk a) (hk b))
  have c : Continuous (X.res.comp ι) := RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ _ fun g a => (l g (X.c a)).mono fun s e => X.c.injective ((c_res_eq_apply_c (ι s) a).trans (e.trans (c_res_eq_apply_c (ι g) a).symm))
  refine ⟨_, E, _, _, ‹_›, ‹_›, ‹_›, ι, κ, f.insert _, r, fun g => ⟨(h g).1, hk g⟩, continuous_uncurry_action_of_eventually_mem_open κ (fun g => (hk g).1) fun N => (ev _).2 (nearOne_mono (ga.2.2.1 N).1 ?_), c, ev⟩
  rintro _ ⟨μ, a, b⟩ g rfl
  obtain rfl := ga.2.1 _ _ _ a (hk g)
  exact b
theorem subnormal_comap_res_comp {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (n : ℕ) : ∀ B, Birational₂.IsSubnormalUpToFiniteIndex n B → ∃ R, HyperbolicCurves.HoldsNearIdentity₃ X R ∧ ∀ (E : Type) [Group E] [TopologicalSpace E] (ι : E →* X.Au), Continuous (X.res.comp ι) → (∀ g, R (ι g)) → IsClosedSubnormal (B.comap (X.res.comp ι)) := by
  induction n with
  | zero => rintro _ rfl; exact ⟨fun _ => True, ⟨∅, Set.finite_empty, fun _ _ => trivial⟩, fun E _ _ ι _ _ => ⟨0, fun _ => ⊤, rfl, rfl, fun _ => ⟨isClosed_univ, le_rfl, fun _ _ _ _ => trivial⟩⟩⟩
  | succ n ih =>
  rintro B ⟨c, D, le, st, sd⟩
  obtain ⟨R, a, b⟩ := ih D sd
  rcases st with st | st
  · exact ⟨_, nearOne_inter a (Nr_res_mem_of_closed_relIndex_ne_zero c st X), fun E _ _ ι k r => (show D.comap (X.res.comp ι) = B.comap (X.res.comp ι) from Subgroup.ext fun g => ⟨(r g).2, fun o => le o⟩) ▸ b E ι k fun g => (r g).1⟩
  refine ⟨R, a, fun E _ _ ι k r => ?_⟩
  obtain ⟨s, f, f0, f1, f2⟩ := b E ι k r
  refine ⟨s + 1, fun i => i.casesOn (B.comap (X.res.comp ι)) f, rfl, f1, fun i => ?_⟩
  cases i with
  | zero => exact ⟨c.preimage k, fun g o => f0.ge (le o), fun g o u v => by simpa using (show _ ∈ B from st.conj_mem ⟨_, le v⟩ v ⟨_, f0.le o⟩)⟩
  | succ i => exact f2 i
end ProPGrothendieck.CurvesOverTowers
