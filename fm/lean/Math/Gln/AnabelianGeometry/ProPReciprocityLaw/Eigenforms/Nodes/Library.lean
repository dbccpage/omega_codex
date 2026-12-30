import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.ChevalleyWeil
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Curves
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Graph
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Magnus
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Weights.Frame
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part07

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
open Filter Topology AnabelianReciprocityLaw

variable {p : ℕ} [Fact p.Prime]

open ProPGrothendieck.HyperbolicCurves in
theorem Library.IsLargeCurve.isPiece (odd : p ≠ 2) {K E : Type} [Field K] [Group E] [TopologicalSpace E]
    {X : Extension K} {ι : AlgebraicClosure K →+* PadicAlgCl p} {α : E →* MulAut X.Δ}
    {P : Set (E × Gal(PadicAlgCl p/ℚ_[p]))} {A : Subgroup X.Δ} (h : IsLargeCurve α P A) {f : E → X.E}
    (hf : Tendsto f (𝓝 1) (𝓝 1)) (hα : ∀ e y, (α e y).1 = f e * y * (f e)⁻¹)
    (hP : ∀ z ∈ P, ∀ y, ι (X.proj (f z.1) y) = z.2 (ι y)) : IsPiece X ι A := by
  obtain ⟨compact, F, C, g, n, a, b, y, curve, marking, genus, hn, large, near⟩ := h
  have acts {U} (hU : U ∈ 𝓝 (1 : X.E)) : HoldsNearIdentity₃ F fun s => ∃ e ∈ U, ∀ κ, C.IsCompatibleAutomorphismPair s κ → ActsBy X ι A e (F.res s) κ :=
    nearOne_mono (near _ (hf hU)) fun s ⟨e, he, pair, h⟩ =>
      ⟨f e, he, fun κ hκ => ⟨hP _ pair, fun u => by rw [h κ hκ, hα]⟩⟩
  have lifts {R} (hR : HoldsNearIdentity₃ F fun s => ∀ κ, C.IsCompatibleAutomorphismPair s κ → R (F.res s) κ) : HasLifts X ι A R := fun U hU => by
    obtain ⟨S, finite, hS⟩ := nearOne_and (nearOne_and (acts hU) hR) ((galoisActionAndLayers_holds p F odd A C curve).2.2.1 ⊤).1
    obtain ⟨N, hN⟩ := p3_op' odd C.mp.rc.1 finite
    filter_upwards [N.mem_nhds_one] with σ hσ
    obtain ⟨s, hs, rfl⟩ := (hN σ).1 hσ
    obtain ⟨⟨⟨e, he, h⟩, hR⟩, κ, hκ, -⟩ := hS s hs
    exact ⟨e, he, κ, h κ hκ, hR κ hκ⟩
  refine ⟨(isCompact_iff_compactSpace.2 compact).isClosed, lifts ⟨∅, Set.finite_empty, fun _ _ _ _ => trivial⟩, ?_,
    fun t ht ne w hw => ?_⟩
  · obtain ⟨x, T, span, hT⟩ := exists_commutatorsSpan odd curve marking hn large (acts univ_mem)
    refine ⟨_, x, T, by omega, span, fun κ mem => ?_⟩
    obtain ⟨s, ⟨e, -, h⟩, hκ⟩ := hT κ mem
    exact ⟨e, _, h κ hκ⟩
  · obtain ⟨m, c, z, hz, nonzero, weight⟩ := exists_cycle odd curve ht marking genus ne hw
    exact ⟨m, c, z, hz, nonzero, lifts weight⟩

theorem nodeGivesPieces (framed : Weights.WeilIsFramed p) : NodeGivesPieces p := by
  rintro g K _ _ X ι weil ⟨y, ne, node⟩
  obtain ⟨k, R, M, hj, hπ, weights⟩ := (framed g K X weil).marked.some
  let Y : ProPGrothendieck.SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p :=
    { Q := X.Δ, g, a := M.S.a, b := M.S.b, odd := weil.odd, pro := M.S.pro
      sf := ⟨weil.genus, by simpa [ProPGrothendieck.CuspidalExtension.rel, ProPGrothendieck.rel] using M.S.one, fun D _ _ hD u v h => by
        simpa [funext_iff] using M.S.univ D hD u v 1 (by simpa [ProPGrothendieck.CuspidalExtension.rel, ProPGrothendieck.rel] using h)⟩ }
  have tendsto : Tendsto (Subtype.val : R → X.E) (𝓝 1) (𝓝 1) := continuous_subtype_val.tendsto 1
  have pairs : ∀ z ∈ ProPGrothendieck.MotivicMarkedExtensions.PairsOverPlace M.π.toMonoidHom ι, ∀ y, ι (X.proj z.1.1 y) = z.2 (ι y) := fun z hz y =>
    (congrArg ι (hπ z.1 y).symm).trans (hz y)
  have conj (e : R) (u : X.Δ) : (e * M.j u * e⁻¹).1 = e.1 * u * e.1⁻¹ := congrArg (e.1 * · * e.1⁻¹) (hj u)
  obtain ⟨m, G, α, pos, good, rigid, hα, curves⟩ := ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.gc_holds p Y k (AlgebraicClosure K) R M ι rfl rfl
    (weights ι) y ne (((tendsto.comp (continuous_fst.tendsto 1)).eventually node).mono fun z h hz =>
      (h ⟨z.2, pairs z hz⟩).imp fun q hq => ⟨_, hq, Subtype.ext ((hj _).trans (conj z.1 y).symm)⟩)
  obtain ⟨N, large⟩ := eventually_atBot.1
    (Library.eventually_isLargeCurve p Y m G pos good rigid k (AlgebraicClosure K) R M ι α rfl rfl hα curves)
  obtain ⟨V₀, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one N.isOpen N.one_mem
  have : Nonempty (OpenNormalSubgroup Y.Q) := ⟨V₀⟩
  refine ((eventually_isDecomposition p Y m G pos good rigid).and (eventually_le_atBot V₀)).frequently.mono ?_
  rintro V ⟨⟨n, A, vertices, decomposition⟩, deep⟩
  exact ⟨n, A, decomposition, fun i => Library.IsLargeCurve.isPiece (X := X) weil.odd
    (large V.toOpenSubgroup (fun _ h => le (deep h)) _ (vertices i)) tendsto
    (fun e u => (hj _).symm.trans ((congrArg Subtype.val (hα e u)).trans (conj e u))) pairs⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
