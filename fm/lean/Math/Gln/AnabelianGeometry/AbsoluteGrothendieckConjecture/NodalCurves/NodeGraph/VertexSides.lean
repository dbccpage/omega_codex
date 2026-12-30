import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.EdgeEnds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.MirrorFlags
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.NodeSwap

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [T2Space D] [TotallyDisconnectedSpace D] {n k : ℕ} {x : Fin n → F} {c : Fin k → F} {i i' : F →* D}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
  [MulAction D V] [ContinuousSMul D V] {o t : procyclicCosetSpace (Fam i i' x c) → V}
  {R : ℕ} {rr : Fin R → V} {ωs : Fin (n + (k + k)) × Bool → Fin R} {xs : Fin (n + (k + k)) × Bool → D}
  (hRe : ∀ f, xs f • rr (ωs f) = baseEdgeEndpoint (Fam i i' x c) o t f)
  (hside : ∀ v : V, stabilizerInConjImage i v ∨ stabilizerInConjImage i' v)
include hRe hside

omit [TotallyDisconnectedSpace F] [CompactSpace V] [TotallyDisconnectedSpace V] in
theorem node_edge_ends_sides (hdl : pre_Dlt x i i') (hT : isProfiniteTreeModP p (Fam i i' x c) V o t) (r0 : D →* F)
    (hr0 : Continuous r0) (hri : ∀ z, r0 (i z) = z) (hri' : ∀ z, r0 (i' z) = z) (hi : Continuous i)
    (hi' : Continuous i') (hc : ∀ j, c j ∉ Cusp x) (j : Fin k) (s : Bool) :
    stabilizerInConjImage i (rr (ωs (Fin.natAdd n (Fin.castAdd k j), s))) ∧
      ¬ stabilizerInConjImage i (rr (ωs (Fin.natAdd n (Fin.natAdd k j), s))) := by
  have hI : ∀ f, stabilizerInConjImage i (rr (ωs f)) ↔ stabilizerInConjImage i (baseEdgeEndpoint (Fam i i' x c) o t f) := fun f => by
    rw [← hRe f, stabilizerInConjImage_smul_iff]
  have hfx : ∀ f, ∀ z ∈ Cyc (Fam i i' x c f.1), z ∈ stabilizer D (baseEdgeEndpoint (Fam i i' x c) o t f) :=
    fun f z hz => edge_group_fixes_ends p hT f z hz
  have hN := fun v : V => pre_node hdl r0 hr0 hri hri' hi hi' (hc j) v
  refine ⟨(hI _).2 ?_, fun h => ?_⟩
  · refine (hside _).resolve_right ((hN _).1 fun z hz => hfx _ z ?_)
    rwa [pre_fam_i]
  · refine (hN _).2 (fun z hz => hfx _ z ?_) ((hI _).1 h)
    rwa [pre_fam_i']

variable (hST : FixesTwoVerticesFixesEdge p) (hP : ProP p D) (hT : isProfiniteTreeModP p (Fam i i' x c) V o t)
  (hm : ∀ s, MaxCyc (Fam i i' x c s))
  (hnc : ∀ s s', s ≠ s' → ¬ ConjCyc (Fam i i' x c s) (Fam i i' x c s'))
  (hmal : ∀ (s : Fin (n + (k + k))) (u : D), u ∉ Cyc (Fam i i' x c s) →
    Cyc (Fam i i' x c s) ⊓ Cyc (u * Fam i i' x c s * u⁻¹) = ⊥)
  (τ : D ≃* D) (hτ : Continuous τ) (hinv : ∀ d, τ (τ d) = d) (σ : V → V) (hss : ∀ v, σ (σ v) = v)
  (hsg : ∀ (g : D) (v : V), σ (g • v) = τ g • σ v)
  (hst : ∀ (v : V) (d : D), d ∈ stabilizer D v ↔ τ d ∈ stabilizer D (σ v))
  (hR : isReducedTree (Fam i i' x c) V o t) (hdl : pre_Dlt x i i') (hτi : ∀ u, τ (i u) = i' u)
  (hτi' : ∀ u, τ (i' u) = i u) (tt : Fin n → D) (htt : ∀ b, τ (tt b) = (tt b)⁻¹)
  (hrel : ∀ b, i (x b) = tt b * i' (x b) * (tt b)⁻¹)
include hST hP hT hm hnc hmal hτ hinv hss hsg hst hR hdl hτi hτi' htt hrel

omit [TotallyDisconnectedSpace F] in
theorem cusp_edge_exactly_one_end_on_side (b : Fin n) :
    (stabilizerInConjImage i (rr (ωs (Fin.castAdd (k + k) b, false))) ↔
      ¬ stabilizerInConjImage i (rr (ωs (Fin.castAdd (k + k) b, true)))) ∧
    σ (o (baseEdge (Fam i i' x c) (Fin.castAdd (k + k) b))) =
      (tt b)⁻¹ • t (baseEdge (Fam i i' x c) (Fin.castAdd (k + k) b)) ∧
    σ (t (baseEdge (Fam i i' x c) (Fin.castAdd (k + k) b))) =
      (tt b)⁻¹ • o (baseEdge (Fam i i' x c) (Fin.castAdd (k + k) b)) := by
  obtain ⟨h1, h2⟩ := pre_cusp p hST hP hT hm hnc hmal τ hτ hinv σ hss hsg hst hR hdl hτi hτi' hside
    (htt b) (hrel b) (pre_fam_b i i' x c b)
  refine ⟨?_, by rw [← h1, inv_smul_smul], by rw [← h2, inv_smul_smul]⟩
  have hI : ∀ f, stabilizerInConjImage i (rr (ωs f)) ↔ stabilizerInConjImage i (baseEdgeEndpoint (Fam i i' x c) o t f) := fun f => by
    rw [← hRe f, stabilizerInConjImage_smul_iff]
  rw [hI, hI]
  show stabilizerInConjImage i (o _) ↔ ¬ stabilizerInConjImage i (t _)
  constructor
  · intro ha hb
    have := stabilizerInConjImage_smul (tt b) (stabilizerInConjImage_involution τ hinv hτi σ hst ha)
    rw [h1] at this
    exact not_stabilizerInConjImage_both p hdl hT hR hm _ ⟨hb, this⟩
  · intro hb
    by_contra ha
    have := stabilizerInConjImage_smul (tt b) (stabilizerInConjImage_involution τ hinv hτi' σ hst ((hside _).resolve_left ha))
    rw [h1] at this
    exact hb this
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
