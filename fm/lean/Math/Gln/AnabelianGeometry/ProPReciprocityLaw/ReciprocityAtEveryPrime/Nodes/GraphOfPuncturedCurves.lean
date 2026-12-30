import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GraphOfPuncturedCurves.CurvesAtVertices
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GraphOfPuncturedCurves.MarkedGraphOfGroupsComparison
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GraphOfPuncturedCurves.LocalLawHypotheses
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GraphOfPuncturedCurves.NodalLocalLawStatement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Filter Topology AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AnabelianReciprocityLaw AnabelianReciprocityLaw.Weights Nodes.Graph

variable {p : ℕ} [Fact p.Prime]

namespace Graph
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem isClosed_normalizer {D : Subgroup E} (hD : IsClosed (D : Set E)) :
    IsClosed (Subgroup.normalizer (D : Set E) : Set E) := by
  have : (Subgroup.normalizer (D : Set E) : Set E) =
      ⋂ d ∈ D, (fun e => e * d * e⁻¹) ⁻¹' D ∩ (fun e => e⁻¹ * d * e) ⁻¹' D := by
    ext e
    rw [Set.mem_iInter₂]
    exact ⟨fun h d hd => ⟨(Subgroup.mem_normalizer_iff.1 h d).1 hd, (Subgroup.mem_normalizer_iff''.1 h d).1 hd⟩,
      fun h => Subgroup.mem_normalizer_iff.2 fun d => ⟨fun hd => (h d hd).1, fun hd => by simpa [mul_assoc] using (h _ hd).2⟩⟩
  exact this ▸ isClosed_biInter fun d _ => (hD.preimage (by fun_prop)).inter (hD.preimage (by fun_prop))

theorem induces {K : Type} [Field K] {X : Extension K} {ι : AlgebraicClosure K →+* PadicAlgCl p} {Ψ}
    (hΨ : (Marking.id X).Induces ι (globalGalois _) Ψ) {G : GraphOfGroups p X.Δ} {v} (C : PuncturedCurve p (G.cusps v))
    (f : C.E →* X.E) (continuous : Continuous f) (incl : ∀ x, f (C.incl x) = x.1.1)
    (proj : ∀ e y, ι (X.proj (f e) y) = C.proj e (ι y)) : G.Induces C Ψ := by
  intro N hN
  obtain ⟨S, hS, le⟩ := (mem_nhds_subtype _ _ _).1 hN
  obtain ⟨R, hR, small⟩ := exists_nhds_split_inv hS
  have tends : Tendsto (fun e => (C.proj e).toRingEquiv) (𝓝 1) (globalGalois _) :=
    tendsto_iInf.2 fun c => tendsto_principal.2 <| C.continuous_proj.tendsto' 1 1 (map_one _) <|
      (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) c).mem_nhds (one_mem _)
  filter_upwards [tends.eventually (hΨ R hR), (continuous.tendsto' 1 1 f.map_one).eventually_mem hR]
    with e ⟨e', he', above, conj⟩ he
  refine ⟨⟨e' / f e, X.proj.div_mem_ker_iff.2 (AlgEquiv.ext fun y => ι.injective ((above y).trans (proj e y).symm))⟩,
    le (small _ he' _ he), fun x => Subtype.ext ((conj x).trans ?_)⟩
  change e' * x.1.1 * e'⁻¹ = e' / f e * (C.act e x).1.1 * (e' / f e)⁻¹
  simp [← incl, C.incl_act, div_eq_mul_inv, mul_assoc]

end Graph

theorem locally_graph_of_punctured_curves_of_nodalLocalLaw (law : NodalLocalLaw p) (covers : CoversAreCurves p) (framed : Dyadic.Weights.WeilIsFramed p) :
    NodeGivesGraphOfPuncturedCurves₂ p := by
  intro g K _ _ X ι Ψ hX hΨ node
  obtain ⟨Γ, a, b, h⟩ := exists_hypotheses ι (framed g K X hX)
  obtain ⟨ε, hε⟩ := CurveSurfaceGroup.exists_compatible_primitiveRoots p (PadicAlgCl p)
  obtain ⟨k, G, pos, good, rigid, isOpen, exact, C, u, curves⟩ := law _ _ _ g a b ε h (hasNode_over h node) hε
  have continuous := h.2.1
  have : CompactSpace X.Δ := (localKerEquiv X ι).toHomeomorph.compactSpace
  let H := ofMarkedRigidGraph (kerEquiv X ι Γ) hX.surface.1 pos good rigid
  refine ⟨H, fun v => ?_⟩
  have compact := (good.1.1 v).1.isCompact
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 compact
  have : CompactSpace (MarkedGraphOfGroups.VertexStabiliser₂ G v) := isCompact_iff_compactSpace.1 <| IsClosed.isCompact <|
    (Subgroup.isClosed_of_isOpen _ isOpen).inter <|
      isClosed_normalizer (D := (G.D v).map (Subgroup.subtype _)) (compact.image continuous_subtype_val).isClosed
  have embedding : IsClosedEmbedding (MarkedGraphOfGroups.inc G v) := (continuous_subtype_val.subtype_val.subtype_mk _).isClosedEmbedding
    fun a b h => Subtype.ext (Subtype.ext (congrArg (fun e : MarkedGraphOfGroups.VertexStabiliser₂ G v => e.1) h))
  have range : IsOpen ((MarkedGraphOfGroups.prj (projOver X ι Γ) (MarkedGraphOfGroups.VertexStabiliser₂ G v)).range : Set (padicAbsGaloisGroup p)) := by
    rw [MarkedGraphOfGroups.prj, MonoidHom.range_comp, MonoidHom.range_comp, Subgroup.range_subtype, (exact v).1]
    exact Γ.isOpen.isOpenMap_subtype_val _ <| (MonoidHom.isOpenQuotientMap_of_isQuotientMap
      (continuous.isClosedMap.isQuotientMap continuous h.2.2.1)).isOpenMap _ isOpen
  have ker : (MarkedGraphOfGroups.prj (projOver X ι Γ) (MarkedGraphOfGroups.VertexStabiliser₂ G v)).ker = (MarkedGraphOfGroups.inc G v).range := by
    refine le_antisymm (fun e he => ?_) <|
      Set.range_subset_iff.2 fun d => (congrArg Subtype.val (MonoidHom.mem_ker.1 d.1.2) :)
    obtain ⟨d, hd, h⟩ := (exact v).2.le ⟨e.2, Subtype.ext he⟩
    exact ⟨⟨d, hd⟩, Subtype.ext h⟩
  obtain ⟨A, f, hf, incl, proj⟩ := exists_puncturedCurve (z := H.cusps v) covers (curves v) hε embedding
    (continuous.comp continuous_subtype_val).subtype_val range ker (H.isPuncturedGroup v)
    (comapEquiv (kerEquiv X ι Γ) (G.D v)) (flagEquiv G v) fun _ => Subtype.ext ((kerEquiv X ι Γ).apply_symm_apply _)
  exact ⟨A, induces hΨ A ((inclusionOver X ι Γ).comp ((Subgroup.subtype _).comp f))
    ((continuous_inclusionOver X ι Γ).comp hf.subtype_val) (fun x => congrArg (inclusionOver X ι Γ ·.1) (incl x))
    fun e => proj e ▸ (f e).1.1.2⟩

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
