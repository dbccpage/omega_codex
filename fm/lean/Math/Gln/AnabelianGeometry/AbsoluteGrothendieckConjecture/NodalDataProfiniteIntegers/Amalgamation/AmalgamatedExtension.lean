import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Amalgamation.GluedExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.GluedExtension.Main

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction Filter Topology
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Cmp Over IsEdgeExtension am_cont am_tube am_cmp_map am_over_map am_K am_S am_A am_A_surj)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {k n : ℕ} {S : NodalGraphShape k n}
  {B : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (B v)] {pr : ∀ v : Fin (S.r + 1), B v →* Γ}
  {y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker} {Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e))}
  {F : Type} [Group F] {i : ∀ v : Fin (S.r + 1), (pr v).ker →* F} {t : Fin k → F}

variable [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
  [∀ v : Fin (S.r + 1), IsTopologicalGroup (B v)] [∀ v : Fin (S.r + 1), CompactSpace (B v)]
  [∀ v : Fin (S.r + 1), T2Space (B v)]
  [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem edge_relations_of_isEdgeExtension (hpr : ∀ v, Continuous (pr v)) (hU : IsProfiniteFundamentalGroup y i t)
    (hE : ∀ e : Fin k, IsEdgeExtension (pr _) (pr _) (y _ (S.ft e)) (y _ (S.fo e)) (Q e)) : am_K Q i t := by
  intro e c1 c2 hc
  have : ∀ v, CompactSpace (pr v).ker := fun v =>
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage (hpr v) : IsClosed ((pr v).ker : Set (B v))).isCompact
  let T : Subgroup ((pr (S.vt e)).ker × (pr (S.vo e)).ker) :=
    ((MulAut.conj (t e)).toMonoidHom.comp ((i _).comp (MonoidHom.snd _ _))).eqLocus ((i _).comp (MonoidHom.fst _ _))
  have hT : IsClosed (T : Set ((pr (S.vt e)).ker × (pr (S.vo e)).ker)) :=
    isClosed_eq ((continuous_const.mul ((hU.1 _).comp continuous_snd)).mul continuous_const)
      ((hU.1 _).comp continuous_fst)
  let m := (pr (S.vt e)).ker.subtype.prodMap (pr (S.vo e)).ker.subtype
  have hm : IsClosed (T.map m : Set (B (S.vt e) × B (S.vo e))) :=
    (hT.isCompact.image (continuous_subtype_val.prodMap continuous_subtype_val)).isClosed
  have hy : (y _ (S.ft e), (y _ (S.fo e))⁻¹) ∈ T := by
    change t e * i _ (y _ (S.fo e))⁻¹ * (t e)⁻¹ = i _ (y _ (S.ft e))
    rw [eq_inv_of_mul_eq_one_right (hU.2.1 e), map_inv]
    group
  obtain ⟨⟨d1, d2⟩, hd, he⟩ := Subgroup.topologicalClosure_minimal _
    ((Subgroup.zpowers_le (H := T.map m)).2 ⟨_, hy, rfl⟩) hm (((hE e).2.2.2 _).1 ⟨hc, c1.2⟩)
  obtain rfl : d1 = c1 := Subtype.ext (congrArg Prod.fst he)
  obtain rfl : d2 = c2 := Subtype.ext (congrArg Prod.snd he)
  exact hd

theorem amalgamation_holds₂ (p : ℕ) [Fact p.Prime] : AmalgamationOfVertexExtensions p := by
  intro hL Γ k n S B _ _ _ _ _ _ pr y Q F _ _ _ _ _ _ i t _ hpr hE hU
  have : ∀ v, CompactSpace (pr v).ker := fun v => isCompact_iff_compactSpace.mp
    (isClosed_singleton.preimage (hpr v).1 : IsClosed ((pr v).ker : Set (B v))).isCompact
  have hQ : ∀ e, ∀ η ∈ Q e, pr _ η.1 = pr _ η.2 := fun e => (hE e).2.1
  have c0 : ∀ v, Continuous fun x : (∀ v : Fin (S.r + 1), B v) × ∀ e : Fin k, B (S.vt e) × B (S.vo e) => x.1 v :=
    fun v => (continuous_apply v).comp continuous_fst
  have c1 : ∀ e, Continuous fun x : (∀ v : Fin (S.r + 1), B v) × ∀ e : Fin k, B (S.vt e) × B (S.vo e) => x.2 e :=
    fun e => (continuous_apply e).comp continuous_snd
  have hc : IsClosed {x | x ∈ am_S pr Q} := by
    change IsClosed ({x : (∀ v, B v) × ∀ e : Fin k, B (S.vt e) × B (S.vo e) | ∀ v, pr v (x.1 v) = pr 0 (x.1 0)} ∩
      {x : (∀ v, B v) × ∀ e : Fin k, B (S.vt e) × B (S.vo e) | ∀ e, x.2 e ∈ Q e ∧ pr _ (x.2 e).1 = pr 0 (x.1 0)})
    simp only [Set.setOf_forall]
    refine IsClosed.inter (isClosed_iInter fun v => ?_) (isClosed_iInter fun e => IsClosed.and ?_ ?_)
    · exact isClosed_eq ((hpr v).1.comp (c0 v)) ((hpr 0).1.comp (c0 0))
    · exact (hE e).1.preimage (c1 e)
    · exact isClosed_eq ((hpr _).1.comp (continuous_fst.comp (c1 e))) ((hpr 0).1.comp (c0 0))
  have : CompactSpace (am_S pr Q) := isCompact_iff_compactSpace.mp hc.isCompact
  exact exists_glued_extension (am_A hQ) hpr hU (hL k n S _ y F i t hU) (edge_relations_of_isEdgeExtension (fun v => (hpr v).1) hU hE)
    (fun e => (((hE e).2.2.2 _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))).1) hQ
    (fun v => (c0 v).comp continuous_subtype_val) (fun e => (c1 e).comp continuous_subtype_val)
    (am_A_surj hQ (fun v => (hpr v).2) fun e => (hE e).2.2.1)

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
