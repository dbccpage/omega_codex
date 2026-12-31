import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements
import Mathlib.Topology.Algebra.Group.OpenMapping

namespace AbsoluteGrothendieck.SmoothCurveNoNode.VertexCurve
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_open_subgroup_subset_image {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    (ψ : E →* padicAbsGaloisGroup p) (hψ : Continuous ψ) (ho : IsOpen (ψ.range : Set (padicAbsGaloisGroup p))) {W : Set E}
    (hW : IsOpen W) (h1 : (1 : E) ∈ W) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ ∈ U, ∃ e ∈ W, ψ e = σ := by
  haveI : CompactSpace ψ.range := isCompact_iff_compactSpace.1 (ψ.range.isClosed_of_isOpen ho).isCompact
  have h2 : IsOpenMap ψ.rangeRestrict :=
    ψ.rangeRestrict.isOpenMap_of_sigmaCompact ψ.rangeRestrict_surjective (hψ.subtype_mk _)
  have h3 : IsOpen (Subtype.val '' (ψ.rangeRestrict '' W)) :=
    ho.isOpenEmbedding_subtypeVal.isOpenMap _ (h2 W hW)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h3
    ⟨1, ⟨1, h1, map_one _⟩, rfl⟩
  refine ⟨U.toSubgroup, U.isOpen, fun σ hσ => ?_⟩
  obtain ⟨_, ⟨e, he, rfl⟩, rfl⟩ := hU hσ
  exact ⟨e, he, rfl⟩

theorem isClosed_normalizer_of_isClosed₂ {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (S : Subgroup E)
    (hS : IsClosed (S : Set E)) : IsClosed (Subgroup.normalizer (S : Set E) : Set E) := by
  have : (Subgroup.normalizer (S : Set E) : Set E) =
      ⋂ h ∈ S, ((fun g : E => g * h * g⁻¹) ⁻¹' S ∩ (fun g : E => g⁻¹ * h * g) ⁻¹' S) := by
    ext g
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    refine ⟨fun k h hh => ⟨(k h).1 hh, (k _).2 (by simpa [mul_assoc] using hh)⟩, fun k h => ⟨fun hh => (k h hh).1,
      fun hh => by simpa [mul_assoc] using (k _ hh).2⟩⟩
  rw [this]
  exact isClosed_biInter fun h _ => (hS.preimage (by fun_prop)).inter (hS.preimage (by fun_prop))

variable {X : Ctx p} {A : Arith X}

theorem exists_open_box_subset {W : Set (galoisSemidirect A.ρ1)} (hW : IsOpen W) (h1 : (1 : galoisSemidirect A.ρ1) ∈ W) :
    ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ e : galoisSemidirect A.ρ1, galoisSemidirectLeft A.ρ1 e ∈ N → ((galoisSemidirectRight A.ρ1 e : A.G1) : padicAbsGaloisGroup p) ∈ U → e ∈ W := by
  have h2 : (semidirectHomeomorph A.ρ1).symm ⁻¹' W ∈ nhds ((1, 1) : X.F × A.G1) :=
    (hW.preimage (semidirectHomeomorph A.ρ1).symm.continuous).mem_nhds h1
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 h2
  obtain ⟨u', hu1, hu2, hu3⟩ := mem_nhds_iff.1 hu
  obtain ⟨v', hv1, hv2, hv3⟩ := mem_nhds_iff.1 hv
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hu2 hu3
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (A.G1_open.isOpenEmbedding_subtypeVal.isOpenMap _ hv2) ⟨1, hv3, rfl⟩
  refine ⟨N.toSubgroup, U.toSubgroup, N.isOpen, U.isOpen, fun e a b => ?_⟩
  obtain ⟨s, hs, e1⟩ := hU b
  obtain rfl : s = galoisSemidirectRight A.ρ1 e := Subtype.ext e1
  exact huv (Set.mk_mem_prod (hu1 (hN a)) (hv1 hs))

variable {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  {K : Type} [Field K] [Algebra (RatFunc (Qb p)) K] [Algebra (Qb p) K] [IsScalarTower (Qb p) (RatFunc (Qb p)) K]
  [Algebra M K] [IsScalarTower (RatFunc (Qb p)) M K]

variable (M) in
structure closedSubgroupActionData (E : Subgroup (galoisSemidirect A.ρ1)) (Φ : E →* RingAut K) : Prop where
  cl : IsClosed (E : Set (galoisSemidirect A.ρ1))
  opn : IsOpen ((A.G1.subtype.comp ((galoisSemidirectRight A.ρ1).comp E.subtype)).range : Set (padicAbsGaloisGroup p))
  inj : Function.Injective Φ
  cont : ∀ z : K, IsOpen {e : E | Φ e z = z}
  semi : ∀ (e : E) (s : Qb p), Φ e (algebraMap (Qb p) K s) =
    algebraMap (Qb p) K (((galoisSemidirectRight A.ρ1 e : A.G1) : padicAbsGaloisGroup p) s)
  fixedIffMemRange : ∀ z : K, (∀ e : E, galoisSemidirectRight A.ρ1 e = 1 → Φ e z = z) ↔ ∃ m : M, algebraMap M K m = z
  ram : ∃ S : Finset (Place (Qb p) K), ∀ (O : Place (Qb p) K) (e : E), galoisSemidirectRight A.ρ1 e = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ Φ e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : E, galoisSemidirectRight A.ρ1 d = 1 ∧ ∀ z, z ∈ O0.1 ↔ Φ d z ∈ O.1

variable [IsTopologicalGroup (galoisSemidirect A.ρ1)] [CompactSpace (galoisSemidirect A.ρ1)]
  {E : Subgroup (galoisSemidirect A.ρ1)} {Φ : E →* RingAut K}

def subgroupActionTower (h : closedSubgroupActionData M E Φ) : FinitelyRamifiedTower A where
  KK := K
  E := E
  act := Φ
  faith := h.inj
  semi := h.semi
  cont := fun z => by
    obtain ⟨W, h1, h2⟩ := isOpen_induced_iff.1 (h.cont z)
    have h3 : (1 : galoisSemidirect A.ρ1) ∈ W := by
      have : (1 : E) ∈ {e : E | Φ e z = z} := by simp
      rwa [← h2] at this
    obtain ⟨N, U, a1, a2, a3⟩ := exists_open_box_subset h1 h3
    refine ⟨N, U, a1, a2, fun e b1 b2 => ?_⟩
    have : (show E from e) ∈ {e : E | Φ e z = z} := by
      rw [← h2]
      exact a3 _ b1 b2
    exact this
  img := fun N hN => by
    haveI : CompactSpace E := isCompact_iff_compactSpace.1 h.cl.isCompact
    obtain ⟨U, h1, h2⟩ := exists_open_subgroup_subset_image (A.G1.subtype.comp ((galoisSemidirectRight A.ρ1).comp E.subtype))
      (continuous_subtype_val.comp ((sr_cont A.ρ1).comp continuous_subtype_val)) h.opn
      (W := {e : E | galoisSemidirectLeft A.ρ1 e ∈ N}) (hN.preimage ((continuous_galoisSemidirectLeft A.ρ1).comp continuous_subtype_val)) N.one_mem
    refine ⟨U, h1, fun σ hσ => ?_⟩
    obtain ⟨e, a1, a2⟩ := h2 σ hσ
    exact ⟨e, a1, a2⟩
  D_closed := h.cl.preimage (continuous_subtype_val.comp (tw_j_cont A.ρ1))
  fixX := fun e he q => (h.fixedIffMemRange _).2 ⟨_, (IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M K q).symm⟩ e he
  fin := by
    classical
    obtain ⟨B, hB⟩ := Module.Finite.fg_top (R := RatFunc (Qb p)) (M := M)
    refine ⟨B.image (algebraMap M K), fun z hz => ?_⟩
    obtain ⟨m, rfl⟩ := (h.fixedIffMemRange z).1 hz
    rw [Finset.coe_image]
    exact Submodule.apply_mem_span_image_of_mem_span (IsScalarTower.toAlgHom (RatFunc (Qb p)) M K).toLinearMap
      (by rw [hB]; trivial)
  ram := h.ram

theorem subgroupActionTower_mv (h : closedSubgroupActionData M E Φ) (d : X.F) (hd : ((semidirectKernelEquiv A.ρ1 d : (galoisSemidirectRight A.ρ1).ker) : galoisSemidirect A.ρ1) ∈ E)
    (O : Place (Qb p) K) (hO : ∀ z : K, z ∈ O.1 ↔ Φ ⟨_, hd⟩ z ∈ O.1) : (subgroupActionTower h).MapsPlaceTo₃ d O O := by
  have hd' : SemidirectProduct.inl d ∈ (subgroupActionTower h).E := hd
  refine ⟨hd', fun z => ?_⟩
  have : (subgroupActionTower h).a d z = Φ ⟨_, hd⟩ z := dif_pos hd'
  exact (hO z).trans (iff_of_eq (congrArg (fun w : K => w ∈ O.1) this.symm))

end
end AbsoluteGrothendieck.SmoothCurveNoNode.VertexCurve
