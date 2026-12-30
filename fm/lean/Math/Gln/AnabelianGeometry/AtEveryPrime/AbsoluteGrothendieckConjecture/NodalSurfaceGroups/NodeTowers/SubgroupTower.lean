import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodeTowers.SubgroupTower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Statement

namespace AbsoluteGrothendieck.NodalSurfaceGroup.NodeTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime ArithAtEveryPrime)
open AbsoluteGrothendieck.ClosedSurfaceTowers.N (FinitelyRamifiedPretowerAtEveryPrime)
open AbsoluteGrothendieck.SmoothCurveNoNode.VertexCurve (exists_open_subgroup_subset_image isClosed_normalizer_of_isClosed₂ isScalarTower_fx fx_semilinear_on_constants vertex_curve_exists_stable_places)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_open_box_subset_semidirect_atEveryPrime {W : Set (galoisSemidirect A.ρ1)} (hW : IsOpen W) (h1 : (1 : galoisSemidirect A.ρ1) ∈ W) :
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
structure IsClosedSubgroupFieldActionAtEveryPrime (E : Subgroup (galoisSemidirect A.ρ1)) (Φ : E →* RingAut K) : Prop where
  cl : IsClosed (E : Set (galoisSemidirect A.ρ1))
  opn : IsOpen ((A.G1.subtype.comp ((galoisSemidirectRight A.ρ1).comp E.subtype)).range : Set (padicAbsGaloisGroup p))
  inj : Function.Injective Φ
  cont : ∀ z : K, IsOpen {e : E | Φ e z = z}
  semi : ∀ (e : E) (s : Qb p), Φ e (algebraMap (Qb p) K s) =
    algebraMap (Qb p) K (((galoisSemidirectRight A.ρ1 e : A.G1) : padicAbsGaloisGroup p) s)
  fixedByKernelIffMemRange : ∀ z : K, (∀ e : E, galoisSemidirectRight A.ρ1 e = 1 → Φ e z = z) ↔ ∃ m : M, algebraMap M K m = z
  ram : ∃ S : Finset (Place (Qb p) K), ∀ (O : Place (Qb p) K) (e : E), galoisSemidirectRight A.ρ1 e = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ Φ e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : E, galoisSemidirectRight A.ρ1 d = 1 ∧ ∀ z, z ∈ O0.1 ↔ Φ d z ∈ O.1
variable [IsTopologicalGroup (galoisSemidirect A.ρ1)] [CompactSpace (galoisSemidirect A.ρ1)]
  {E : Subgroup (galoisSemidirect A.ρ1)} {Φ : E →* RingAut K}

def subgroupActionTower₂AtEveryPrime (h : IsClosedSubgroupFieldActionAtEveryPrime M E Φ) : FinitelyRamifiedPretowerAtEveryPrime A where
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
    obtain ⟨N, U, a1, a2, a3⟩ := exists_open_box_subset_semidirect_atEveryPrime h1 h3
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
  fixX := fun e he q => (h.fixedByKernelIffMemRange _).2 ⟨_, (IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M K q).symm⟩ e he
  fin := by
    classical
    obtain ⟨B, hB⟩ := Module.Finite.fg_top (R := RatFunc (Qb p)) (M := M)
    refine ⟨B.image (algebraMap M K), fun z hz => ?_⟩
    obtain ⟨m, rfl⟩ := (h.fixedByKernelIffMemRange z).1 hz
    rw [Finset.coe_image]
    exact Submodule.apply_mem_span_image_of_mem_span (IsScalarTower.toAlgHom (RatFunc (Qb p)) M K).toLinearMap
      (by rw [hB]; trivial)
  ram := h.ram

theorem subgroupActionTower_fixes_place_atEveryPrime (h : IsClosedSubgroupFieldActionAtEveryPrime M E Φ) (d : X.F) (hd : ((semidirectKernelEquiv A.ρ1 d : (galoisSemidirectRight A.ρ1).ker) : galoisSemidirect A.ρ1) ∈ E)
    (O : Place (Qb p) K) (hO : ∀ z : K, z ∈ O.1 ↔ Φ ⟨_, hd⟩ z ∈ O.1) : (subgroupActionTower₂AtEveryPrime h).MapsTowerPlaceTo d O O := by
  have hd' : SemidirectProduct.inl d ∈ (subgroupActionTower₂AtEveryPrime h).E := hd
  refine ⟨hd', fun z => ?_⟩
  have : (subgroupActionTower₂AtEveryPrime h).a d z = Φ ⟨_, hd⟩ z := dif_pos hd'
  exact (hO z).trans (iff_of_eq (congrArg (fun w : K => w ∈ O.1) this.symm))

end

end AbsoluteGrothendieck.NodalSurfaceGroup.NodeTowers
