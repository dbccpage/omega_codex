import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.LocalDefs
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.LocalStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.FromSkeleton
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.BettiNumbers
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open NumberField Filter Subgroup Weights Cuts
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)

variable {K : Type} [Field K] [NumberField K] {X : Extension K}

namespace AtPlace
variable {u : Place K} {q : ℕ} [Fact q.Prime] {ι : AlgebraicClosure K →+* PadicAlgCl q}

theorem eventually_embedding (K : Type) [Field K] [NumberField K] {P : ℕ → Prop}
    (h : ∀ᶠ q in cofinite, P q) : ∀ᶠ u : Place K in cofinite,
      ∃ (q : ℕ) (_ : Fact q.Prime) (ι : AlgebraicClosure K →+* PadicAlgCl q), Induces ι u ∧ P q := by
  filter_upwards [(eventually_cofinite.1 h).eventually_all.2 fun q _ =>
    eventually_all.2 fun _ : Fact q.Prime => eventually_natCast_notMem K q] with u hu
  obtain ⟨q, hq, ι, hmem, hι⟩ := localBasics.embedding K u
  exact ⟨q, hq, ι, hι, by_contra fun h => hu q h hq hmem⟩

variable (X ι) in
def overDecomposition : LocalExtension X ι where
  Γ := decomposition ι
  isOpen := isOpen_decomposition ι
  E := localGroup X ι
  π := localProj X ι
  continuous := continuous_localProj X ι
  surjective := localProj_surjective X ι
  map := localInclusion X ι
  continuous_map := continuous_localInclusion X ι
  injective := localInclusion_injective X ι
  proj_apply z := z.2
  ker := (localKerEquiv X ι).symm
  map_ker _ := rfl

omit [NumberField K] in
theorem exists_quotient (P : LocalExtension X ι) : ∃ (G : ProfiniteGrp.{0}) (f : P.E →* G)
    (π : G →* LocalGalois q), IsSubquotient q P.map f ∧ Continuous π ∧ (∀ e, π (f e) = P.π e) ∧
      IsPrimeTo q (P.π.ker.map f) := by
  obtain ⟨N, hle, _, hN, quasi, prime⟩ :=
    exists_isQuasi (q := q) (P := P.π.ker) (isClosed_singleton.preimage P.continuous)
  have := AbsoluteGrothendieck.CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ _ hN
  let f := QuotientGroup.mk' N
  have hf : Continuous f := QuotientGroup.continuous_mk
  have ker : f.ker = N := QuotientGroup.ker_mk' N
  refine ⟨.of (P.E ⧸ N), f, P.Γ.subtype.comp (QuotientGroup.lift N P.π hle),
    ⟨P.continuous_map, P.injective, hf, QuotientGroup.mk'_surjective N, by rwa [← ker] at quasi⟩,
    (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 P.continuous.subtype_val, fun _ => rfl,
    show IsPrimeTo q (P.π.ker.map f) from fun U hU => ?_⟩
  rw [← relIndex_comap]
  exact prime _ ⟨(Subgroup.comap_mono hU.le).trans (comap_map_eq_self (ker.le.trans hle)).le,
    hU.isOpen.preimage (hf.subtype_map fun x hx => ⟨x, hx, rfl⟩)⟩ (ker.ge.trans (ker_le_comap f U))

theorem exists_dualGraph_of_local (curve : CurveSkeleton) (nodal : NodalSkeleton)
    (stable : SkeletonStable) (exact : SkeletonExact) (action : SkeletonAction)
    (P : LocalExtension X ι) (hι : Induces ι u) {g n : ℕ} {a b : Fin g → X.Δ} {c : Fin n → X.Δ}
    (hq : g + 2 < q) (hg : 2 < 2 * g + n) (h : IsSurfacePresentation a b c)
    (hc : X.cuspGroups = {I | ∃ (i : Fin n) (d : X.Δ), I = Cyc ((d * c i * d⁻¹ : X.Δ) : X.E)})
    (dichotomy : n = 0 ∧ u ∈ X.curvePlaces ∧ AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.IsQuotE q P.π.ker.subtype P.π (P.ker ∘ c) g True ∨
      ∃ (k : ℕ) (𝒢 : AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups P.π.ker k n), 0 < k + n ∧ AbsoluteGrothendieck.ProfiniteNodalTheorem.Nod q P.π (P.ker ∘ c) g 𝒢) :
    ∃ Γ : DualGraph X u, Γ.vertices ≤ 2 * (2 * g + n) ∧ Γ.edges ≤ 2 * (2 * g + n) := by
  obtain ⟨G, f, π, R, hπ, hf, prime⟩ := exists_quotient P
  have : CompactSpace P.π.ker := P.ker.toHomeomorph.compactSpace
  replace h := preAll_of_isSurfacePresentation P.ker h
  have comap : π.ker.comap f = P.π.ker := Subgroup.ext fun e => by simp [hf]
  have image : P.π.ker.map f = π.ker := comap ▸ map_comap_eq_self R.le_range
  have N : Matches P.map f X.Δ π.ker := by
    refine ⟨fun x hx => ⟨_, P.map_ker ⟨x, hx⟩⟩, X.isClosed_Δ, comap.trans (le_antisymm ?_ ?_)⟩
    · exact fun x hx => by
        simpa [← P.map_ker] using (P.ker.symm ⟨x, hx⟩).2
    · exact fun x hx => P.injective (P.map_ker ⟨_, hx⟩) ▸ (P.ker _).2
  obtain ⟨C, S, hC, hS, smooth⟩ : ∃ (C : Fin n → Subgroup G) (S : Skeleton π π.ker C (2 * g + n - 2)),
      (∀ i, C i ⊓ π.ker = Cyc (f (P.ker (c i)))) ∧ S.IsStable ∧
      (n = 0 → IsEmpty S.E → u ∈ X.curvePlaces) := by
    obtain ⟨rfl, hu, H⟩ | ⟨k, 𝒢, hk, H⟩ := dichotomy
    · obtain ⟨C, -, ⟨S⟩⟩ := curve q _ _ _ G _ P.π f π g 0 _ (by omega) hg P.isOpen P.continuous
        P.surjective continuous_subtype_val P.π.ker.subtype_injective (range_subtype _) H
        R.continuous_right hπ hf prime
      obtain ⟨S, hS⟩ := stable q G _ π π.ker _ _ hπ (by omega) (image ▸ S)
      exact ⟨_, S, (·.elim0), hS, fun _ _ => hu⟩
    · have H := nodal q _ _ G P.π f π g n k _ _ _ 𝒢 hq hg P.isOpen P.continuous P.surjective h H
        R.continuous_right hπ hf prime
      rw [image] at H
      obtain ⟨C, S, hC, hS, hE⟩ := H
      exact ⟨C, S, hC, hS, fun _ h => h.elim (hE (by omega)).some⟩
  have ranks := hasSurfaceRanks (k := f.comp P.π.ker.subtype) q h hg
    (R.continuous_right.comp continuous_subtype_val) fun ℓ _ hℓ φ hφ ha x =>
      R.isQuasi.eq_zero (isClosed_singleton.preimage R.continuous_right) hℓ
        (fun y => φ ⟨⟨y, comap.le (ker_le_comap f _ y.2)⟩, y.2⟩) (by fun_prop)
        (fun y z => by rw [← ha]; rfl) ⟨x.1.1, x.2⟩
  rw [MonoidHom.range_comp, range_subtype, image] at ranks
  have range : Set.range (π.comp f) = P.Γ := by
    rw [show ⇑(π.comp f) = Subtype.val ∘ P.π from funext hf, P.surjective.range_comp]
    exact Subtype.range_val
  refine (exists_dualGraph action hι (by omega) R N hπ (range ▸ P.isOpen)
    (fun z y => hf z ▸ P.proj_apply z y) S hS (exact q G _ π _ C _ S hπ (by simp only [hC]; exact ranks))
    (fun I hI => ?_) fun h0 => ?_).imp fun Γ h => ?_
  · obtain ⟨i, d, rfl⟩ := hc.le hI
    refine ⟨P.ker (d * c i * d⁻¹), by rw [P.map_ker, Cyc], i, f (P.ker d), comap.ge (P.ker d).2, ?_⟩
    simpa [hC, mul_assoc] using AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality.self_mem_procyclic (f (P.ker (c i)))
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos fun hn => h0.le (hc.ge ⟨⟨0, hn⟩, 1, rfl⟩)
    exact ⟨inferInstance, smooth rfl⟩
  · have := card_vertices_le S hS
    have := card_edges_le S hS
    omega

end AtPlace

open AtPlace
variable (curve : CurveSkeleton) (nodal : NodalSkeleton) (stable : SkeletonStable)
  (exact : SkeletonExact) (action : SkeletonAction)
include curve nodal stable exact action

theorem closedDualGraphs_of : ClosedDualGraphs := by
  rintro K _ _ X ⟨g, hg, hX⟩
  use 2 * (2 * g + 0)
  filter_upwards [eventually_embedding K (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop (g + 2))]
    with u ⟨q, _, ι, hι, hq⟩ hu
  obtain ⟨α, β, hB⟩ := localBasics.surface K X q ι g hg hX
  obtain ⟨hW, h1⟩ := localOfWeights K X q ι u ⟨g, hg, hX⟩ hι hu
  obtain ⟨a, b, c, h, hc⟩ := id hX
  refine exists_dualGraph_of_local curve nodal stable exact action (overDecomposition X ι) hι hq
    (by omega) h hc ?_
  rw [Subsingleton.elim (_ ∘ c) (AbsoluteGrothendieck.NodalSurfaceGroup.nl _)]
  exact (AbsoluteGrothendieck.WeakMarkings.smoothXorGraphFromWeights_holds q (by omega) _ _ (localProj X ι) g α β hB hW h1).imp
    (fun h => ⟨rfl, curveOfSmooth K X q ι u g hg hX (by omega) hι h.1, h.1⟩) And.left

theorem hasDualGraphs_of (dichotomy : LocalDichotomy) (hX : X.IsHyperbolic) (hT : X.IsHodgeTate) :
    HasDualGraphs X := by
  obtain ⟨g, n, hg, type⟩ := hX.type
  obtain rfl | hn := eq_or_ne n 0
  · exact closedDualGraphs_of curve nodal stable exact action K X ⟨g, by omega, type⟩
  obtain ⟨a, b, c, h, hc⟩ := type
  use 2 * (2 * g + n)
  filter_upwards [eventually_embedding K
    (hT.and (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop (g + 2)))] with u ⟨q, _, ι, hι, hT, hq⟩ hu
  obtain ⟨P, -, -, H⟩ := dichotomy K X q ι u g n a b c hX (by omega) hι hT hu hg h hc
  exact exists_dualGraph_of_local curve nodal stable exact action P hι hq hg h hc
    (.inr (H.resolve_left fun h => hn h.1))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
