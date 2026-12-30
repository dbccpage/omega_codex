import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.SurfaceGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalBasic
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GraphOfPuncturedCurves.MarkedGraphOfGroupsComparison
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Weights.FrameOfWeilLayers

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Graph
open Filter Topology AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AnabelianReciprocityLaw AnabelianReciprocityLaw.Weights

variable {p g : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p)
  (Γ : OpenSubgroup (padicAbsGaloisGroup p))

abbrev groupOver : Subgroup (localGroup X ι) := NodalSurfaceGroup.Over (localProj X ι) Γ.toSubgroup

abbrev projOver : groupOver X ι Γ →* Γ.toSubgroup := NodalSurfaceGroup.res (localProj X ι) Γ.toSubgroup

def inclusionOver : groupOver X ι Γ →* X.E := (localInclusion X ι).comp (Subgroup.subtype _)

theorem continuous_inclusionOver : Continuous (inclusionOver X ι Γ) :=
  (continuous_localInclusion X ι).comp continuous_subtype_val

instance instCompactSpaceSubtypeProdEW7gl_G0MemSubgroupLocalGroupGroupOver : CompactSpace (groupOver X ι Γ) :=
  isCompact_iff_compactSpace.1 (Γ.isClosed.preimage (continuous_localProj X ι).subtype_val).isCompact

def kerEquiv : X.Δ ≃ₜ* (projOver X ι Γ).ker where
  toFun x := ⟨⟨((localKerEquiv X ι).symm x).1, Γ.one_mem⟩, rfl⟩
  invFun x := localKerEquiv X ι ⟨x.1.1, Subtype.ext (congrArg Subtype.val (MonoidHom.mem_ker.1 x.2) :)⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Subtype.ext (localInclusion_injective X ι rfl))
  map_mul' _ _ := rfl
  continuous_toFun := ((localKerEquiv X ι).symm.continuous.subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (localKerEquiv X ι).continuous.comp (continuous_subtype_val.subtype_val.subtype_mk _)

instance instCompactSpaceSubtypeProdEW7gl_G0MemSubgroupLocalGroupGroupOverKerProjOver : CompactSpace (projOver X ι Γ).ker := ((localKerEquiv X ι).trans (kerEquiv X ι Γ)).toHomeomorph.compactSpace

theorem conjNormal_kerEquiv (e : groupOver X ι Γ) (x : X.Δ) :
    MulAut.conjNormal e (kerEquiv X ι Γ x) = kerEquiv X ι Γ (MulAut.conjNormal (inclusionOver X ι Γ e) x) :=
  (kerEquiv X ι Γ).symm.injective rfl

variable {X}

theorem weights_pullback {Q E E' : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [TotallyDisconnectedSpace E] [Group E'] [TopologicalSpace E'] {κ : E' → Q → Q} {r : E' → padicAbsGaloisGroup p}
    (h : ProPGrothendieck.SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p κ r .univ) {Γ : Subgroup (padicAbsGaloisGroup p)} {π : E →* Γ} (i : E →* E') (hi : Continuous i) (j : Q ≃ₜ* π.ker)
    (hr : ∀ e, r (i e) = π e) (hκ : ∀ e x, MulAut.conjNormal e (j x) = j (κ (i e) x)) : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π := by
  intro V isOpen f hf
  let φ := comapEquiv j V
  have mem := h ⟨V.comap (j : Q →* π.ker), isOpen.preimage j.continuous⟩
    (.mk' (.ofAdd <| f <| φ ·) fun x y => (congrArg f (map_mul φ x y)).trans (hf.2 ..)) (hf.1.comp φ.continuous)
  rw [show f = LinearMap.funLeft ℂ_[p] _ φ.symm (f ∘ φ) by ext; simp]
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span _ mem)
  rintro _ ⟨ψ, ⟨continuous, additive, m, hm, weight⟩, rfl⟩
  obtain ⟨S, hS, le⟩ := (mem_nhds_subtype _ _ _).1 (isOpen.mem_nhds V.one_mem)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior <|
    mem_interior_iff_mem_nhds.2 <| inter_mem hS ((hi.tendsto' 1 1 i.map_one).eventually weight)
  replace hU := hU.trans interior_subset
  refine ⟨⟨continuous.comp φ.symm.continuous, fun x y => (congrArg ψ (map_mul φ.symm x y)).trans (additive ..)⟩,
    m, U.toSubgroup, by omega, U.isOpen, fun e he x y eq => ?_⟩
  have commutator : y.1 * x.1.1⁻¹ ∈ U.toSubgroup := by
    simpa only [eq, mul_assoc] using U.toSubgroup.mul_mem he (U.isNormal'.conj_mem _ (inv_mem he) x.1.1)
  refine ⟨(V.mul_mem_cancel_right (inv_mem x.2)).1 (le (hU commutator).1), ?_⟩
  rw [zpow_natCast, ← hr]
  exact (hU he).2 trivial (φ.symm x) (φ.symm _) (j.injective (Subtype.ext (by simpa [φ, ← hκ] using eq)))

theorem exists_hypotheses [NumberField K] (hX : Dyadic.Weights.Frame p g X) :
    ∃ (Γ : OpenSubgroup (padicAbsGaloisGroup p)) (a b : Fin g → _), NodalSurfaceGroup.IsCyclotomicSurfaceExtension p (projOver X ι Γ) a b := by
  obtain ⟨a, b, hab⟩ := hX.generators
  obtain ⟨μ, ⟨-, hμ⟩, cyclotomic⟩ := hX.cyclotomic a b hab
  obtain ⟨⟨Γ, _⟩, hΓ⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior <|
    mem_interior_iff_mem_nhds.2 <| (isOpen_decomposition ι).isOpenMap_subtype_val.image_mem_nhds <|
      ((continuous_restriction ι).tendsto' 1 1 (map_one _)).eventually cyclotomic
  replace hΓ := hΓ.trans interior_subset
  let φ := kerEquiv X ι Γ
  refine ⟨Γ, _, _, Γ.isOpen, ((continuous_localProj X ι).subtype_val.comp continuous_subtype_val).subtype_mk _,
    fun σ => ?_, fun N isOpen _ => ?_, ProPGrothendieck.isProPSurfaceGroup_surfaceSystem_top (ProPGrothendieck.SurfaceActionWeightCriterion.sf_comp_mulEquiv φ.toMulEquiv φ.continuous φ.symm.continuous hab),
    fun e => ?_, weights_pullback (hX.weights ι (localGroup X ι) (MulAut.conjNormal.comp (localInclusion X ι)) rfl fun _ _ => rfl)
      (Subgroup.subtype _) continuous_subtype_val φ (fun _ => rfl) (conjNormal_kerEquiv X ι Γ)⟩
  · obtain ⟨s, -, eq⟩ := hΓ σ.2
    obtain ⟨e, rfl⟩ := localProj_surjective X ι s
    exact ⟨⟨e, Set.mem_of_eq_of_mem (s := Γ) eq σ.2⟩, Subtype.ext eq⟩
  · rw [← N.index_comap_of_surjective (f := φ.toMonoidHom) φ.surjective]
    exact hX.surface.1 ⟨N.comap φ.toMonoidHom, isOpen.preimage φ.continuous⟩
  obtain ⟨s, hs, eq⟩ := hΓ e.2
  obtain rfl : s = localProj X ι e := Subtype.ext eq
  change μ _ = _ at hs
  rw [restriction_localProj] at hs
  exact ProPGrothendieck.SurfaceActionWeightCriterion.actsOnSecondHomologyBy_of_mulEquiv φ.toMulEquiv φ.continuous (fun _ => rfl) (fun _ => rfl) (conjNormal_kerEquiv X ι Γ e) <|
    (ProPGrothendieck.SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 fun l m hl hm => (hμ e.1.1.1 _ (fun _ => rfl) l m hl hm).trans <|
      congrArg (fun u : ℤ_[p]ˣ => u * ProPGrothendieck.om p a b l m) (hs.trans (cyclotomicCharacter_eq_local ι e.1.2))

variable {ι Γ}

theorem hasNode_over {a b : Fin g → _} (h : NodalSurfaceGroup.IsCyclotomicSurfaceExtension p (projOver X ι Γ) a b) (node : Eigenforms.HasNode X ι) :
    NodalSurfaceGroup.HasNode (projOver X ι Γ) := by
  obtain ⟨y, ne, keeps⟩ := node
  obtain ⟨maximal, malnormal, -⟩ := NodalSurfaceGroup.malnormal_main p _ g a b h.2.2.2.1 h.2.2.2.2.1
  obtain ⟨⟨U, _⟩, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior <|
    mem_interior_iff_mem_nhds.2 <| ((continuous_inclusionOver X ι Γ).tendsto' 1 1 (map_one _)).eventually keeps
  by_contra none
  refine (ProPGrothendieck.SurfaceActionWeightCriterion.not_exists_openSubgroup_cyc_iff_maxCyc_infinite_orbit (F := (projOver X ι Γ).ker) MulAut.conjNormal
    (fun e => ((IsTopologicalGroup.continuous_conj e).comp continuous_subtype_val).subtype_mk _)
    (fun x => (IsTopologicalGroup.continuous_conj' x.1).subtype_mk _) maximal malnormal).2
    (fun c hc ⟨S, hS⟩ => none ⟨c, hc, S, fun e c' eq => (Subtype.ext eq : c' = MulAut.conjNormal e c) ▸ hS e⟩)
    (kerEquiv X ι Γ y) (by simpa using ne) ⟨U, fun e he => ?_⟩
  obtain ⟨q, hq⟩ := interior_subset (hU he) ⟨e.1.1.2, e.1.2⟩
  refine ⟨kerEquiv X ι Γ q, ?_⟩
  rw [conjNormal_kerEquiv, ← map_inv, ← map_mul, ← map_mul]
  exact ProPGrothendieck.SurfaceActionWeightCriterion.map_mem_cyc_map₄ (kerEquiv X ι Γ).toMulEquiv (kerEquiv X ι Γ).continuous hq

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Graph
