import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.CompatiblePairsGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.RelationCommutatorFilling

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.DepthThreeHigherOrderDivision AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  (ρ : H0 →* MulAut F) {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph]
  [CompactSpace Ph] [T2Space Ph] [TotallyDisconnectedSpace Ph] {g : ℕ} (gen : Fin g × Fin 2 → Ph)
  (pr : Ph →* F) (e : Multiplicative ℤ_[p] →* Ph) (hpre : SurfaceFreeCoverData p ρ gen pr e)

def compatiblePairCoords (q : compatiblePairGroup p ρ gen pr e hpre) : H0 × (Fin g × Fin 2 → Ph) :=
  (q.1.1, fun s => q.1.2 (gen s))

instance compatiblePairGroup_top : TopologicalSpace (compatiblePairGroup p ρ gen pr e hpre) :=
  TopologicalSpace.induced (compatiblePairCoords p ρ gen pr e hpre) inferInstance

theorem continuous_compatiblePairCoords : Continuous (compatiblePairCoords p ρ gen pr e hpre) := continuous_induced_dom

theorem compatiblePair_apply_eq_endOfBasisImages₂ (q : compatiblePairGroup p ρ gen pr e hpre) (v : Ph) :
    q.1.2 v = endOfBasisImages p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) (compatiblePairCoords p ρ gen pr e hpre q).2 v :=
  DFunLike.congr_fun (endOfBasisImages_uniq p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) _
    q.1.2.toMonoidHom q.2.1 (fun _ => rfl)) v

theorem compatiblePairCoords_injective : Function.Injective (compatiblePairCoords p ρ gen pr e hpre) := by
  intro q q' h
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg Prod.fst h : (compatiblePairCoords p ρ gen pr e hpre q).1 = (compatiblePairCoords p ρ gen pr e hpre q').1)
  · apply MulEquiv.ext
    intro v
    rw [compatiblePair_apply_eq_endOfBasisImages₂, compatiblePair_apply_eq_endOfBasisImages₂, h]

def compatiblePairCoordSet : Set (H0 × (Fin g × Fin 2 → Ph)) :=
  {z | (∀ s, pr (z.2 s) = ρ z.1 (pr (gen s))) ∧
    w21_x z.2 * (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (z.1 : padicInertiaSubgroup p))))⁻¹ ∈
      (⁅surfaceRelatorClosure gen, surfaceRelatorClosure gen⁆ : Subgroup Ph).topologicalClosure}

include hpre in
theorem isClosed_compatiblePairCoordSet : IsClosed (compatiblePairCoordSet p ρ gen pr e) := by
  have h1 : IsClosed {z : H0 × (Fin g × Fin 2 → Ph) | ∀ s, pr (z.2 s) = ρ z.1 (pr (gen s))} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun s => isClosed_eq
      (hpre.projectionProperty.comp ((continuous_apply s).comp continuous_snd)) ?_
    exact hpre.act.comp (continuous_fst.prodMk continuous_const)
  have hchi : Continuous fun z : H0 × (Fin g × Fin 2 → Ph) => inertiaCyclotomicCharVal p (z.1 : padicInertiaSubgroup p) :=
    (inertiaCyclotomicChar_cont (p := p)).comp (continuous_subtype_val.comp continuous_fst)
  have hx : Continuous fun z : H0 × (Fin g × Fin 2 → Ph) => w21_x z.2 :=
    continuous_commutatorProduct _ (fun i => (continuous_apply i).comp continuous_snd)
  have h2 : IsClosed {z : H0 × (Fin g × Fin 2 → Ph) |
      w21_x z.2 * (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (z.1 : padicInertiaSubgroup p))))⁻¹ ∈
      (⁅surfaceRelatorClosure gen, surfaceRelatorClosure gen⁆ : Subgroup Ph).topologicalClosure} :=
    (Subgroup.isClosed_topologicalClosure _).preimage
      (hx.mul (hpre.ec.comp (continuous_ofAdd.comp hchi)).inv)
  exact h1.inter h2

include hpre in
theorem continuous_action_automorphism₂ (σ : H0) : Continuous (ρ σ) :=
  hpre.act.comp (continuous_const.prodMk continuous_id)

theorem proj_endOfBasisImages_eq_act (hPF : ProP p F) (σ : H0) (u : Fin g × Fin 2 → Ph)
    (hu : ∀ s, pr (u s) = ρ σ (pr (gen s))) (v : Ph) :
    pr (endOfBasisImages p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) u v) = ρ σ (pr v) :=
  DFunLike.congr_fun (dbl_uniq p gen 1 (universal_property_of_freeSys p gen hpre.free) (map_one _) F hPF
    (pr.comp (endOfBasisImages p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) u))
    ((ρ σ).toMonoidHom.comp pr)
    (hpre.projectionProperty.comp (endOfBasisImages_cont p gen hpre.proP _ u))
    ((continuous_action_automorphism₂ p ρ gen pr e hpre σ).comp hpre.projectionProperty)
    (fun s => by
      simp only [MonoidHom.comp_apply, endOfBasisImages_gen, hu s]
      rfl)) v

theorem endOfBasisImages_surjective_of_lift₂ (hPF : ProP p F) (σ : H0) (u : Fin g × Fin 2 → Ph)
    (hu : ∀ s, pr (u s) = ρ σ (pr (gen s))) :
    Function.Surjective (endOfBasisImages p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) u) := by
  rw [← MonoidHom.range_eq_top]
  apply eq_top_of_forall_zmod_hom_trivial p hpre.proP
  · rw [MonoidHom.coe_range]
    exact (isCompact_range (endOfBasisImages_cont p gen hpre.proP _ u)).isClosed
  · intro t ht hk
    ext v
    obtain ⟨v', hv'⟩ := hpre.projectionDatum ((ρ σ)⁻¹ (pr v))
    have h1 := proj_endOfBasisImages_eq_act p ρ gen pr e hpre hPF σ u hu v'
    rw [hv', MulAut.apply_inv_self] at h1
    have h2 : (endOfBasisImages p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) u v')⁻¹ * v ∈ surfaceRelatorClosure gen := by
      rw [← hpre.ker, map_mul, map_inv, h1, inv_mul_cancel]
    have h3 := zmod_hom_eq_one_of_mem_relatorSubgroup p gen t ht _ h2
    rw [map_mul, map_inv, hk _ ⟨v', rfl⟩, inv_one, one_mul] at h3
    rw [h3]
    rfl

theorem range_compatiblePairCoords (hPF : ProP p F) :
    Set.range (compatiblePairCoords p ρ gen pr e hpre) = compatiblePairCoordSet p ρ gen pr e := by
  apply Set.Subset.antisymm
  · rintro _ ⟨q, rfl⟩
    refine ⟨fun s => q.2.2.1 (gen s), ?_⟩
    have h1 : w21_x (compatiblePairCoords p ρ gen pr e hpre q).2 = q.1.2 (w21_x gen) :=
      (map_commutator_product q.1.2.toMonoidHom gen).symm
    rw [h1]
    exact q.2.2.2
  · intro z hz
    have hs := endOfBasisImages_surjective_of_lift₂ p ρ gen pr e hpre hPF z.1 z.2 hz.1
    have hi := hopf_endOfBasisImages_injective_of_surjective p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) z.2 hs
    let α : MulAut Ph := MulEquiv.ofBijective _ ⟨hi, hs⟩
    have hG : IsCompatiblePair p ρ gen pr e (z.1, α) := by
      refine ⟨endOfBasisImages_cont p gen hpre.proP _ z.2,
        proj_endOfBasisImages_eq_act p ρ gen pr e hpre hPF z.1 z.2 hz.1, ?_⟩
      show endOfBasisImages p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) z.2 (w21_x gen) * _ ∈ _
      rw [endOfBasisImages_x]
      exact hz.2
    refine ⟨⟨(z.1, α), hG⟩, ?_⟩
    apply Prod.ext
    · rfl
    · funext s
      exact endOfBasisImages_gen p gen hpre.proP _ z.2 s

theorem isClosedEmbedding_compatiblePairCoords (hPF : ProP p F) : IsClosedEmbedding (compatiblePairCoords p ρ gen pr e hpre) :=
  ⟨⟨⟨rfl⟩, compatiblePairCoords_injective p ρ gen pr e hpre⟩, by
    rw [range_compatiblePairCoords p ρ gen pr e hpre hPF]
    exact isClosed_compatiblePairCoordSet p ρ gen pr e hpre⟩

instance compatiblePairGroup_t2 : T2Space (compatiblePairGroup p ρ gen pr e hpre) :=
  T2Space.of_injective_continuous (compatiblePairCoords_injective p ρ gen pr e hpre)
    (continuous_compatiblePairCoords p ρ gen pr e hpre)

instance instTotallyDisconnectedCompatiblePairs : TotallyDisconnectedSpace (compatiblePairGroup p ρ gen pr e hpre) :=
  ⟨isTotallyDisconnected_of_image (continuous_compatiblePairCoords p ρ gen pr e hpre).continuousOn
    (compatiblePairCoords_injective p ρ gen pr e hpre) (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

theorem compactSpace_of_isOpen_inertia_subgroup (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) : CompactSpace H0 :=
  isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen H0 hH0).isCompact

theorem compactSpace_compatiblePairGroup (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hPF : ProP p F) :
    CompactSpace (compatiblePairGroup p ρ gen pr e hpre) := by
  have := compactSpace_of_isOpen_inertia_subgroup p hH0
  exact (isClosedEmbedding_compatiblePairCoords p ρ gen pr e hpre hPF).compactSpace

instance compatiblePairGroup_mul : ContinuousMul (compatiblePairGroup p ρ gen pr e hpre) := by
  constructor
  rw [continuous_induced_rng]
  have hio := continuous_compatiblePairCoords p ρ gen pr e hpre
  apply Continuous.prodMk
  · exact ((continuous_fst.comp hio).comp continuous_fst).mul
      ((continuous_fst.comp hio).comp continuous_snd)
  · apply continuous_pi
    intro s
    have h1 : (fun q : compatiblePairGroup p ρ gen pr e hpre × compatiblePairGroup p ρ gen pr e hpre =>
        (compatiblePairCoords p ρ gen pr e hpre (q.1 * q.2)).2 s) = fun q =>
        endOfBasisImages p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) (compatiblePairCoords p ρ gen pr e hpre q.1).2
          ((compatiblePairCoords p ρ gen pr e hpre q.2).2 s) := by
      funext q
      exact compatiblePair_apply_eq_endOfBasisImages₂ p ρ gen pr e hpre q.1 _
    show Continuous (fun q : compatiblePairGroup p ρ gen pr e hpre × compatiblePairGroup p ρ gen pr e hpre =>
        (compatiblePairCoords p ρ gen pr e hpre (q.1 * q.2)).2 s)
    rw [h1]
    exact (continuous_endOfBasisImages_eval p gen hpre.proP (universal_property_of_freeSys p gen hpre.free)).comp
      (((continuous_snd.comp hio).comp continuous_fst).prodMk
        ((continuous_apply s).comp ((continuous_snd.comp hio).comp continuous_snd)))

theorem isTopologicalGroup_compatiblePairGroup (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hPF : ProP p F) :
    IsTopologicalGroup (compatiblePairGroup p ρ gen pr e hpre) := by
  have := compactSpace_compatiblePairGroup p ρ gen pr e hpre hH0 hPF
  refine { continuous_inv := ?_ }
  rw [continuous_iff_isClosed]
  intro Z hZ
  have hK : IsClosed {q : compatiblePairGroup p ρ gen pr e hpre × compatiblePairGroup p ρ gen pr e hpre |
      q.1 * q.2 = 1 ∧ q.2 ∈ Z} :=
    (isClosed_eq continuous_mul continuous_const).inter (hZ.preimage continuous_snd)
  have himg : (fun a : compatiblePairGroup p ρ gen pr e hpre => a⁻¹) ⁻¹' Z = Prod.fst ''
      {q : compatiblePairGroup p ρ gen pr e hpre × compatiblePairGroup p ρ gen pr e hpre | q.1 * q.2 = 1 ∧ q.2 ∈ Z} := by
    ext a
    constructor
    · intro ha
      exact ⟨(a, a⁻¹), ⟨mul_inv_cancel a, ha⟩, rfl⟩
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      show q.1⁻¹ ∈ Z
      rw [inv_eq_of_mul_eq_one_right h1]
      exact h2
  rw [himg]
  exact (hK.isCompact.image continuous_fst).isClosed
end
end
end AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
