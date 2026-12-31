import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.FreeCoverLift.PairGroup

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.FreeCoverLift
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.DepthThreeHigherOrderDivision AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble
  AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.InertiaProjectiveLifting.Lift Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  (ρ : H0 →* MulAut F) {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph]
  [CompactSpace Ph] [T2Space Ph] [TotallyDisconnectedSpace Ph] {g : ℕ} (gen : Fin g × Fin 2 → Ph)
  (pr : Ph →* F) (hpre : freeCoverOfSurfaceGroupAction p ρ gen pr)

theorem c_range (hPF : ProP p F) :
    Set.range (compatiblePairCoordinates p ρ gen pr hpre) = compatibleCoordinateSet p ρ gen pr := by
  apply Set.Subset.antisymm
  · rintro _ ⟨q, rfl⟩
    exact fun s => q.2.2 (gen s)
  · intro z hz
    have hs := endOfBasisImages_surjective_of_lift p ρ gen pr hpre hPF z.1 z.2 hz
    have hi := hopf_endOfBasisImages_injective_of_surjective p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) z.2 hs
    let α : MulAut Ph := MulEquiv.ofBijective _ ⟨hi, hs⟩
    have hG : (z.1, α) ∈ compatibleAutPairGroup p ρ gen pr hpre :=
      ⟨endOfBasisImages_cont p gen hpre.proP _ z.2, proj_endOfBasisImages_eq_action p ρ gen pr hpre hPF z.1 z.2 hz⟩
    refine ⟨⟨(z.1, α), hG⟩, ?_⟩
    apply Prod.ext
    · rfl
    · funext s
      exact endOfBasisImages_gen p gen hpre.proP _ z.2 s

theorem isClosedEmbedding_compatiblePairCoordinates (hPF : ProP p F) : IsClosedEmbedding (compatiblePairCoordinates p ρ gen pr hpre) :=
  ⟨⟨⟨rfl⟩, injective_pairGroup_inclusion p ρ gen pr hpre⟩, by
    rw [c_range p ρ gen pr hpre hPF]
    exact c_Z_closed p ρ gen pr hpre⟩

instance compatibleAutPairGroup_t2Space : T2Space (compatibleAutPairGroup p ρ gen pr hpre) :=
  T2Space.of_injective_continuous (injective_pairGroup_inclusion p ρ gen pr hpre)
    (continuous_pairGroup_inclusion p ρ gen pr hpre)

instance compatibleAutPairGroup_totDisconnected : TotallyDisconnectedSpace (compatibleAutPairGroup p ρ gen pr hpre) :=
  ⟨isTotallyDisconnected_of_image (continuous_pairGroup_inclusion p ρ gen pr hpre).continuousOn
    (injective_pairGroup_inclusion p ρ gen pr hpre) (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

theorem c_H0_compact (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) : CompactSpace H0 :=
  isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen H0 hH0).isCompact

theorem c_compact (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hPF : ProP p F) :
    CompactSpace (compatibleAutPairGroup p ρ gen pr hpre) := by
  have := c_H0_compact p hH0
  exact (isClosedEmbedding_compatiblePairCoordinates p ρ gen pr hpre hPF).compactSpace

instance compatibleAutPairGroup_continuousMul : ContinuousMul (compatibleAutPairGroup p ρ gen pr hpre) := by
  constructor
  rw [continuous_induced_rng]
  have hio := continuous_pairGroup_inclusion p ρ gen pr hpre
  apply Continuous.prodMk
  · exact ((continuous_fst.comp hio).comp continuous_fst).mul
      ((continuous_fst.comp hio).comp continuous_snd)
  · apply continuous_pi
    intro s
    have h1 : (fun q : compatibleAutPairGroup p ρ gen pr hpre × compatibleAutPairGroup p ρ gen pr hpre =>
        (compatiblePairCoordinates p ρ gen pr hpre (q.1 * q.2)).2 s) = fun q =>
        endOfBasisImages p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) (compatiblePairCoordinates p ρ gen pr hpre q.1).2
          ((compatiblePairCoordinates p ρ gen pr hpre q.2).2 s) := by
      funext q
      exact compatiblePair_apply_eq_endOfBasisImages p ρ gen pr hpre q.1 _
    show Continuous (fun q : compatibleAutPairGroup p ρ gen pr hpre × compatibleAutPairGroup p ρ gen pr hpre =>
        (compatiblePairCoordinates p ρ gen pr hpre (q.1 * q.2)).2 s)
    rw [h1]
    exact (continuous_endOfBasisImages_eval p gen hpre.proP (universal_property_of_freeSys p gen hpre.free)).comp
      (((continuous_snd.comp hio).comp continuous_fst).prodMk
        ((continuous_apply s).comp ((continuous_snd.comp hio).comp continuous_snd)))

theorem c_group (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hPF : ProP p F) :
    IsTopologicalGroup (compatibleAutPairGroup p ρ gen pr hpre) := by
  have := c_compact p ρ gen pr hpre hH0 hPF
  refine { continuous_inv := ?_ }
  rw [continuous_iff_isClosed]
  intro Z hZ
  have hK : IsClosed {q : compatibleAutPairGroup p ρ gen pr hpre × compatibleAutPairGroup p ρ gen pr hpre |
      q.1 * q.2 = 1 ∧ q.2 ∈ Z} :=
    (isClosed_eq continuous_mul continuous_const).inter (hZ.preimage continuous_snd)
  have himg : (fun a : compatibleAutPairGroup p ρ gen pr hpre => a⁻¹) ⁻¹' Z = Prod.fst ''
      {q : compatibleAutPairGroup p ρ gen pr hpre × compatibleAutPairGroup p ρ gen pr hpre | q.1 * q.2 = 1 ∧ q.2 ∈ Z} := by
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
end AbsoluteGrothendieck.CharacterOnH2FromWeights.FreeCoverLift
