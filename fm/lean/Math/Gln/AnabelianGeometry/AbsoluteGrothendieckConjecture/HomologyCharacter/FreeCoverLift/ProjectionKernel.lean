import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.FreeCoverLift.PairGroupCompact
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.CompatiblePairsProjection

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

def compatiblePairProjection : compatibleAutPairGroup p ρ gen pr hpre →* H0 :=
  (MonoidHom.fst H0 (MulAut Ph)).comp (compatibleAutPairGroup p ρ gen pr hpre).subtype

theorem d_pi_cont : Continuous (compatiblePairProjection p ρ gen pr hpre) :=
  (continuous_fst.comp (continuous_pairGroup_inclusion p ρ gen pr hpre) :
    Continuous fun q => (compatiblePairCoordinates p ρ gen pr hpre q).1)

theorem d_pi_surj (hPF : ProP p F) : Function.Surjective (compatiblePairProjection p ρ gen pr hpre) := by
  intro σ
  choose u hu using fun s : Fin g × Fin 2 => hpre.projectionDatum (ρ σ (pr (gen s)))
  have h : (σ, u) ∈ Set.range (compatiblePairCoordinates p ρ gen pr hpre) := by
    rw [c_range p ρ gen pr hpre hPF]
    exact hu
  obtain ⟨q, hq⟩ := h
  exact ⟨q, congrArg Prod.fst hq⟩

theorem d_pro (q : compatibleAutPairGroup p ρ gen pr hpre) (hq : compatiblePairProjection p ρ gen pr hpre q = 1) : Pro p q.1.2 := by
  refine AbsoluteGrothendieck.SenOperatorFreeProP.ProPAutomorphisms.pro_of_trivial_mod_level_one p hpre.proP ⟨g * 2, _, hpre.free⟩ q.1.2 q.2.1 (fun x => ?_)
  apply relationSubgroup_mem_NS_one
  have h1 : q.1.1 = 1 := hq
  rw [← hpre.ker, map_mul, map_inv, q.2.2, h1, map_one]
  simp

theorem proP_ker_compatiblePairProjection (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hPF : ProP p F) :
    ProP p (compatiblePairProjection p ρ gen pr hpre).ker := by
  intro N hN hNn
  have hc := c_compact p ρ gen pr hpre hH0 hPF
  have hg := c_group p ρ gen pr hpre hH0 hPF
  have hKc : CompactSpace (compatiblePairProjection p ρ gen pr hpre).ker := isCompact_iff_compactSpace.1
    (IsClosed.isCompact (by
      rw [MonoidHom.coe_ker]
      exact isClosed_singleton.preimage (d_pi_cont p ρ gen pr hpre)))
  have key : ∀ k : (compatiblePairProjection p ρ gen pr hpre).ker, ∃ j : ℕ, k ^ p ^ j ∈ N := by
    obtain ⟨W1, hW1o, hW1⟩ := isOpen_induced_iff.1 hN
    obtain ⟨W, hWo, hW⟩ := isOpen_induced_iff.1 hW1o
    have h1W : ((1 : H0), gen) ∈ W := by
      have h1 : (1 : (compatiblePairProjection p ρ gen pr hpre).ker) ∈ Subtype.val ⁻¹' W1 := by
        rw [hW1]
        exact N.one_mem
      rw [← hW] at h1
      exact h1
    have hW'o : IsOpen {u : Fin g × Fin 2 → Ph | ((1 : H0), u) ∈ W} :=
      hWo.preimage (continuous_const.prodMk continuous_id)
    obtain ⟨U, hU, hUW⟩ := isOpen_pi_iff'.1 hW'o gen h1W
    have hV : (⋂ s, {m : Ph | gen s * m ∈ U s}) ∈ 𝓝 (1 : Ph) :=
      Filter.iInter_mem.2 (fun s => ((hU s).1.preimage
        (continuous_const.mul continuous_id)).mem_nhds (by simpa using (hU s).2))
    obtain ⟨M, hMo, hMn, hMV⟩ := exists_open_normal_subset_of_mem_nhds _ hV
    intro k
    obtain ⟨j, hj⟩ := d_pro p ρ gen pr hpre k.1 k.2 M hMo hMn
    refine ⟨j, ?_⟩
    have hmem : (k ^ p ^ j) ∈ Subtype.val ⁻¹' W1 := by
      rw [← hW]
      show compatiblePairCoordinates p ρ gen pr hpre ((k ^ p ^ j : (compatiblePairProjection p ρ gen pr hpre).ker) : compatibleAutPairGroup p ρ gen pr hpre) ∈ W
      have e1 : compatiblePairCoordinates p ρ gen pr hpre ((k ^ p ^ j : (compatiblePairProjection p ρ gen pr hpre).ker) : compatibleAutPairGroup p ρ gen pr hpre) =
          (1, fun s => (k.1.1.2 ^ p ^ j : MulAut Ph) (gen s)) := by
        apply Prod.ext
        · exact (k ^ p ^ j).2
        · rfl
      rw [e1]
      apply hUW
      intro s _
      have h2 := hMV (hj (gen s))
      rw [Set.mem_iInter] at h2
      have h3 := h2 s
      simpa using h3
    rw [hW1] at hmem
    exact hmem
  have hfin : Finite ((compatiblePairProjection p ρ gen pr hpre).ker ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  have hpg : IsPGroup p ((compatiblePairProjection p ρ gen pr hpre).ker ⧸ N) := by
    intro y
    induction y using QuotientGroup.induction_on with
    | H k =>
      obtain ⟨j, hj⟩ := key k
      exact ⟨j, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hj⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hpg
  exact ⟨n, hn⟩

end
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.FreeCoverLift
