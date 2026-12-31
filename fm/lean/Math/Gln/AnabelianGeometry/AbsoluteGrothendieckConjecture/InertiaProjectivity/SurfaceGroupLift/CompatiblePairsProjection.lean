import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.CompatiblePairsTopology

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

def compatiblePairProj : compatiblePairGroup p ρ gen pr e hpre →* H0 :=
  (MonoidHom.fst H0 (MulAut Ph)).comp (compatiblePairGroup p ρ gen pr e hpre).subtype

theorem continuous_compatiblePairProj : Continuous (compatiblePairProj p ρ gen pr e hpre) :=
  (continuous_fst.comp (continuous_compatiblePairCoords p ρ gen pr e hpre) :
    Continuous fun q => (compatiblePairCoords p ρ gen pr e hpre q).1)

theorem compatiblePairProj_surjective (hPF : ProP p F) : Function.Surjective (compatiblePairProj p ρ gen pr e hpre) := by
  intro σ
  obtain ⟨u, hu1, hu2⟩ := hpre.onto σ
  have h : (σ, u) ∈ Set.range (compatiblePairCoords p ρ gen pr e hpre) := by
    rw [range_compatiblePairCoords p ρ gen pr e hpre hPF]
    exact ⟨hu1, hu2⟩
  obtain ⟨q, hq⟩ := h
  exact ⟨q, congrArg Prod.fst hq⟩

theorem relationSubgroup_mem_NS_one (r : Ph) (hr : r ∈ surfaceRelatorClosure gen) : r ∈ LevelKernelClosure p 1 (⊤ : Subgroup Ph) := by
  apply Subgroup.subset_closure
  refine ⟨Subgroup.mem_top _, fun lam hlam => ?_⟩
  have hc : Continuous lam := by simpa using hlam.1
  let L : Ph →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun v => Multiplicative.ofAdd (lam v))
    (fun a b => by rw [hlam.2 a (Subgroup.mem_top _) b (Subgroup.mem_top _), ofAdd_add])
  have h1 : L r = 1 := a_R_ker gen L (continuous_ofAdd.comp hc) r hr
  have h0 : lam r = 0 := Multiplicative.ofAdd.injective h1
  rw [h0, norm_zero]
  positivity

theorem pro_of_compatiblePairProj_eq_one (q : compatiblePairGroup p ρ gen pr e hpre) (hq : compatiblePairProj p ρ gen pr e hpre q = 1) : Pro p q.1.2 := by
  refine AbsoluteGrothendieck.SenOperatorFreeProP.ProPAutomorphisms.pro_of_trivial_mod_level_one p hpre.proP ⟨g * 2, _, hpre.free⟩ q.1.2 q.2.1 (fun x => ?_)
  apply relationSubgroup_mem_NS_one
  have h1 : q.1.1 = 1 := hq
  rw [← hpre.ker, map_mul, map_inv, q.2.2.1, h1, map_one]
  simp

theorem proP_ker_compatiblePairProj (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hPF : ProP p F) :
    ProP p (compatiblePairProj p ρ gen pr e hpre).ker := by
  intro N hN hNn
  have hc := compactSpace_compatiblePairGroup p ρ gen pr e hpre hH0 hPF
  have hg := isTopologicalGroup_compatiblePairGroup p ρ gen pr e hpre hH0 hPF
  have hKc : CompactSpace (compatiblePairProj p ρ gen pr e hpre).ker := isCompact_iff_compactSpace.1
    (IsClosed.isCompact (by
      rw [MonoidHom.coe_ker]
      exact isClosed_singleton.preimage (continuous_compatiblePairProj p ρ gen pr e hpre)))
  have key : ∀ k : (compatiblePairProj p ρ gen pr e hpre).ker, ∃ j : ℕ, k ^ p ^ j ∈ N := by
    obtain ⟨W1, hW1o, hW1⟩ := isOpen_induced_iff.1 hN
    obtain ⟨W, hWo, hW⟩ := isOpen_induced_iff.1 hW1o
    have h1W : ((1 : H0), gen) ∈ W := by
      have h1 : (1 : (compatiblePairProj p ρ gen pr e hpre).ker) ∈ Subtype.val ⁻¹' W1 := by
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
    obtain ⟨j, hj⟩ := pro_of_compatiblePairProj_eq_one p ρ gen pr e hpre k.1 k.2 M hMo hMn
    refine ⟨j, ?_⟩
    have hmem : (k ^ p ^ j) ∈ Subtype.val ⁻¹' W1 := by
      rw [← hW]
      show compatiblePairCoords p ρ gen pr e hpre ((k ^ p ^ j : (compatiblePairProj p ρ gen pr e hpre).ker) : compatiblePairGroup p ρ gen pr e hpre) ∈ W
      have e1 : compatiblePairCoords p ρ gen pr e hpre ((k ^ p ^ j : (compatiblePairProj p ρ gen pr e hpre).ker) : compatiblePairGroup p ρ gen pr e hpre) =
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
  have hfin : Finite ((compatiblePairProj p ρ gen pr e hpre).ker ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  have hpg : IsPGroup p ((compatiblePairProj p ρ gen pr e hpre).ker ⧸ N) := by
    intro y
    induction y using QuotientGroup.induction_on with
    | H k =>
      obtain ⟨j, hj⟩ := key k
      exact ⟨j, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hj⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hpg
  exact ⟨n, hn⟩

include hpre in
theorem exists_action_lift_of_section₂ (hCharacterProjectionTrace : InertiaProjectiveProP p) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hPF : ProP p F) :
    ∃ ρt : H0 →* MulAut Ph, isJointlyContinuousAction p H0 Ph ρt ∧ (∀ (σ : H0) (v : Ph), pr (ρt σ v) = ρ σ (pr v)) ∧
      isSpecialRelatorLift p H0 gen ρt e := by
  have hc := compactSpace_compatiblePairGroup p ρ gen pr e hpre hH0 hPF
  have hg := isTopologicalGroup_compatiblePairGroup p ρ gen pr e hpre hH0 hPF
  obtain ⟨s, hsc, hs⟩ := hCharacterProjectionTrace H0 (compatiblePairGroup p ρ gen pr e hpre) (compatiblePairProj p ρ gen pr e hpre) hH0
    (continuous_compatiblePairProj p ρ gen pr e hpre) (compatiblePairProj_surjective p ρ gen pr e hpre hPF) (proP_ker_compatiblePairProj p ρ gen pr e hpre hH0 hPF)
  let ρt : H0 →* MulAut Ph :=
    (MonoidHom.snd H0 (MulAut Ph)).comp ((compatiblePairGroup p ρ gen pr e hpre).subtype.comp s)
  have hfst : ∀ σ, (s σ).1.1 = σ := hs
  have hcomp : ∀ (σ : H0) (v : Ph), pr (ρt σ v) = ρ σ (pr v) := by
    intro σ v
    have h1 := (s σ).2.2.1 v
    rw [hfst] at h1
    exact h1
  refine ⟨ρt, ?_, hcomp, ?_⟩
  · show Continuous fun q : H0 × Ph => (s q.1).1.2 q.2
    have h1 : (fun q : H0 × Ph => (s q.1).1.2 q.2) = fun q =>
        endOfBasisImages p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) (compatiblePairCoords p ρ gen pr e hpre (s q.1)).2 q.2 :=
      funext fun q => compatiblePair_apply_eq_endOfBasisImages₂ p ρ gen pr e hpre (s q.1) q.2
    rw [h1]
    exact (continuous_endOfBasisImages_eval p gen hpre.proP (universal_property_of_freeSys p gen hpre.free)).comp
      (((continuous_snd.comp (continuous_compatiblePairCoords p ρ gen pr e hpre)).comp (hsc.comp continuous_fst)).prodMk
        continuous_snd)
  · intro σ
    refine ⟨fun v => a_keepR hpre (hcomp σ) v, ?_⟩
    have h1 := (s σ).2.2.2
    rw [hfst σ] at h1
    exact h1
end
end
end AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
