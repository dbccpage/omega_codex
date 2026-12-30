import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.WeightBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.DualityStatements

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorOnFunctions
open AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : BaseAtEveryPrime p} (c : CapAtEveryPrime p B)

theorem isOpen_map_proj {U : Subgroup c.F} (hU : IsOpen (U : Set c.F)) : IsOpen (U.map c.pr : Set B.F) := by
  have : Finite (c.F ⧸ U) := U.quotient_finite_of_isOpen hU
  have : (U.map c.pr).FiniteIndex := ⟨fun h => U.index_ne_zero_of_finite
    (Nat.eq_zero_of_zero_dvd (h ▸ U.index_map_dvd c.pr_surjective₅))⟩
  refine Subgroup.isOpen_of_isClosed_of_finiteIndex _ ?_
  rw [Subgroup.coe_map]
  exact ((U.isClosed_of_isOpen hU).isCompact.image c.pr_cont).isClosed

def projToImage (U : Subgroup c.F) (v : U) : U.map c.pr := ⟨c.pr v, v, v.2, rfl⟩

theorem projToImage_surjective (U : Subgroup c.F) : Function.Surjective (projToImage c U) := by
  rintro ⟨_, v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩

theorem exists_hom_descent_of_killsInterCuspSubgroup {U : Subgroup c.F} (hU : IsOpen (U : Set c.F)) {φ : U → ℂ_[p]} (hφ : isContinuousHomToCp p U φ)
    (h0 : KillsInterCuspSubgroup U φ) : ∃ g : U.map c.pr → ℂ_[p], isContinuousHomToCp p _ g ∧ ∀ v, g (projToImage c U v) = φ v := by
  have hq := projToImage_surjective c U
  have hqc : Continuous (projToImage c U) := (c.pr_cont.comp continuous_subtype_val).subtype_mk _
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  let g : U.map c.pr → ℂ_[p] := fun z => φ (Function.surjInv hq z)
  have hg : ∀ v, g (projToImage c U v) = φ v := fun v => by
    have h1 : c.pr (Function.surjInv hq (projToImage c U v) : U) = c.pr v :=
      congrArg Subtype.val (Function.surjInv_eq hq (projToImage c U v))
    have h2 := hφ.2 (Function.surjInv hq (projToImage c U v) * v⁻¹) v
    rw [inv_mul_cancel_right, h0 (_ * v⁻¹) ((c.pr_ker _).1 (by simp [h1])), zero_add] at h2
    exact h2
  refine ⟨g, ⟨(hqc.isClosedMap.isQuotientMap hqc hq).continuous_iff.2 (hφ.1.congr fun v => (hg v).symm),
    fun s t => ?_⟩, hg⟩
  obtain ⟨s, rfl⟩ := hq s
  obtain ⟨t, rfl⟩ := hq t
  rw [show projToImage c U s * projToImage c U t = projToImage c U (s * t) from Subtype.ext (map_mul c.pr _ _).symm, hg, hg, hg, hφ.2]

theorem eig_desc {U : Subgroup c.F} {H : Subgroup (padicInertiaSubgroup p)} (hK : actionPreservesSubgroup p c.ρ H U) {k : ℤ}
    {φ : U → ℂ_[p]} (hφ : isCyclotomicEigenHom p c.ρ U H k φ) {g : U.map c.pr → ℂ_[p]} (hg : isContinuousHomToCp p _ g)
    (he : ∀ v, g (projToImage c U v) = φ v) : isCyclotomicEigenHom p B.ρ (U.map c.pr) H k g := by
  refine ⟨hg, fun σ hσ u h => ?_⟩
  obtain ⟨v, rfl⟩ := projToImage_surjective c U u
  rw [he, ← hφ.2 σ hσ v ((hK σ hσ v).2 v.2), ← he]
  exact congrArg g (Subtype.ext (c.pr_eq σ v).symm)

theorem exists_open_inertia_subgroup_preserving {U : Subgroup c.F} (hU : IsOpen (U : Set c.F)) :
    ∃ K : Subgroup (padicInertiaSubgroup p), IsOpen (K : Set (padicInertiaSubgroup p)) ∧ K ≤ B.H0 ∧ actionPreservesSubgroup p c.ρ K U := by
  obtain ⟨K, hKo, hK0, hK⟩ := OrderOneCase.tgt_grp p c.ρ c.hyp.1.2.2.2.2.1 c.hyp.1.2.1 U hU
  exact ⟨K, hKo, hK0, OrderOneCase.tgt_keeps p c.ρ U K hK⟩

theorem weightsZeroOne_punctured : WeightsZeroOne p c.ρ := by
  intro U H k φ hU hH hH0 hne hφ h0
  obtain ⟨K, hKo, -, hK⟩ := exists_open_inertia_subgroup_preserving c hU
  obtain ⟨g, hg, he⟩ := exists_hom_descent_of_killsInterCuspSubgroup c hU hφ.1 h0
  refine B.w01 _ (H ⊓ K) k g (isOpen_map_proj c hU) (FiniteFunctionAlgebra.alg_open_inf p hH hKo) (inf_le_left.trans hH0)
    (fun h => hne (funext fun v => by rw [← he, h]; rfl))
    (eig_desc c (cl_keeps_mono p c.ρ inf_le_right hK) (cl_eig_mono p c.ρ inf_le_left hφ) hg he)

theorem cuspidalHom_g1 : G1c p c.ρ := by
  intro U hU
  obtain ⟨K, hKo, hK0, hK⟩ := exists_open_inertia_subgroup_preserving c hU
  obtain ⟨H, hHo, -, -, hG⟩ := B.hyp.1.2.2.2.2.2 _ (isOpen_map_proj c hU)
  refine ⟨H ⊓ K, FiniteFunctionAlgebra.alg_open_inf p hHo hKo, inf_le_right.trans hK0, cl_keeps_mono p c.ρ inf_le_right hK,
    fun φ hφ h0 => ?_⟩
  obtain ⟨g, hg, he⟩ := exists_hom_descent_of_killsInterCuspSubgroup c hU hφ h0
  obtain ⟨n, a, ψ, k, hψ, hge⟩ := hG g hg
  refine ⟨n, a, fun i v => ψ i (projToImage c U v), k, fun i =>
    eig_pull_atEveryPrime c (V := U) (U := U.map c.pr) (fun v hv => ⟨v, hv, rfl⟩) (cl_eig_mono p B.ρ inf_le_left (hψ i)), funext fun v => ?_⟩
  rw [← he, hge]
variable (p)

theorem cappedGroupContext_holds : CappedGroupContextAtEveryPrime p := by
  intro B c
  obtain ⟨⟨p2, hH0o, hPro, hFr, hAct, -⟩, hMS, -⟩ := c.hyp
  refine ⟨⟨p2, hH0o, hPro, hFr, hAct, cuspidalHom_g1 c⟩, weightsZeroOne_punctured c, fun V hVo => ?_⟩
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hVo).isCompact
  have hPV : ProP p V := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hPro hVo
  obtain ⟨g', m, α', β', y', hMS', -⟩ :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p c.F c.g c.n c.α c.β c.x hPro hMS V hVo ⟨0, hMS.1⟩
  obtain ⟨R, b', hb'⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_free α' β' y' hMS'
  obtain ⟨μ, hμ⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds_atEveryPrime p ⊤ V 1 R b' ⟨p2, isOpen_univ, hPV, hb', continuous_snd⟩
  exact ⟨hPV, R, b', μ, hb', hμ⟩

end

end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime
