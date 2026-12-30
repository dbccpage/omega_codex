import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.MayerVietoris.ConjugateOpenSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main
namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.MayerVietoris₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.ProPTreeDecomposition Topology Filter
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)

theorem mv_loc_edge (hp : p ≠ 2) (D : Subgroup F) (hD : IsClosed (D : Set F)) {g n : ℕ}
    (α β : Fin g → D) (y : Fin n → D) (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F)
    (ρ1 : H1 →* MulAut D) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p))) (hT : TwistOn p ρ D H1 h f ρ1)
    (hP : ProP p D) (hM : MarkSys p α β y) (hA1 : isJointlyContinuousAction p H1 D ρ1) (hMk : Marked p ρ1 y)
    (c : F) (hc : Bdry D y c) (W : Subgroup F) (hW : IsOpen (W : Set F)) :
    ∀ᶠ σ : H1 in 𝓝 (1 : H1), ∃ u ∈ D, u ∈ W ∧
      ∀ d, d ∈ Cyc c ↔ u⁻¹ * (f σ * ρ ⟨σ, h σ.2⟩ d * (f σ)⁻¹) * u ∈ Cyc c := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  obtain ⟨e0, w, hw, hcw⟩ := hc
  choose e he he1 hemem using fun c => exists_padicInt_hom_range_cyc p hP (y c)
  have hW'o : IsOpen ((W.subgroupOf D : Subgroup D) : Set D) := hW.preimage continuous_subtype_val
  have : Finite (D ⧸ W.subgroupOf D) := (W.subgroupOf D).quotient_finite_of_isOpen hW'o
  have : (W.subgroupOf D).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set N := (W.subgroupOf D).normalCore with hNdef
  have hNo : IsOpen (N : Set D) := Subgroup.isOpen_of_isClosed_of_finiteIndex _
    ((W.subgroupOf D).normalCore_isClosed ((W.subgroupOf D).isClosed_of_isOpen hW'o))
  have hNn : N.Normal := Subgroup.normalCore_normal _
  have hNW : N ≤ W.subgroupOf D := Subgroup.normalCore_le _
  obtain ⟨H, hHo, -, hH⟩ := cuspConjugatorsInNormalSubgroup_of_markSys p ρ1 (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) hp hH1 hP hM hA1 hMk e he he1
    N hNn hNo
  filter_upwards [mv_ev p (H1 := H1) hHo] with σ hσ
  obtain ⟨htriv, hconj⟩ := hH σ hσ
  obtain ⟨s, hs, hsa⟩ := hconj e0
  obtain ⟨uD, huD⟩ : ∃ uD : D, uD = ρ1 σ ⟨w, hw⟩ * s * (⟨w, hw⟩ : D)⁻¹ := ⟨_, rfl⟩
  have huN : uD ∈ N := by
    have e1 : uD = (⟨w, hw⟩ : D) * (((⟨w, hw⟩ : D)⁻¹ * ρ1 σ ⟨w, hw⟩) * s) * (⟨w, hw⟩ : D)⁻¹ := by
      rw [huD]; group
    rw [e1]
    exact hNn.conj_mem _ (N.mul_mem (htriv _) hs) _
  have hmemC : ∀ d : F, d ∈ Cyc c ↔
      ∃ a : ℤ_[p], d = w * (e e0 (Multiplicative.ofAdd a) : D) * w⁻¹ := by
    intro d
    have hcm := grp_cyc_map ((MulAut.conj w).toMonoidHom.comp D.subtype)
      (by exact (continuous_const.mul continuous_subtype_val).mul continuous_const) (y e0)
    have e2 : ((MulAut.conj w).toMonoidHom.comp D.subtype) (y e0) = w * y e0 * w⁻¹ := rfl
    rw [hcw, ← e2, hcm, Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, rfl⟩ := (hemem e0 x).1 hx
      exact ⟨Multiplicative.toAdd u, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, (hemem e0 _).2 ⟨_, rfl⟩, rfl⟩
  have key : ∀ a : ℤ_[p], (uD : F)⁻¹ * (f σ * ρ ⟨σ, h σ.2⟩
      (w * (e e0 (Multiplicative.ofAdd a) : D) * w⁻¹) * (f σ)⁻¹) * uD =
      w * (e e0 (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) * a)) : D) * w⁻¹ := by
    intro a
    have k0 := hT.2.2 σ ((⟨w, hw⟩ : D) * e e0 (Multiplicative.ofAdd a) * (⟨w, hw⟩ : D)⁻¹)
    have k1 : uD⁻¹ * ρ1 σ ((⟨w, hw⟩ : D) * e e0 (Multiplicative.ofAdd a) * (⟨w, hw⟩ : D)⁻¹) * uD =
        (⟨w, hw⟩ : D) * e e0 (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) * a)) *
          (⟨w, hw⟩ : D)⁻¹ := by
      rw [map_mul, map_mul, map_inv, hsa a, huD]
      group
    have k2 := congrArg (Subtype.val) k1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at k2 k0
    rw [k0] at k2
    exact k2
  refine ⟨uD, uD.2, hNW huN, fun d => ⟨fun hd => ?_, fun hd => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := (hmemC d).1 hd
    rw [key a]
    exact (hmemC _).2 ⟨_, rfl⟩
  · obtain ⟨b, hb⟩ := (hmemC _).1 hd
    have hk := key (inertiaCyclotomicCharVal p ((σ⁻¹ : H1) : padicInertiaSubgroup p) * b)
    have hχ : inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) * (inertiaCyclotomicCharVal p ((σ⁻¹ : H1) : padicInertiaSubgroup p) * b) = b := by
      rw [← mul_assoc, grp_loc_chi_inv, one_mul]
    rw [hχ, ← hb] at hk
    have h3 : ρ ⟨σ, h σ.2⟩ (w * (e e0 (Multiplicative.ofAdd
        (inertiaCyclotomicCharVal p ((σ⁻¹ : H1) : padicInertiaSubgroup p) * b)) : D) * w⁻¹) = ρ ⟨σ, h σ.2⟩ d :=
      mul_left_cancel (mul_right_cancel (mul_left_cancel (mul_right_cancel hk)))
    rw [← (ρ ⟨σ, h σ.2⟩).injective h3]
    exact (hmemC _).2 ⟨_, rfl⟩
end
end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.MayerVietoris₂
