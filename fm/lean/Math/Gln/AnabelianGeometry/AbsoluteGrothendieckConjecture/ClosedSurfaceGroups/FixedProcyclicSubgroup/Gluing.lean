import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FixedProcyclicSubgroup.RestrictionAndNormalizers

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.FixedProcyclicSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.TruncatedMagnusSeries (Coc Der KK Tr)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ht_glue (hVP : FreeProductExistsUniversal p) (hKP : EigenvectorsOfFreeProduct p) (hDE : DescentStep₂ p) {H0 H : Subgroup (padicInertiaSubgroup p)}
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (hP : ProP p F) (hA : isJointlyContinuousAction p H0 F ρ)
    (h : H ≤ H0) (D1 D2 : Subgroup F) (hD1 : IsClosed (D1 : Set F)) (hD2 : IsClosed (D2 : Set F))
    (ρ1 : H →* MulAut D1) (ρ2 : H →* MulAut D2)
    (h1 : ∀ σ (d : D1), ((ρ1 σ d : D1) : F) = ρ ⟨σ, h σ.2⟩ d)
    (h2 : ∀ σ (d : D2), ((ρ2 σ d : D2) : F) = ρ ⟨σ, h σ.2⟩ d)
    (τ : F) (f : H → D1) (hf : ∀ σ, (f σ : F) = τ⁻¹ * ρ ⟨σ, h σ.2⟩ τ) (hfc : Continuous f)
    (hfm : ∀ σ σ', f (σ * σ') = f σ * ρ1 σ (f σ')) {R1 R2 : ℕ} (b1 : Fin R1 → (⊤ : Subgroup D1))
    (b2 : Fin R2 → (⊤ : Subgroup D2)) (hB1 : IsFreeProPContinuousAction p H D1 ρ1 b1) (hB2 : IsFreeProPContinuousAction p H D2 ρ2 b2)
    (hK1 : ∀ μ, IsMagnusSeries₂ p b1 μ → Tr p ρ1 μ ⊤ f 1 ∧
      ∀ Θ, Der p ρ1 μ 2 (fun _ => 1) (fun _ => 1) Θ → KK p Θ = ⊤)
    (hK2 : ∀ μ, IsMagnusSeries₂ p b2 μ → ∀ Θ, Der p ρ2 μ 2 (fun _ => 1) (fun _ => 1) Θ → KK p Θ = ⊤)
    (hgen : ∀ K : Subgroup F, IsClosed (K : Set F) → D1 ≤ K → D2 ≤ K → τ ∈ K → K = ⊤) :
    isHodgeTateAugmentationModCube p H0 F ρ := by
  have : CompactSpace D1 := isCompact_iff_compactSpace.1 hD1.isCompact
  have : CompactSpace D2 := isCompact_iff_compactSpace.1 hD2.isCompact
  obtain ⟨G, _, _, _, _, _, _, R, ρG, b, j1, j2, t, hPl, hU⟩ :=
    hVP H D1 D2 ρ1 ρ2 f R1 R2 b1 b2 hB1 hB2 hfc hfm
  obtain ⟨q, ⟨hqc, hq1, hq2, hqt⟩, -⟩ := hU F hP D1.subtype D2.subtype τ continuous_subtype_val
    continuous_subtype_val
  have hsur : Function.Surjective q := by
    rw [← MonoidHom.range_eq_top]
    refine hgen _ ?_ (fun d hd => ⟨j1 ⟨d, hd⟩, hq1 ⟨d, hd⟩⟩) (fun d hd => ⟨j2 ⟨d, hd⟩, hq2 ⟨d, hd⟩⟩)
      ⟨t, hqt⟩
    rw [MonoidHom.coe_range]
    exact (isCompact_range hqc).isClosed
  obtain ⟨hBG, -, -, hj1, hj2, hjt, -⟩ := id hPl
  have heq : ∀ σ v, q (ρG σ v) = ht_res p h ρ σ (q v) := by
    intro σ v
    have hρc : Continuous (ρ ⟨σ, h σ.2⟩) := continuous_action_mulAut p hA _
    have hGc : Continuous (ρG σ) := continuous_action_mulAut p hBG.2.2.2.2 σ
    obtain ⟨q', -, hu⟩ := hU F hP ((ρ ⟨σ, h σ.2⟩).toMonoidHom.comp D1.subtype)
      ((ρ ⟨σ, h σ.2⟩).toMonoidHom.comp D2.subtype) (ρ ⟨σ, h σ.2⟩ τ)
      (hρc.comp continuous_subtype_val) (hρc.comp continuous_subtype_val)
    have e1 : q.comp (ρG σ).toMonoidHom = q' := by
      refine hu _ ⟨hqc.comp hGc, fun d => ?_, fun d => ?_, ?_⟩
      · show q (ρG σ (j1 d)) = ρ ⟨σ, h σ.2⟩ (d : F)
        rw [hj1, hq1]
        exact h1 σ d
      · show q (ρG σ (j2 d)) = ρ ⟨σ, h σ.2⟩ (d : F)
        rw [hj2, hq2]
        exact h2 σ d
      · show q (ρG σ t) = ρ ⟨σ, h σ.2⟩ τ
        rw [hjt, map_mul, hqt, hq1]
        show τ * (f σ : F) = _
        rw [hf, mul_inv_cancel_left]
    have e2 : (ρ ⟨σ, h σ.2⟩).toMonoidHom.comp q = q' := by
      refine hu _ ⟨hρc.comp hqc, fun d => ?_, fun d => ?_, ?_⟩
      · show ρ ⟨σ, h σ.2⟩ (q (j1 d)) = ρ ⟨σ, h σ.2⟩ (d : F)
        rw [hq1]
        rfl
      · show ρ ⟨σ, h σ.2⟩ (q (j2 d)) = ρ ⟨σ, h σ.2⟩ (d : F)
        rw [hq2]
        rfl
      · show ρ ⟨σ, h σ.2⟩ (q t) = ρ ⟨σ, h σ.2⟩ τ
        rw [hqt]
    exact DFunLike.congr_fun (e1.trans e2.symm) v
  exact ht_ht2_up p h (hDE H G F ρG (ht_res p h ρ) q hqc hsur heq
    (hKP H D1 D2 G ρ1 ρ2 f R1 R2 R b1 b2 ρG b j1 j2 t hB1 hB2
      ⟨H, hB1.2.1, le_rfl, hfc.continuousOn, fun σ σ' _ _ => hfm σ σ'⟩ hPl hK1 hK2))
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.FixedProcyclicSubgroup
