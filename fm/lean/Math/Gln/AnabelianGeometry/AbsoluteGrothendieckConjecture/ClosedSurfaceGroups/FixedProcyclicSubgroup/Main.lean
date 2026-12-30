import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FixedProcyclicSubgroup.LoopCocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FixedProcyclicSubgroup.Gluing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FixedProcyclicSubgroup.Generation

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.FixedProcyclicSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ProPTreeDecomposition.Top
open AbsoluteGrothendieck.TruncatedMagnusSeries (Coc Der KK Tr)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ht_hyp1 (hST : StableClassMemClosed p) (hSC : ElementHasWeightClosed p) (hO : WeightsOrthogonalOfSumNeOne₂ p) {H0 : Subgroup (padicInertiaSubgroup p)}
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)}
    (hC : ClosedSurfaceGroupHypotheses p ρ a b) {c : F} (hc : MaxCyc c) (hk : OpenKeepsCyclicClass p ρ c) :
    orthogonalProcyclicHypotheses p g a b (fun _ : Fin 1 => c) := by
  obtain ⟨w, hw⟩ := (hSC H0 F ρ g a b hC).1 c (hST H0 F ρ g a b hC c hc hk) hc.1 c (self_mem_cyc₃ c)
  exact ⟨hC.1.2.2.1, hC.2.1, fun _ => hc, fun i j h => absurd (Subsingleton.elim i j) h,
    fun W hW hWo g' a' b' hS _ _ y y' hy hy' =>
      hO H0 F ρ g a b hC c c w w hw hw (by omega) W hW hWo g' a' b' hS y y' hy hy'⟩

theorem ht_cast {F : Type} [Group F] {r : ℕ} {D : Fin r → Subgroup F} {nv : Fin r → ℕ}
    (y : ∀ v, Fin (nv v) → D v) {v w : Fin r} (h : v = w) (e : Fin (nv w)) :
    ∃ c : Fin (nv v), (y v c : F) = y w e := by
  subst h
  exact ⟨e, rfl⟩

theorem ht_of (hGB : AbsoluteGrothendieck.TruncatedMagnusSeries.EigenvectorLinearPartsSpan p) (hI : AbsoluteGrothendieck.TruncatedMagnusSeries.HypothesesPassToTwist p) (hST : StableClassMemClosed p)
    (hSC : ElementHasWeightClosed p) (hO : WeightsOrthogonalOfSumNeOne₂ p) (hG : StableClassGraphOfGroups p) (hGA : GaloisActionOnVertexGroup p) (hL : HomExtendsToOpenSubgroup p)
    (hSE : SectionKeepingCuspClasses p) (hVP : FreeProductExistsUniversal p) (hKP : EigenvectorsOfFreeProduct p) (hD : DescentStep₂ p) : HodgeTateProperty p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hC hW z hz hA
  have hP : ProP p F := hC.1.2.2.1
  have hAct : isJointlyContinuousAction p H0 F ρ := hC.1.2.2.2.2.1
  have hk : OpenKeepsCyclicClass p ρ z := openKeepsCyclicClass_of_openActsByCyclotomicOnClass p (ht_chi p hC.1.2.1 hA)
  obtain ⟨r, D, o, t, u, u', gv, nv, α, β, y, hGr, hPa, hDv, -⟩ :=
    hG H0 F ρ g a b hC 1 _ one_pos (ht_hyp1 p hST hSC hO hC hz hk) (fun _ => hk)
  obtain ⟨⟨e1, v1, hv1, hc1⟩, ⟨e2, v2, hv2, hc2⟩⟩ := hGr.2.2.1 0
  have hz1 : Cyc z = Cyc ((u 0 * v1) * y (o 0) e1 * (u 0 * v1)⁻¹) := by
    have h3 := cyc_conj_eq_cyc_conj (u 0) hc1
    rwa [show u 0 * ((u 0)⁻¹ * z * u 0) * (u 0)⁻¹ = z by group,
      show u 0 * (v1 * (y (o 0) e1 : F) * v1⁻¹) * (u 0)⁻¹ =
        (u 0 * v1) * y (o 0) e1 * (u 0 * v1)⁻¹ by group] at h3
  have hz2 : Cyc z = Cyc ((u' 0 * v2) * y (t 0) e2 * (u' 0 * v2)⁻¹) := by
    have h3 := cyc_conj_eq_cyc_conj (u' 0) hc2
    rwa [show u' 0 * ((u' 0)⁻¹ * z * u' 0) * (u' 0)⁻¹ = z by group,
      show u' 0 * (v2 * (y (t 0) e2 : F) * v2⁻¹) * (u' 0)⁻¹ =
        (u' 0 * v2) * y (t 0) e2 * (u' 0 * v2)⁻¹ by group] at h3
  obtain ⟨H1, h1, ρ1, hr1, hM1, hW1, hA1⟩ := ht_side p hI hGA hL hSE hC hW hz hA (D (o 0)) (α _) (β _)
    (y _) (hGr.1 _).1 (hGr.1 _).2 (hGr.2.2.2.1 _) (hDv _).1 (hDv _).2 (u 0 * v1) e1 hz1
  obtain ⟨H2, h2, ρ2, hr2, hM2, hW2, hA2⟩ := ht_side p hI hGA hL hSE hC hW hz hA (D (t 0)) (α _) (β _)
    (y _) (hGr.1 _).1 (hGr.1 _).2 (hGr.2.2.2.1 _) (hDv _).1 (hDv _).2 (u' 0 * v2) e2 hz2
  obtain ⟨τ, c, hτc, hτ⟩ : ∃ (τ : F) (c : Fin (nv (o 0))),
      Cyc ((ht_cm (u 0 * v1) (D (o 0)) (y (o 0) c) : conjMapSubgroup (u 0 * v1) (D (o 0))) : F) =
        Cyc (τ⁻¹ * z * τ) ∧ (o 0 ≠ t 0 ∨ τ = (u' 0 * v2) * (u 0 * v1)⁻¹) := by
    by_cases hot : o 0 = t 0
    · obtain ⟨c, hc⟩ := ht_cast y hot e2
      refine ⟨_, c, ?_, Or.inr rfl⟩
      have h3 := cyc_conj_eq_cyc_conj ((u' 0 * v2) * (u 0 * v1)⁻¹)⁻¹ hz2
      rw [inv_inv] at h3
      rw [h3, ht_cm_coe, hc]
      congr 1
      group
    · refine ⟨1, e1, ?_, Or.inl hot⟩
      rw [ht_cm_coe, ← hz1]
      simp
  have hcl1 := (markSys_conjMapSubgroup p (u 0 * v1) _ (hGr.1 (o 0)).1 (hGr.1 (o 0)).2).1
  have hcl2 := (markSys_conjMapSubgroup p (u' 0 * v2) _ (hGr.1 (t 0)).1 (hGr.1 (t 0)).2).1
  have : CompactSpace (conjMapSubgroup (u 0 * v1) (D (o 0))) := isCompact_iff_compactSpace.1 hcl1.isCompact
  have : CompactSpace (conjMapSubgroup (u' 0 * v2) (D (t 0))) := isCompact_iff_compactSpace.1 hcl2.isCompact
  obtain ⟨f, hf, hfc, hfm, hfA⟩ := ht_loop p hC hz hA _ hcl1 _ hM1.1.2.1 h1 ρ1 hr1 hM1.2.2 τ c hτc
  obtain ⟨R1, b1, hb1⟩ := hM1.1.2.2.2.1
  obtain ⟨R2, b2, hb2⟩ := hM2.1.2.2.2.1
  have hB1 : IsFreeProPContinuousAction p H1 _ ρ1 b1 := ⟨hM1.1.1, hM1.1.2.1, hM1.1.2.2.1, hb1, hM1.1.2.2.2.2.1⟩
  have hB2 : IsFreeProPContinuousAction p H2 _ ρ2 b2 := ⟨hM2.1.1, hM2.1.2.1, hM2.1.2.2.1, hb2, hM2.1.2.2.2.2.1⟩
  have hHo : IsOpen ((H1 ⊓ H2 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]
    exact hM1.1.2.1.inter hM2.1.2.1
  refine ht_glue p hVP hKP hD ρ hP hAct (inf_le_left.trans h1) _ _ hcl1 hcl2
    (ht_res p inf_le_left ρ1) (ht_res p inf_le_right ρ2) (fun σ d => hr1 _ d) (fun σ d => hr2 _ d) τ
    (fun σ => f ⟨σ, σ.2.1⟩) (fun σ => hf _)
    (hfc.comp (continuous_subtype_val.subtype_mk fun σ : (H1 ⊓ H2 : Subgroup (padicInertiaSubgroup p)) => σ.2.1))
    (fun σ σ' => hfm ⟨σ, σ.2.1⟩ ⟨σ', σ'.2.1⟩) b1 b2 (basis_hypothesis_restrict p hHo _ hB1) (basis_hypothesis_restrict p hHo _ hB2)
    (fun μ hμ => ?_) (fun μ hμ Θ hΘ => ?_)
    (fun K hK hK1 hK2 hτK => ht_gen p hP hGr hPa hv1 hv2 hτ K hK hK1 hK2 hτK)
  · obtain ⟨hk1, ht1⟩ := hGB H1 _ ρ1 _ _ _ _ _ hM1 hW1 e1 hA1 R1 b1 μ hB1 hμ
    exact ⟨ht_tr_res p inf_le_left (ht1 f c 1
      ⟨H1, hM1.1.2.1, le_rfl, hfc.continuousOn, fun σ σ' _ _ => hfm σ σ'⟩ hfA),
      fun Θ hΘ => hk1 Θ (ht_der_up p inf_le_left (f := fun _ => 1) (f' := fun _ => 1) hΘ)⟩
  · exact (hGB H2 _ ρ2 _ _ _ _ _ hM2 hW2 e2 hA2 R2 b2 μ hB2 hμ).1 Θ
      (ht_der_up p inf_le_right (f := fun _ => 1) (f' := fun _ => 1) hΘ)
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.FixedProcyclicSubgroup
