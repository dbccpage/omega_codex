import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Assembly.WeightZero
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeightMultiplicities.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeightMultiplicities.Statement


namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.SenWeightsSurfaceGroups

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}

theorem exists_senOperator_of_isOpen_atEveryPrime (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ Th, ThSpec p ρ V Th := by
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V) := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd_atEveryPrime ρ hG V hV
  obtain ⟨H, ι, _, bs, w, hH, hHH0, hK, hw⟩ := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_basis ρ hG.2.2.2.2.2 V hV
  exact ⟨_, AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_spec (diffQuotientLimitZero_holds_atEveryPrime hG.1) ρ V bs w H hH hHH0 hK hw⟩

theorem weight_multiplicity_of_open_subgroup_atEveryPrime (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) {s : ℤ → ℕ} (hU : Unif p ρ s) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) (ThV : Module.End ℂ_[p] (ContinuousPadicComplexHoms p V)) (hThV : ThSpec p ρ V ThV) (k : ℤ) :
    mult p V ThV k = V.index * s k + ((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)) := by
  have hfin : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have hFI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hM : IsOpen ((V.normalCore : Subgroup F) : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed V (V.isClosed_of_isOpen hV))
  obtain ⟨Th, hTh⟩ := exists_senOperator_of_isOpen_atEveryPrime p hG _ hM
  rw [← weightsOnInvariantPart_holds p H0 F ρ hG.2.2.2.2.2 V V.normalCore hV hM inferInstance V.normalCore_le
    (AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd_atEveryPrime ρ hG _ hM) ThV Th hThV hTh k]
  have := hU V V.normalCore hV hM inferInstance V.normalCore_le 1 (fun _ _ => rfl) Th hTh k
  rw [this, if_pos rfl]

theorem weights_zero_one_of_uniform_atEveryPrime (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) {s : ℤ → ℕ} (hU : Unif p ρ s)
    (hs : ∀ k, k ≠ 0 → k ≠ 1 → s k = 0) : OnlyWeightsZeroOne p ρ := by
  intro V H k φ hV hH hHH0 hφ hE
  by_contra hk
  push Not at hk
  obtain ⟨Th, hTh⟩ := exists_senOperator_of_isOpen_atEveryPrime p hG V hV
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V) := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd_atEveryPrime ρ hG V hV
  obtain ⟨H1, hH1, -, hK, -⟩ := hG.2.2.2.2.2 V hV
  have h1 : Th ⟨φ, hE.1⟩ = (k : ℂ_[p]) • ⟨φ, hE.1⟩ :=
    hTh (H ⊓ H1) k ⟨φ, hE.1⟩ (by rw [Subgroup.coe_inf]; exact hH.inter hH1)
      (fun σ hσ => hHH0 hσ.1) (fun σ hσ => hK σ hσ.2) ⟨hE.1, fun σ hσ => hE.2 σ hσ.1⟩
  have h2 := weight_multiplicity_of_open_subgroup_atEveryPrime p hG hU V hV Th hTh k
  rw [hs k hk.1 hk.2, if_neg hk.1, if_neg hk.2, mul_zero, mult, Submodule.finrank_eq_zero] at h2
  have h3 : (⟨φ, hE.1⟩ : ContinuousPadicComplexHoms p V) ∈ Module.End.eigenspace Th (k : ℂ_[p]) :=
    Module.End.mem_eigenspace_iff.2 h1
  rw [h2, Submodule.mem_bot] at h3
  exact hφ (congrArg Subtype.val h3)

end

theorem u0w_of_atEveryPrime (hZ : ZerosStatementAtEveryPrime p) : WeightTheoremNoStableClassAtEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ g a b hG hS hH2 hNS
  obtain ⟨Ph, _, _, _, _, _, _, gen, pr, ρt, e, hLS⟩ :=
    special_lift_exists p H0 F ρ g a b hG.2.1 hG.2.2.1 hS hG.2.2.2.2.1 hH2
  obtain ⟨hZG, s, hfin, hsym, hsum, hm⟩ := noStableClassCyclotomicH2_holds_atEveryPrime p H0 F ρ g a b hG hS hH2 hNS
  obtain ⟨s', -, -, hU'⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.Top.isotypicWeightMultiplicity_holds_atEveryPrime p H0 F ρ hG Ph g gen pr ρt e hLS hNS
  have hU0 : Unif p ρ s' := fun V M hV hM hMn hMV ψ hψ Th hTh k => by
    convert hU' V M hV hM hMn hMV ψ hψ Th hTh k
  obtain ⟨T1, hT1⟩ := exists_senOperator_of_isOpen_atEveryPrime p hG ⊤ isOpen_univ
  have hss : s' = s := by
    funext k
    have e1 := weight_multiplicity_of_open_subgroup_atEveryPrime p hG hU0 ⊤ isOpen_univ T1 hT1 k
    have e2 := hm ⊤ inferInstance isOpen_univ T1 hT1 k
    rw [Subgroup.index_top, one_mul] at e1 e2
    omega
  subst hss
  have h0 : 1 ≤ s' 0 := hZ H0 F ρ g a b hG hS hH2 s' hfin hU0
  refine ⟨hZG, ⟨s', hfin, hsym, hsum, h0, hU0⟩, fun hg => weights_zero_one_of_uniform_atEveryPrime p hG hU0 fun k hk0 hk1 => ?_,
    fun V hV hV0 => weights_zero_one_of_uniform_atEveryPrime p hG hU0 fun k hk0 hk1 => ?_⟩
  · have h1 : s' 1 = s' 0 := by simpa using hsym 1
    have hle : ∑ j ∈ ({0, 1, k} : Finset ℤ), s' j ≤ ∑ᶠ j, s' j := by
      rw [finsum_eq_sum_of_support_subset s' (s := hfin.toFinset ∪ {0, 1, k})
        (fun j hj => by simp [Function.mem_support.1 hj])]
      exact Finset.sum_le_sum_of_subset Finset.subset_union_right
    rw [Finset.sum_insert (by simp [hk0.symm]), Finset.sum_insert (by simp [hk1.symm]),
      Finset.sum_singleton] at hle
    omega
  · obtain ⟨Th, hTh⟩ := exists_senOperator_of_isOpen_atEveryPrime p hG V hV
    have e1 := weight_multiplicity_of_open_subgroup_atEveryPrime p hG hU0 V hV Th hTh k
    rw [hV0 Th hTh k hk0 hk1, if_neg hk0, if_neg hk1] at e1
    have hfin' : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
    have hFI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have := hFI.index_ne_zero
    have e2 : V.index * s' k = 0 := by omega
    exact (Nat.mul_eq_zero.1 e2).resolve_left this

theorem analyticVanishingPositiveMeasure_of_genusBound_atEveryPrime (hW : UniformMultiplicitiesBoundWeightsAtEveryPrime p) (hA : HypothesesPassToLargeGenusAtEveryPrime p) (hB : GenusBoundedByWeightsAtEveryPrime p) : ZerosStatementAtEveryPrime p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ g a b hG hS hH2 s hfin hU
  by_contra h0
  have hs0 : s 0 = 0 := by omega
  obtain ⟨V, H1, ρ1, g', a', b', hV, hBg, hG1, hS1, hH1, hT⟩ :=
    hA H0 F ρ g a b hG hS hH2 ((hfin.toFinset ∪ {0, 1}).card + 2)
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  have hWt := hW H0 F ρ hG s (hfin.toFinset ∪ {0, 1}) hU hs0 (fun k hk => by simp [hk])
    (by simp) (by simp) V hV
  have := hB H1 V ρ1 g' a' b' hG1 hS1 hH1 _ (hT _ hWt)
  omega

end

end AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top
