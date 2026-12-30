import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightDecompositionBounds.Saturation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part01
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions


namespace AbsoluteGrothendieck.DeterminantFactorization.Hi
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}

theorem ctx_of_galHyp_of_W01_atEveryPrime (hG : FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ) (hW : OnlyWeightsZeroOne p ρ) : CtxAtEveryPrime p ρ := by
  refine ⟨hG, hW, fun V hV => ?_⟩
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  have hP : ProP p V := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hG.2.2.1 hV
  obtain ⟨h, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p F hG.2.2.1 hG.2.2.2.1 V hV
  obtain ⟨μ, hμ⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds_atEveryPrime p H0 V 1 h _ ⟨hG.1, hG.2.1, hP, hi_top ha, continuous_snd⟩
  exact ⟨hP, h, _, μ, hi_top ha, hμ⟩

theorem hi_sat_atEveryPrime (hG : FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ) {V : Subgroup F} (hV : IsOpen (V : Set F)) (φ : V → ℂ_[p])
    (hφ : φ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ V 1)) (D : ℝ) (hD : ∀ v, ‖φ v‖ ≤ D) :
    ∃ (r : ℕ) (l : Fin r → F → ℤ_[p]) (d : Fin r → ℂ_[p]), (∀ j, AbH p ρ V (l j) ∧ ‖d j‖ ≤ D) ∧
      ∀ v : V, φ v = ∑ j, d j * padicIntToComplexPadic p (l j v) := by
  classical
  obtain ⟨h, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p F hG.2.2.1 hG.2.2.2.1 V hV
  choose π hπ hπa using fun i => AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_isHom_of_isAbelianPPowerBasis p (AbsoluteGrothendieck.SecondMomentDistributions.MM.gen_of_free p ha) (Pi.single i 1)
  have ιc : Continuous (padicIntToComplexPadic p) := (AddMonoidHomClass.isometry_of_norm (rankOneBaseCp p).ι
    (AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds.norm_padicIntToComplexPadic p)).continuous
  have rep : ∀ ψ : V → ℂ_[p], ψ ∈ ContinuousPadicComplexHoms p V → ∀ v : V, ψ v = ∑ i, padicIntToComplexPadic p (π i v) * ψ (a i) := fun ψ hψ => by
    obtain ⟨f, -, hu⟩ := (free_basis_exists_homs p F V h a hV ha).2.2 1 ⟨IsLocallyConstant.const _, 0, fun _ => by simp⟩
      fun i => ψ (a i)
    have h1 := hu ψ ⟨⟨hψ.1, fun v w => by simpa using hψ.2 v w⟩, fun _ => rfl⟩
    have h2 := hu (fun v => ∑ i, padicIntToComplexPadic p (π i v) * ψ (a i)) ⟨⟨continuous_finsetSum _ fun i _ =>
      (ιc.comp (hπ i).1.restrict).mul continuous_const, fun v w => by
        simp only [Subgroup.coe_mul, (hπ _).2 _ v.2 _ w.2, padicIntToComplexPadic, map_add, add_mul, Finset.sum_add_distrib,
          MonoidHom.one_apply, Units.val_one, one_mul]⟩, fun j => by
        simp only [hπa, Pi.single_apply]
        rw [Finset.sum_eq_single j] <;> simp +contextual [padicIntToComplexPadic, eq_comm]⟩
    exact congrFun (h1.trans h2.symm)
  have sub : Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ V 1) ≤ ContinuousPadicComplexHoms p V := Submodule.span_le.2 fun ψ ⟨_, _, _, h⟩ => h.1
  obtain ⟨r, c, e, h1, h2⟩ := hi_lin h {y | ∃ ψ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ V 1), y = fun i => ψ (a i)}
  refine ⟨r, fun j x => ∑ i, c j i * π i x, fun j => ∑ i, padicIntToComplexPadic p (e j i) * φ (a i), fun j => ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩,
    fun v => ?_⟩
  · exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hπ i).1
  · intro x hx y hy
    simp only [(hπ _).2 x hx y hy, mul_add, Finset.sum_add_distrib]
  · intro v hv
    refine h1 (fun i => π i v) ?_ j
    rintro _ ⟨ψ, hψ, rfl⟩
    rw [← rep ψ (sub hψ) v]
    exact (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℂ_[p]) (φ := fun _ : V => ℂ_[p]) v))).2
      (fun ψ hψ => hv ψ hψ) hψ
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hD 1)) fun i _ => ?_
    rw [norm_mul, AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds.norm_padicIntToComplexPadic]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hD _)
  · rw [rep φ (sub hφ) v, h2 _ ⟨φ, hφ, rfl⟩]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

end AbsoluteGrothendieck.DeterminantFactorization.Hi
