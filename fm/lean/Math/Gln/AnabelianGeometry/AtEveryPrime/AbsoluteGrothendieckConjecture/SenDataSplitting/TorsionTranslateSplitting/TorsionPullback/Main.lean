import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Pullback.DerivationKernel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.Jets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.SectionBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.PullbackEulerOperator


namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting
open AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd MvPowerSeries Filter Topology

noncomputable section

theorem torsionCosetPullback_properties_atEveryPrime {p : ℕ} [Fact p.Prime] (hp3 : 2 ≤ p) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    {d' e' : ℕ} {act' : OpenInertiaAction p (d' + 1 + e')}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} (O : openImageBaseOver d' e' act' c' up' S)
    (hW4 : W4Norm S) (hsD : S.sDom) (htM : S.taAreMonomialVariables)
    (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ) (hC0 : LeafDerivationBound S L Y C0)
    {dA eA : ℕ} {actA : OpenInertiaAction p (dA + 1 + eA)}
    {cA : Fin (dA + 1) → (padicRationalSpace p (dA + 1 + eA) →+ ℂ_[p])}
    {upA : Fin eA → (padicRationalSpace p (dA + 1 + eA) →+ ℂ_[p])} (hHT : openActionHodgeTateData p dA eA actA cA upA)
    (q : padicRationalSpace p (dA + 1 + eA) →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (hq : preservesLattice q)
    (hqe : ∀ ρ a, q (actA ρ a) = act' ρ (q a))
    (lam : Fin (dA + 1) → F.Cp) (mu : Fin eA → Fin S.e → F.Cp) (hW : cg_Wt O cA upA q lam mu)
    (R : ℕ) (H0 H1 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (dA + 1 + eA)))
    (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (dA + 1 + eA))) (n1 : ℕ) (cc : ℝ)
    (hGal : galoisOpenActionCocycleData p (dA + 1 + eA) R actA H0 U)
    (hSen : isSenOperatorOnSeries p dA eA actA cA upA H0 H1 U T0 n1 cc)
    (m : ℕ) (ze : Fin (dA + 1 + eA) → ℂ_[p]) (hze : ∀ i, ze i ^ (p ^ m) = 1) :
    ∃ D : senModuleData S L Y, cg_16u_SenCoset O Y q actA ze m H1 U T0 D ∧
      ∃ (C C' : Matrix (Fin D.R) (Fin D.R) S.PS) (N : leafBundle S L Y),
        leafBundleRealizesSenData D C C' N := by
  classical
  have hA := hHT.1
  have hle : H1 ≤ H0 := hSen.2.1
  obtain ⟨th, u, hLog⟩ := hSen.2.2.2.2.1
  set Hm := levelSubgroupOfAction actA hA m with hHm
  have hHmo : IsOpen (Hm : Set (padicInertiaSubgroup p)) := isOpen_levelSubgroupOfAction hA hHT.2.1 m
  set DH : Subgroup F.G := (H1 ⊓ Hm).comap O.res with hDH
  have hDHo : IsOpen (DH : Set F.G) := (hSen.1.inter hHmo).preimage O.res_cont
  have hDH1 : ∀ σ ∈ DH, O.res σ ∈ H1 := fun σ hσ => hσ.1
  have hDHm : ∀ σ ∈ DH, O.res σ ∈ inertiaCongruenceLevelSet p actA m := fun σ hσ => hσ.2.2
  obtain ⟨k, -, hk⟩ := rad_exists hze (x := 0) zero_lt_one
  have hrad : torsionPointRadius p k ∈ admissibleNormRadii ℂ_[p] p := rho_mem_admissibleNormRadii₂ k
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hrad
  set r0 := torsionPointRadius p k with hyp473
  have hT0 : ∀ i j, T0 i j ∈ tateAlgebraEqualRadius ℂ_[p] (dA + 1 + eA) r0 := hSen.2.2.1 _ hrad
  have hUAm : ∀ (ρ : padicInertiaSubgroup p) i j,
      MvPowerSeries.map (rankOneBaseCp p).ι (U ρ i j) ∈ tateAlgebraEqualRadius ℂ_[p] (dA + 1 + eA) r0 :=
    fun ρ i j => AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate _ hr0.le hr1
  obtain ⟨k0, n2, hn2, hjt⟩ := torsionPullback_jt_bound_atEveryPrime hp3 O Y q hq ze hze
  obtain ⟨n5, -, hJ5⟩ := jet_torsionCosetPullback_atEveryPrime hp3 O Y hHT q hq ze hze R H0 H1 U T0 n1 cc hGal hSen
    (fun th' u' hL' r hr0' hr1' hz f hf => torsionCosetPullback_eulerOperator_atEveryPrime O Y hp3 hHT hq hze hL' hW hr0' hr1' hz hf)
  have hTS : openSubgroupLatticeActionStatement S := tateBoundOpenGroup_holds_atEveryPrime p hp3 d' e' act' c' up' F S O
  let D : senModuleData S L Y :=
    { R := R
      H := DH
      H_open := hDHo
      T := T0.map (torsionCosetPullback O Y q ze)
      T_mem := by
        intro r hr i j
        obtain ⟨hrp, hr1'⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr
        obtain ⟨k', hk1, hk2⟩ := rad_exists hze hr1'
        obtain ⟨-, hk'1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (rho_mem_admissibleNormRadii₂ (p := p) k')
        exact (gaussNorm_torsionCosetPullback_le hq hze hrp hk1 hk'1 hk2 (hSen.2.2.1 _ (rho_mem_admissibleNormRadii₂ k') i j)).1
      U := fun σ => (U (O.res σ)).map (torsionCosetPullbackPadicInt O Y q ze)
      U_int := fun σ _ i j => pullZ_int O Y hq hze _
      U_one := by
        show (U (O.res 1)).map (torsionCosetPullbackPadicInt O Y q ze) = 1
        rw [map_one, hGal.2.1, translatePullbackIntegralHom_fun O Y hq hze]
        exact Matrix.map_one _ (map_zero _) (map_one _)
      U_mul := by
        intro σ hσ τ hτ
        show (U (O.res (σ * τ))).map (torsionCosetPullbackPadicInt O Y q ze) =
          (U (O.res σ)).map (torsionCosetPullbackPadicInt O Y q ze) * ((U (O.res τ)).map (torsionCosetPullbackPadicInt O Y q ze)).map (Y.act σ)
        rw [map_mul, hGal.2.2.1 _ (hle (hDH1 σ hσ)) _ (hle (hDH1 τ hτ)), translatePullbackIntegralHom_fun O Y hq hze,
          Matrix.map_mul]
        congr 1
        ext i j
        simp only [Matrix.map_apply]
        rw [← translatePullbackIntegralHom_fun O Y hq hze, pullZ_act O Y hA hq hqe hze σ (hDHm σ hσ)]
      U_cont := by
        intro r hr ε hε
        obtain ⟨hrp, hr1'⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr
        obtain ⟨k', hk1, hk2⟩ := rad_exists hze hr1'
        obtain ⟨hk'0, hk'1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (rho_mem_admissibleNormRadii₂ (p := p) k')
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
        have hρ1 : max (torsionPointRadius p k') (p : ℝ)⁻¹ < 1 := max_lt hk'1 (inv_lt_one_of_one_lt₀ hp1)
        obtain ⟨kk, hkk⟩ := exists_pow_lt_of_lt_one hε hρ1
        have hcont := hGal.2.2.2.1 kk
        have ht : Tendsto O.res (𝓝 1) (𝓝 1) := by
          have := O.res_cont.tendsto 1
          rwa [map_one] at this
        filter_upwards [ht.eventually hcont] with σ hσ hσH i j
        have hmem := hσ (hle (hDH1 σ hσH)) i j
        have e1 : (U (O.res σ)).map (torsionCosetPullbackPadicInt O Y q ze) i j - (1 : Matrix (Fin R) (Fin R) S.PS) i j =
            torsionCosetPullbackPadicInt O Y q ze (U (O.res σ) i j -
              (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (dA + 1 + eA))) i j) := by
          rw [Matrix.map_apply, translatePullbackIntegralHom_fun O Y hq hze, map_sub]
          congr 1
          rw [Matrix.one_apply, Matrix.one_apply]
          split_ifs
          · exact (map_one _).symm
          · exact (map_zero _).symm
        rw [e1, pullZ_eq]
        refine ((gaussNorm_torsionCosetPullback_le hq hze hrp hk1 hk'1 hk2
          (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate _ hk'0.le hk'1)).2).trans ?_
        exact (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.gaussNorm_map_le_max_pow_of_mem_pow hmem hk'0.le hk'1.le).trans hkk.le
      U_sen := by
        intro σ hσ
        set ρ := O.res σ with hρ
        obtain ⟨hUs, -⟩ := hSen.2.2.2.2.2 th u hLog
        have hrel := hUs ρ (hDH1 σ hσ)
        have hAT : ∀ k j, semilinearSeriesAction₂ p actA ρ (T0 k j) ∈ tateAlgebraEqualRadius ℂ_[p] (dA + 1 + eA) r0 :=
          fun k j => (semilinearSeriesAction_mem_gaussNorm_le actA hr0 hr1 ρ (hT0 k j)).1
        ext i j
        have hij := congrArg (fun M => M i j) hrel
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.add_apply, cocycleOverPadicComplex] at hij
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.add_apply]
        have hL : ∑ x, torsionCosetPullbackPadicInt O Y q ze (U ρ i x) * Y.act σ (torsionCosetPullback O Y q ze (T0 x j)) =
            torsionCosetPullback O Y q ze (∑ x, MvPowerSeries.map (rankOneBaseCp p).ι (U ρ i x) *
              semilinearSeriesAction₂ p actA ρ (T0 x j)) := by
          rw [torsionCosetPullback_sum O Y hq hr0 hk _ _ fun x _ => Subring.mul_mem _ (hUAm ρ i x) (hAT x j)]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [torsionCosetPullback_mul hq hr0 hk (hUAm ρ i x) (hAT x j),
            torsionCosetPullback_equivariant O Y hA hq hqe hze σ (hDHm σ hσ) hr0 hr1 hk (hT0 x j), pullZ_eq]
        have hR : Y.sF * Y.ds (torsionCosetPullbackPadicInt O Y q ze (U ρ i j)) +
            ∑ x, torsionCosetPullback O Y q ze (T0 i x) * torsionCosetPullbackPadicInt O Y q ze (U ρ x j) =
            torsionCosetPullback O Y q ze (senDerivation₂ p dA eA cA th (MvPowerSeries.map (rankOneBaseCp p).ι (U ρ i j)) +
              ∑ x, T0 i x * MvPowerSeries.map (rankOneBaseCp p).ι (U ρ x j)) := by
          rw [torsionCosetPullback_add hq hr0 hk ((log_derivation_E_bounded_derivation hHT hLog hr0 hr1).1 _ (hUAm ρ i j))
            (Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hT0 i x) (hUAm ρ x j)),
            torsionCosetPullback_eulerOperator_atEveryPrime O Y hp3 hHT hq hze hLog hW hr0 hr1 hk (hUAm ρ i j),
            torsionCosetPullback_sum O Y hq hr0 hk _ _ fun x _ => Subring.mul_mem _ (hT0 i x) (hUAm ρ x j)]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [torsionCosetPullback_mul hq hr0 hk (hT0 i x) (hUAm ρ x j), pullZ_eq]
        rw [hL, hR, hij]
      n1 := max (max n2 n1) n5
      n1_le := hn2.trans ((le_max_left _ _).trans (le_max_left _ _))
      c := (k0 : ℝ) + cc
      T_bound := fun n hn i j => by
        have hn' : n2 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
        have hn1 : n1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
        refine (hjt n hn' _ fun r hr => hSen.2.2.1 r hr i j).trans ?_
        have hb := hSen.2.2.2.1 (n + k0) (by omega) i j
        refine hb.trans (le_of_eq ?_)
        push_cast
        ring_nf
      J := fun n hn χ hχ => hJ5 n (le_of_max_le_right hn) χ hχ
      C0 := C0
      dA_snorm_le := fun n hn x hx =>
        hC0 n (hn2.trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn))) x hx }
  obtain ⟨C, C', N, hR, -⟩ := AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂.senModule_leafTheorem p F.Cp F.G S hW4 hsD htM L Y
    (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition_of_tateCondition S hTS) D
  exact ⟨D, ⟨rfl, Set.ext fun σ => ⟨fun hσ => ⟨hσ.1, hσ.2.2⟩,
    fun hσ => ⟨hσ.1, hGal.1.2 (hle hσ.1), hσ.2⟩⟩, fun σ _ i j => rfl, fun i j => rfl⟩, C, C', N, hR⟩

end

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting
