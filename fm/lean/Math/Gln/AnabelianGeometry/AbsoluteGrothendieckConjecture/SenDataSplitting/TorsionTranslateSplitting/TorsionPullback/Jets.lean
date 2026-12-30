import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.JetEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.Equivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.TorsionPointExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.LevelSubgroup


namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

theorem jet_torsionCosetPullback {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : OpenInertiaAction p (d' + 1 + e')}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} (O : openImageBaseOver d' e' act' c' up' S) (Y : leafFunctionData S L)
    {dA eA : ℕ} {actA : OpenInertiaAction p (dA + 1 + eA)}
    {cA : Fin (dA + 1) → (padicRationalSpace p (dA + 1 + eA) →+ ℂ_[p])}
    {upA : Fin eA → (padicRationalSpace p (dA + 1 + eA) →+ ℂ_[p])} (hHT : openActionHodgeTateData p dA eA actA cA upA)
    (q : padicRationalSpace p (dA + 1 + eA) →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (hq : preservesLattice q)
    {m : ℕ} (ze : Fin (dA + 1 + eA) → ℂ_[p]) (hze : ∀ i, ze i ^ (p ^ m) = 1)
    (R : ℕ) (H0 H1 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (dA + 1 + eA)))
    (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (dA + 1 + eA))) (n1 : ℕ) (cc : ℝ)
    (hGal : galoisOpenActionCocycleData p (dA + 1 + eA) R actA H0 U)
    (hSen : isSenOperatorOnSeries p dA eA actA cA upA H0 H1 U T0 n1 cc)
    (hE : ∀ th u, isLogHodgeTateDecomposition p dA eA cA upA th u → ∀ r : ℝ, 0 < r → r < 1 →
      (∀ i, ‖ze i - 1‖ ≤ r) → ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (dA + 1 + eA) r,
        torsionCosetPullback O Y q ze (senDerivation₂ p dA eA cA th f) = Y.sF * Y.ds (torsionCosetPullback O Y q ze f)) :
    ∃ n2 : ℕ, L.n0 ≤ n2 ∧ ∀ n, n2 ≤ n →
      ∀ χ : AddChar (padicRationalSpace p S.h) Cp, (∀ t ∈ S.T, χ t = 1) →
      ∃ g : Matrix (Fin R) (Fin R) S.PS, IsUnit g ∧ ∃ Q : Finset (Fin R),
        g.map S.E + (T0.map (torsionCosetPullback O Y q ze)).map (fun f => taylorExpansionAtChar S χ (Y.jt n f)) * g =
          g * Matrix.diagonal (fun i => if i ∈ Q then 1 else 0) := by
  classical
  obtain ⟨th, u, hLog⟩ := hSen.2.2.2.2.1
  refine ⟨L.n0, le_rfl, fun n hn χ hχ => ?_⟩
  obtain ⟨k, hk, hzk⟩ := rad_exists (p := p) hze (Y.rho_mem n).2.1
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ (p := p) k)
  obtain ⟨z, N, hz, hzN⟩ := exists_torsionPoint_taylorJetComp_pullback (O := O) (Y := Y) hq hze χ hχ hn hzk
  refine torsionPullback_jets_of_logId jetEigenvectorsAtTorsionPoint_holds hp3 Y O.io hHT R H0 H1 U T0 n1 cc hGal hSen hLog
    (torsionCosetPullback O Y q ze) χ n k N z hzN (powerSeriesRingMapHyp_taylorJetComp_pullback hq hze χ hχ hn hk hzk z hz) ?_
  intro f hf
  simp only [J.taylorJetComp]
  rw [hE th u hLog _ hr0 hr1 hzk f hf,
    AbsoluteGrothendieck.GaussPointSenTheory.J.leafTaylorMap_sF_mul_ds Y χ hχ hn (torsionCosetPullback_mem_and_gaussNorm_le hq hze hk hzk hf).1]

end

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting
