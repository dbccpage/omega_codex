import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.TwistedVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Js
  AbsoluteGrothendieck.W71.Ch Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem b0_sec_of_atEveryPrime (hO : RestrictionToSigmaRingHom p) (hS : SenSectionChangeOnKoszulVectorsAtEveryPrime p) : SenSectionChangeOnKernelAtEveryPrime p := by
  intro hp d e R act c up U T U' T' hB hB' H δ y a hH h1 h2 h3 CC _ _ io t ⟨r0, hr0⟩ w hw i
  obtain ⟨_, _, _, _, -, hSen⟩ := hB.2
  obtain ⟨th0, u, hL⟩ := hSen.2.2.2.2.1
  obtain ⟨a0, h4⟩ := hS hp d e R act c up U T U' T' hB hB' H δ y a hH h1 h2 h3 th0 u hL
  obtain ⟨⟨j, hj, hjC⟩, -, hlin, hE⟩ := hO d e c up CC io t
  obtain ⟨j1, j2, -⟩ := hE act th0 u hB.1 hL
  have hl := hlin hB.1.2.2.1
  let D : Fin R → padicComplexPowerSeries p (d + 1 + e) := fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (δ r)) - 1
  have hD : ∀ r, j (D r) = es (beta p io t c (δ r)) - 1 := fun r => by
    rw [map_sub, map_one, hj]
    exact congrArg (· - 1) (onZ_th_eq_es₂ hl _)
  have hδ : δ ≠ 0 := fun h0 => hr0 (by rw [h0]; exact (pointMap_padicInt_linear hl).1)
  let Z : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)) := T' - T -
    (∑ j, MvPowerSeries.C (a j) * th0 j + ∑ l, MvPowerSeries.C (a0 l) * u l) • 1
  have hZ : ∀ r l, Z.map j *ᵥ koszulContraction (fun r => j (D r)) (Pi.single r 1) (Pi.single l 1) = 0 := fun r l => by
    funext q
    have h5 : (Z *ᵥ koszulContraction D (Pi.single r 1) (Pi.single l 1)) q = 0 := by
      have := h4 (koszulContraction D (Pi.single r 1) (Pi.single l 1))
        (show koszulContraction D _ _ ⬝ᵥ D = 0 by simp [koszulContraction, mul_comm]) hδ q
      simp only [Z, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination this
    have h6 := congrArg j h5
    rw [map_zero, RingHom.map_mulVec] at h6
    refine Eq.trans (congrFun (congrArg _ (funext fun s => ?_)) q) h6
    simp [koszulContraction, Pi.single_apply, apply_ite j]
  have h7 : j (D r0) ≠ 0 := fun h0 => by
    rw [hD] at h0
    have h8 := eigensection_derivative_es (beta p io t c (δ r0))
    rw [sub_eq_zero.mp h0] at h8
    exact hr0 (by simpa using h8.symm)
  have h9 := congrFun (kos_kill hZ h7 (v := w) (by simp only [dotProduct, hD]; exact hw)) i
  have e1 : Z.map j = T'.map (onS io (beta p io t c)) - T.map (onS io (beta p io t c)) -
      (PowerSeries.C (∑ j, t j * io (a j)) * PowerSeries.X : PowerSeries CC) • 1 := Matrix.ext fun r l => by
    simp only [Z, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, map_add,
      map_sum, hjC, Matrix.one_apply, apply_ite j, map_one, map_zero]
    simp only [hj, j1, j2, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1] at h9
  simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h9
  simp only [ThetaConnection]
  linear_combination h9

theorem b0_eig_of_atEveryPrime (hO : RestrictionToSigmaRingHom p) (hT : SenOperatorOnJetEigenvectorsAtEveryPrime p) : SenEigenvalueOfCoboundaryTwistAtEveryPrime p := by
  intro hp d e R act c up U T hB H m k y a hH h1 h2 CC _ _ io t i
  obtain ⟨_, _, _, _, -, hSen⟩ := hB.2
  obtain ⟨th0, u, hL⟩ := hSen.2.2.2.2.1
  obtain ⟨a0, h3⟩ := hT hp d e act c up hB.1 H y a hH h2 th0 u hL
  obtain ⟨⟨j, hj, hjC⟩, -, -, hE⟩ := hO d e c up CC io t
  obtain ⟨j1, j2, j3⟩ := hE act th0 u hB.1 hL
  let z := MvPowerSeries.map (σ := Fin (d + 1 + e)) (GaussFieldAbelConverse.zc p)
  have h4 : senDerivation₂ p d e c th0 (z (m i)) + T.mulVec (fun r => z (m r)) i = (MvPowerSeries.C ((k : ℤ) : ℂ_[p]) +
      ∑ j, MvPowerSeries.C (a j) * th0 j + ∑ l, MvPowerSeries.C (a0 l) * u l) * z (m i) :=
    MvPowerSeries.ext fun I => h3 R U T hB H (fun r => z (m r)) k (multiIndexTotalDegree I) hH (fun σ hσ r J _ => by
      have h5 : semilinearVectorAction₂ p act U σ (fun r => z (m r)) r = z (auxiliaryActionDatum p act U σ m r) := by
        simp only [semilinearVectorAction₂, cocycleOverPadicComplex, rankOneBaseCp_iota_eq_zc, ← jetInertiaActionRingHom_apply, auxiliaryActionDatum, Matrix.mulVec, dotProduct, map_sum, map_mul,
          Matrix.map_apply, z, actH_map]
      rw [h5, h1 σ hσ, Pi.smul_apply, smul_eq_mul, mul_assoc, map_mul, MvPowerSeries.map_C,
        MvPowerSeries.coeff_C_mul, map_mul, map_pow, zpow_natCast]
      rfl) i I le_rfl
  have h6 := congrArg j h4
  simp only [map_add, map_mul, map_sum, hjC, Matrix.mulVec, dotProduct, Int.cast_natCast, map_natCast] at h6
  simp only [hj, j1, j2, j3, mul_zero, Finset.sum_const_zero, add_zero] at h6
  refine h6.trans ?_
  simp only [map_sum, map_mul, Finset.sum_mul, add_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by simp only [onZ, z]; ring

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
