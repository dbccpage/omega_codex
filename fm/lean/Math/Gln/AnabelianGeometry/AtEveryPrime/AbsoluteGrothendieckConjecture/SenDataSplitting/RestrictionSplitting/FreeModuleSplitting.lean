import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.FreeModuleSplitting
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.Splitting

namespace AbsoluteGrothendieck.W71.Ti
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem freeModuleSplittingOnSigma_of_leafExists_atEveryPrime (hL : LeafExists p) (hB : LeafBaseOverGaussFieldAtEveryPrime p) (hF : FunAuxiliaryStatement p) : FreeModuleSplittingOnSigmaAtEveryPrime p := by
  intro hp d e R act c up U T hBare g G ι
  obtain ⟨hHT, H0, H1, n1, c1, hGal, hSen⟩ := hBare
  obtain ⟨Γ, iG, iT, iTG, iMA, S, O, hOio, hN, hsD, -, -, hta, -, -⟩ := hB hp d e act c up hHT g G ι
  let Fr : completeAlgClosedFieldWithAction p := ⟨G.CC, G.iNF, G.iUD, G.iCS, G.iAC, G.iCZ, Γ, iG, iT, iTG, iMA⟩
  obtain ⟨L, Y, C0, hds⟩ := hL Fr S hN hsD
  obtain ⟨D, hsenData, C, C', N, hReal, hLC⟩ :=
    (((unramifiedTowerGroupOpen_holds₂_atEveryPrime p hp d e act c up hHT).2 Fr S O hN hsD).2 L Y C0 hds).2 R H0 U hGal
  obtain ⟨ξ, hξ0, -, -, hξa, x, w, hSp⟩ :=
    senBundleRestrictionSplitsEmb_of_discFunctionProperties hF Fr S O.io O.io_norm (fun a => O.ι_eq a) hN hsD L Y D C C' N hReal hLC
  obtain ⟨hR, H1', T0, n1', c1', hSen', -, -, hDT⟩ := hsenData
  have hTT : T = T0 := senOperator_unique_atEveryPrime p hp d e act c up hHT R H0 H1 H0 H1' ⊤ U U T T0 n1 n1' c1 c1' hSen hSen'
    isOpen_univ (fun _ _ => rfl)
  obtain ⟨hl0, hβ⟩ := ne_zero_and_mul_be_eq_beta O (fun j => G.θ (ι j)) hta
  have h1 := split_rescale (CC := G.CC) hl0 (split_castR hR (split_castH O.hh hSp))
  have h2 : Split p (beta p G.io (fun j => G.θ (ι j)) c) (T.map (onS G.io (beta p G.io (fun j => G.θ (ι j)) c)))
      (fun i => G.θ (ι 0) * x (Fin.cast hR.symm i))
      (fun i j => PowerSeries.rescale (G.θ (ι 0)) (w (Fin.cast hR.symm i) (Fin.cast hR.symm j))) := by
    rw [← hOio]
    have e1 : beta p O.io (fun j => G.θ (ι j)) c =
        fun a : Fin (d + 1 + e) → ℤ_[p] => G.θ (ι 0) * S.be (toV p (a ∘ Fin.cast O.hh)) :=
      funext fun a => (hβ a).symm
    have e2 : T.map (onS O.io (beta p O.io (fun j => G.θ (ι j)) c)) =
        (Matrix.of fun i j : Fin R => (D.T.map fun f => (MvPowerSeries.subst ξ f : PowerSeries G.CC))
          (Fin.cast hR.symm i) (Fin.cast hR.symm j)).map (PowerSeries.rescale (G.θ (ι 0))) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.map_apply, Matrix.of_apply]
      rw [hDT i j, ← hTT]
      exact (restrictionSplitting_key O Y ξ hξ0 hξa _ _ (fun k => by rw [← single_comp_fin_cast O.hh k]; exact hβ _) (T i j)).symm
    rw [e2, e1]
    exact h1
  exact ⟨_, _, AbsoluteGrothendieck.W71.Ch.splittingProperty_of_discFunctionProperties hF G.CC G.io (d + 1 + e) R _ _ _ _ G.io_norm
    (AbsoluteGrothendieck.W71.Sn.beta_eq_sum_mul_beta_single G.io _ c hHT.2.2.1) h2⟩

end

end AbsoluteGrothendieck.W71.Ti
