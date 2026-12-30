import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.FoxMatrixStatement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem toV_vecMul {R h : ℕ} (u : Fin R → ℤ_[p]) (N : Matrix (Fin R) (Fin h) ℤ_[p]) :
    toV p (u ᵥ* N) = ∑ r, (u r : ℚ_[p]) • toV p (N r) := by
  funext k
  simp [toV, Matrix.vecMul, dotProduct, Finset.sum_apply]

theorem toV_injective_padicInt {h : ℕ} {a b : Fin h → ℤ_[p]} (hab : toV p a = toV p b) : a = b := by
  funext i
  have := congrFun hab i
  simp only [toV] at this
  exact Subtype.ext this

theorem foxMatrixPushesToModule_of_eq_pushedFox (hU : ModuleMatrixEqPushedFox p) : FoxMatrixPushesToModule p := by
  intro hC hG X M act U hF hPairStatement hFox H1 h1 ρ1 hρ1 b' hb'e hb' a UA hFoxA
  set Y : Matrix (Fin M.R) (Fin M.h) ℤ_[p] := Matrix.of fun r => M.ab (M.b r : X.F) with hY
  have hH1o : IsOpen (H1 : Set (padicInertiaSubgroup p)) := hFoxA.1.1
  have hlk : ∀ k : Fin M.h, IsHom p (⊤ : Subgroup M.V) (fun v : M.V => M.ab (v : X.F) k) := by
    intro k
    have hk := hPairStatement.2.2.1 k
    refine ⟨?_, fun v _ w _ => hk.2 v v.2 w w.2⟩
    exact (hk.1.comp_continuous continuous_subtype_val (fun v => v.2)).continuousOn
  have hrowρ : ∀ σ : H1, ∀ r, M.ab (X.ρ ⟨σ, h1 σ.2⟩ (M.b r : X.F)) = (a σ * Y) r := by
    intro σ r
    funext k
    have := hFoxA.2.1 σ (fun v : M.V => M.ab (v : X.F) k) (hlk k) r
    simp only [hρ1, hb'e] at this
    rw [this, Matrix.mul_apply]
    rfl
  have hactab : ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ v ∈ M.V,
      act σ (toV p (M.ab v)) = toV p (M.ab (X.ρ σ v)) :=
    fun σ hσ v hv => funext fun i => (hPairStatement.2.2.2.2 σ hσ v hv i).symm
  have hactY : ∀ σ ∈ H1 ⊓ act.G, ∀ r, act σ (toV p (Y r)) = toV p ((a σ * Y) r) := by
    intro σ hσ r
    have := hactab ⟨σ, h1 hσ.1⟩ hσ.2 (M.b r) (M.b r).2
    rw [← hrowρ ⟨σ, hσ.1⟩ r]
    exact this
  have hd : ∀ σ ∈ H1 ⊓ act.G, ∀ u : Fin M.R → ℤ_[p], act σ (toV p (u ᵥ* Y)) = toV p ((u ᵥ* a σ) ᵥ* Y) := by
    intro σ hσ u
    rw [toV_vecMul, map_sum, Matrix.vecMul_vecMul, toV_vecMul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [LinearEquiv.map_smul, hactY σ hσ r]
  have hO : ∀ σ ∈ H1 ⊓ act.G, Y * Matrix.of (openActionMatrixEntry p act σ) = a σ * Y := by
    intro σ hσ
    have hsingle : ∀ i, act σ (Pi.single i 1) = toV p (openActionMatrixEntry p act σ i) := by
      intro i
      obtain ⟨v, hv, hvi⟩ := hPairStatement.2.2.2.1 (Pi.single i 1)
      have e1 : (Pi.single i 1 : padicRationalSpace p M.h) = toV p (M.ab v) := by
        rw [hvi]
        funext k
        simp only [toV, Pi.single_apply]
        split_ifs <;> simp
      have e2 := hactab ⟨σ, h1 hσ.1⟩ hσ.2 v hv
      have hw : ∀ j, act σ (Pi.single i 1) j = ((M.ab (X.ρ ⟨σ, h1 hσ.1⟩ v) j : ℤ_[p]) : ℚ_[p]) := fun j => by
        rw [e1, e2]
        rfl
      funext j
      have hj : openActionMatrixEntry p act σ i j = M.ab (X.ρ ⟨σ, h1 hσ.1⟩ v) j := by
        have hn : ‖act σ (Pi.single i 1) j‖ ≤ 1 := by
          rw [hw j]
          exact PadicInt.norm_le_one _
        exact (dif_pos hn).trans (Subtype.ext (hw j))
      rw [hw j]
      simp only [toV, hj]
    have hdecomp : ∀ v : Fin M.h → ℤ_[p], toV p v = ∑ i, (v i : ℚ_[p]) • (Pi.single i 1 : padicRationalSpace p M.h) := by
      intro v
      funext k
      simp [toV, Finset.sum_apply, Pi.single_apply]
    have hactv : ∀ v : Fin M.h → ℤ_[p], act σ (toV p v) = toV p (v ᵥ* Matrix.of (openActionMatrixEntry p act σ)) := by
      intro v
      rw [hdecomp, map_sum, toV_vecMul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearEquiv.map_smul, hsingle i]
      rfl
    ext r k
    have h := toV_injective_padicInt ((hactv (Y r)).symm.trans (hactY σ hσ r))
    have h2 := congrFun h k
    rw [← h2]
    rfl
  refine ⟨H1 ⊓ act.G, by rw [Subgroup.coe_inf]; exact hH1o.inter act.G_open, inf_le_left, inf_le_right,
    fun σ hσ => hU hC hG X M act U hF hPairStatement hFox H1 h1 ρ1 hρ1 b' hb'e hb' a UA hFoxA σ hσ.1 hσ.2, ?_, hd, ?_⟩
  · intro σ hσ f
    show openActionSubst p act σ (AbsoluteGrothendieck.DeterminantFactorization.push p Y f) = AbsoluteGrothendieck.DeterminantFactorization.push p Y (AbsoluteGrothendieck.DeterminantFactorization.push p (a σ) f)
    have e0 : openActionSubst p act σ (AbsoluteGrothendieck.DeterminantFactorization.push p Y f) = AbsoluteGrothendieck.DeterminantFactorization.push p (openActionMatrixEntry p act σ) (AbsoluteGrothendieck.DeterminantFactorization.push p Y f) := rfl
    have e1 := (hG.pu.2 M.h M.h (Matrix.of (openActionMatrixEntry p act σ))).2.2.1 M.R Y f
    rw [hO σ hσ] at e1
    exact (e0.trans e1).trans ((hG.pu.2 M.R M.h Y).2.2.1 M.R (a σ) f).symm
  · intro n xs xv hCo e
    funext k
    have := hCo (fun v : M.V => M.ab (v : X.F) k) (hlk k) e
    simp only [hb'e] at this
    exact this

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant



