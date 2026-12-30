import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.FormOnAxis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.Lifts
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.MarkedSystem

namespace AbsoluteGrothendieck.ConstantClassPlane.Dual
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.W71.Du Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M}

theorem beta_eq_map_beta_atEveryPrime (s : SrcAtEveryPrime z) (a : M.B) : s.β a = s.φ (z.β a) := by
  simp only [SrcAtEveryPrime.β, beta, PtAtEveryPrime.β, map_sum, map_mul, s.φ_θ, s.mapCompEmbedding, s.c_eq]

theorem restrictAxis_eq_map_restrictAxis_atEveryPrime (s : SrcAtEveryPrime z) (f : padicComplexPowerSeries p M.h) :
    onS s.G.io s.β f = PowerSeries.map s.φ (onS z.G.io z.β f) := by
  have hs : MvPowerSeries.HasSubst (fun i : Fin M.h => (es (z.β (Pi.single i 1)) - 1 : PowerSeries z.G.CC)) := by
    refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => ?_
    show PowerSeries.constantCoeff _ = 0
    rw [map_sub, map_one, es, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
    simp
  have h := MvPowerSeries.map_subst hs (h := s.φ) (MvPowerSeries.map z.G.io f)
  have h2 : MvPowerSeries.map s.φ (MvPowerSeries.map z.G.io f) = MvPowerSeries.map s.G.io f := by
    ext I
    simp [s.mapCompEmbedding]
  have h3 : ∀ b, PowerSeries.map s.φ (es b) = es (s.φ b) := fun b => by
    rw [es, es, ← PowerSeries.map_exp s.φ, PowerSeries.rescale_map]
  rw [h2] at h
  refine Eq.trans ?_ h.symm
  unfold onS
  congr 1
  funext i
  rw [beta_eq_map_beta_atEveryPrime, ← h3, map_sub, map_one]
  rfl

theorem seriesForm_formMatrixInBasis_swap_and_eq_zero_atEveryPrime (hD : ClassDualityAtEveryPrime p) (hFun : FunAuxiliaryStatement p) (z : PtAtEveryPrime M) (Q : markedGeneratorSystemAtEveryPrime M) (hP : M.Perfect) (x : z.G.CC) :
    (∀ w ∈ z.K x, (∀ w' ∈ z.K x, seriesMatrixForm ((formMatrixInBasis Q.u0 Q.N integralInversionRingHom).map (restrictToSigmaHomAtEveryPrime z)) w w' = 0) → w = 0) ∧
    (∀ w ∈ z.K x, ∀ w' ∈ z.K x, seriesMatrixForm ((formMatrixInBasis Q.u0 Q.N integralInversionRingHom).map (restrictToSigmaHomAtEveryPrime z)) w w' =
      seriesMatrixForm ((formMatrixInBasis Q.u0 Q.N integralInversionRingHom).map (restrictToSigmaHomAtEveryPrime z)) w' w) ∧
    ∀ w ∈ z.K x, ∀ w' ∈ z.K x, (∀ r, PowerSeries.constantCoeff (w r) = 0) →
      (∀ r, PowerSeries.constantCoeff (w' r) = 0) → seriesMatrixForm ((formMatrixInBasis Q.u0 Q.N integralInversionRingHom).map (restrictToSigmaHomAtEveryPrime z)) w w' = 0 := by
  obtain ⟨-, -, -, pr, h1, h2⟩ := hD X M z Q.g Q.n Q.α Q.β Q.y Q.s (fun t => expSeriesUnit (z.β (M.ab (Q.s t)))) Q.mark
    Q.cusp hP Q.hs fun _ => rfl
  obtain ⟨h3, h4, h5⟩ := h2 x
  have hl : ∀ w, LiftAtEveryPrime p z Q.s (w ᵥ* Q.N.map (restrictToSigmaHomAtEveryPrime z)) w := by
    intro w r
    refine (congrFun (vecMul_map_vecMul_map_of_mul_eq_one (restrictToSigmaHomAtEveryPrime z) Q.hN w) r).symm.trans ?_
    rw [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← restrictToSigmaHom_apply_atEveryPrime, ← Q.hD]
    rfl
  have key : ∀ w ∈ z.K x, ∀ w' ∈ z.K x, seriesMatrixForm ((formMatrixInBasis Q.u0 Q.N integralInversionRingHom).map (restrictToSigmaHomAtEveryPrime z)) w w' =
      PowerSeries.C (pr x x w w') * PowerSeries.X := by
    intro w hw w' hw'
    have e := (h1 x x w hw w' hw').1 _ _ (hl w) (hl w')
    rw [sub_self, expSeries_zero₅, mul_one] at e
    rw [← e]
    refine dotProduct_map_formMatrix_eq_bf (restrictToSigmaHomAtEveryPrime z) integralInversionRingHom (PowerSeries.rescale (-1)) (fun f => ?_) (fun t => ?_) Q.rel Q.N w w'
    · rw [restrictToSigmaHom_apply_atEveryPrime, restrictToSigmaHom_apply_atEveryPrime, onZ, onZ, ← inversion_map_zc, AbsoluteGrothendieck.W71.Sn.onS_invA]
    · rw [Q.hu, restrictToSigmaHom_th_atEveryPrime hFun]
      rfl
  refine ⟨fun w hw h => h3 w hw fun w' hw' => ?_, fun w hw w' hw' => ?_, fun w hw w' hw' a a' => ?_⟩
  · have e := h w' hw'
    rw [key w hw w' hw'] at e
    simpa using congrArg (PowerSeries.coeff 1) e
  · rw [key w hw w' hw', key w' hw' w hw, h4 w hw w' hw']
  · rw [key w hw w' hw', h5 w (Submodule.subset_span ⟨hw, a⟩) w' (Submodule.subset_span ⟨hw', a'⟩), map_zero,
      zero_mul]

theorem axisForm_swap_and_eq_zero_of_constantCoeff_atEveryPrime (hD : ClassDualityAtEveryPrime p) (hBC : BaseChangeStatement p) (hCL : ClassesOfPointAtEveryPrime p) (hFun : FunAuxiliaryStatement p) (s : SrcAtEveryPrime z)
    (ho : s.OnP) (Q : markedGeneratorSystemAtEveryPrime M) (hP : M.Perfect) (Bz : Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
    (hB : Bz = formMatrixInBasis Q.u0 Q.N integralInversionRingHom) (x : z.G.CC) : ∀ w ∈ KK s.β (s.T.map restrictYZero) s.δ (s.φ x),
      ((∀ w' ∈ KK s.β (s.T.map restrictYZero) s.δ (s.φ x), b0 (Bz.map s.iwasawaToPlane) w w' = 0) → w = 0) ∧
      ∀ w' ∈ KK s.β (s.T.map restrictYZero) s.δ (s.φ x), b0 (Bz.map s.iwasawaToPlane) w w' = b0 (Bz.map s.iwasawaToPlane) w' w ∧
        ((∀ r, PowerSeries.constantCoeff (w r) = 0) → (∀ r, PowerSeries.constantCoeff (w' r) = 0) →
          b0 (Bz.map s.iwasawaToPlane) w w' = 0) := by
  obtain ⟨⟨xs, ws, -, hE, -⟩, -, hlin, -⟩ := hCL X M z
  have hK := ((hBC z.G.CC s.G.CC z.G.io s.φ M.h M.R z.β z.T xs ws z.G.io_norm s.φ_norm hlin hE).2 s.δ x).1
  have e1 : (fun a => s.φ (z.β a)) = s.β := funext fun a => (beta_eq_map_beta_atEveryPrime s a).symm
  have e2 : z.T.map (PowerSeries.map s.φ) = s.T.map restrictYZero := by
    ext1 i j
    simp only [SrcAtEveryPrime.T, PtAtEveryPrime.T, Matrix.map_apply, ho.2.2.1, restrictAxis_eq_map_restrictAxis_atEveryPrime]
  have e3 : (Bz.map s.iwasawaToPlane).map restrictYZero = (Bz.map (restrictToSigmaHomAtEveryPrime z)).map (PowerSeries.map s.φ) := by
    ext1 i j
    simp only [SrcAtEveryPrime.iwasawaToPlane, Matrix.map_apply, ho.2.2.1, restrictAxis_eq_map_restrictAxis_atEveryPrime, restrictToSigmaHom_apply_atEveryPrime, onZ]
  rw [e1, e2] at hK
  obtain ⟨h1, h2, h3⟩ := seriesForm_formMatrixInBasis_swap_and_eq_zero_atEveryPrime hD hFun z Q hP x
  rw [← hB] at h1 h2 h3
  have := seriesMatrixForm_baseChange_swap_and_eq_zero s.φ (z.K x) _ hK _ h1 h2 h3
  rw [← e3] at this
  exact this

end

end AbsoluteGrothendieck.ConstantClassPlane.Dual
