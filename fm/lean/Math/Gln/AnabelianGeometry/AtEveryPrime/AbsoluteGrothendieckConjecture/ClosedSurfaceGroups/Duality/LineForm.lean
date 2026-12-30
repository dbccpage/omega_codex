import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.LineForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.ChainLifts
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.MarkedChains
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.ProPSurfaceGroupDuality Matrix
open AbsoluteGrothendieck.L0 (FunAuxiliaryStatement BaseChangeStatement es expSeriesUnit expSeries_zero₅ onZ onS KK beta)
open AbsoluteGrothendieck.ConstantClassPlane hiding SrcAtEveryPrime
open AbsoluteGrothendieck.ConstantClassPlane.Dual
open AbsoluteGrothendieck.W71.Du (integralInversionRingHom inversion_map_zc)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem source_beta_eq_map_atEveryPrime {Y : Up.L0.CtxAtEveryPrime p} {M : Up.L0.ModAtEveryPrime Y} {z : Up.L0.PtAtEveryPrime M} (s : SrcAtEveryPrime z) (a : M.B) : s.β a = s.φ (z.β a) := by
  simp only [Up.ConstantClassPlane.SrcAtEveryPrime.β, beta, Up.L0.PtAtEveryPrime.β, map_sum, map_mul, s.φ_θ, s.mapCompEmbedding, s.c_eq]

theorem source_onS_eq_map_atEveryPrime {Y : Up.L0.CtxAtEveryPrime p} {M : Up.L0.ModAtEveryPrime Y} {z : Up.L0.PtAtEveryPrime M} (s : SrcAtEveryPrime z) (f : padicComplexPowerSeries p M.h) :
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
  rw [source_beta_eq_map_atEveryPrime, ← h3, map_sub, map_one]
  rfl
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {g n : ℕ} {α β : Fin g → M.up.V} {y : Fin n → M.up.V}

def closedRestrictToSigmaAtEveryPrime (z : PtAtEveryPrime M) : padicIntMvPowerSeries p M.h →+* PowerSeries z.G.CC := iwasawaRestrictToSigmaAtEveryPrime z.up

theorem lineRestriction_apply_eq_onZ_atEveryPrime (z : PtAtEveryPrime M) (f : padicIntMvPowerSeries p M.h) : closedRestrictToSigmaAtEveryPrime z f = onZ z.G.io z.β f := iwasawaRestrictToSigma_apply_atEveryPrime z.up f

theorem line_form_eq_zero_of_constantCoeff_eq_zero_atEveryPrime (hD : ClassDualityAtEveryPrime p) (hFun : FunAuxiliaryStatement p) (z : PtAtEveryPrime M) (hM : MarkSys p α β y)
    (hCu : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.P.x M.up.V y) (Q : dc_Dat_atEveryPrime M.up α β y) (x : z.G.CC) (hx : z.CuspSectionSpace x = ⊥) :
    (∀ w ∈ z.K x, (∀ w' ∈ z.K x, seriesMatrixForm ((formMatrixInBasis Q.u0 Q.N integralInversionRingHom).map (closedRestrictToSigmaAtEveryPrime z)) w w' = 0) → w = 0) ∧
    (∀ w ∈ z.K x, ∀ w' ∈ z.K x, seriesMatrixForm ((formMatrixInBasis Q.u0 Q.N integralInversionRingHom).map (closedRestrictToSigmaAtEveryPrime z)) w w' =
      seriesMatrixForm ((formMatrixInBasis Q.u0 Q.N integralInversionRingHom).map (closedRestrictToSigmaAtEveryPrime z)) w' w) ∧
    ∀ w ∈ z.K x, ∀ w' ∈ z.K x, (∀ r, PowerSeries.constantCoeff (w r) = 0) →
      (∀ r, PowerSeries.constantCoeff (w' r) = 0) → seriesMatrixForm ((formMatrixInBasis Q.u0 Q.N integralInversionRingHom).map (closedRestrictToSigmaAtEveryPrime z)) w w' = 0 := by
  obtain ⟨-, -, -, pr, h1, h2⟩ := hD X M z g n α β y Q.s (fun t => expSeriesUnit (z.β (M.up.ab (Q.s t)))) hM
    hCu Q.hs fun _ => rfl
  obtain ⟨h3, h4, h5⟩ := h2 x
  have hY : ∀ w ∈ z.K x, (∀ r, PowerSeries.constantCoeff (w r) = 0) → w ∈ z.ConstantCoeffKernelModCusps x := fun w hw a =>
    Submodule.subset_span ⟨hw, by
      show (fun r => PowerSeries.constantCoeff (w r)) ∈ z.Cv 1
      rw [show (fun r => PowerSeries.constantCoeff (w r)) = 0 from funext a]
      exact zero_mem _⟩
  have hl : ∀ w, LiftAtEveryPrime p z Q.s (w ᵥ* Q.N.map (closedRestrictToSigmaAtEveryPrime z)) w := by
    intro w r
    refine (congrFun (vecMul_map_vecMul_map_of_mul_eq_one (closedRestrictToSigmaAtEveryPrime z) Q.hN w) r).symm.trans ?_
    rw [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.map_apply, Q.hD, lineRestriction_apply_eq_onZ_atEveryPrime]
  have key : ∀ w ∈ z.K x, ∀ w' ∈ z.K x, seriesMatrixForm ((formMatrixInBasis Q.u0 Q.N integralInversionRingHom).map (closedRestrictToSigmaAtEveryPrime z)) w w' =
      PowerSeries.C (pr x x w w') * PowerSeries.X := by
    intro w hw w' hw'
    have e := (h1 x x w hw w' hw').1 _ _ (hl w) (hl w')
    rw [sub_self, expSeries_zero₅, mul_one] at e
    rw [← e]
    refine dotProduct_map_formMatrix_eq_bf (closedRestrictToSigmaAtEveryPrime z) integralInversionRingHom (PowerSeries.rescale (-1)) (fun f => ?_) (fun t => ?_) Q.rel Q.N w w'
    · rw [lineRestriction_apply_eq_onZ_atEveryPrime, lineRestriction_apply_eq_onZ_atEveryPrime, onZ, onZ, ← inversion_map_zc, AbsoluteGrothendieck.W71.Sn.onS_invA]
    · rw [Q.hu]
      exact iwasawaRestrictToSigma_groupLike_atEveryPrime hFun z.up _
  refine ⟨fun w hw h => (Submodule.mem_bot _).mp (hx.le ((h3 w hw).mp fun w' hw' => ?_)),
    fun w hw w' hw' => ?_, fun w hw w' hw' a a' => ?_⟩
  · have e := h w' hw'
    rw [key w hw w' hw'] at e
    simpa using congrArg (PowerSeries.coeff 1) e
  · rw [key w hw w' hw', key w' hw' w hw, h4 w hw w' hw']
  · rw [key w hw w' hw', h5 w (hY w hw a) w' (hY w' hw' a'), map_zero, zero_mul]

theorem lineForm_properties_on_source_atEveryPrime (hD : ClassDualityAtEveryPrime p) (hBC : BaseChangeStatement p) (hCL : Up.L0.ClassesOfPointAtEveryPrime p) (hFun : FunAuxiliaryStatement p) {z : PtAtEveryPrime M}
    (s : SrcAtEveryPrime z.up) (ho : s.OnP) (hM : MarkSys p α β y) (hCu : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.P.x M.up.V y)
    (Q : dc_Dat_atEveryPrime M.up α β y) (Bz : Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h))
    (hB : Bz = formMatrixInBasis Q.u0 Q.N integralInversionRingHom) (x : z.G.CC) (hx : z.CuspSectionSpace x = ⊥) :
    ∀ w ∈ KK s.β (s.T.map restrictYZero) s.δ (s.φ x),
      ((∀ w' ∈ KK s.β (s.T.map restrictYZero) s.δ (s.φ x), b0 (Bz.map s.iwasawaToPlane) w w' = 0) → w = 0) ∧
      ∀ w' ∈ KK s.β (s.T.map restrictYZero) s.δ (s.φ x), b0 (Bz.map s.iwasawaToPlane) w w' = b0 (Bz.map s.iwasawaToPlane) w' w ∧
        ((∀ r, PowerSeries.constantCoeff (w r) = 0) → (∀ r, PowerSeries.constantCoeff (w' r) = 0) →
          b0 (Bz.map s.iwasawaToPlane) w w' = 0) := by
  obtain ⟨⟨xs, ws, -, hE, -⟩, -, hlin, -⟩ := hCL X.P M.up z.up
  have hK := ((hBC z.up.G.CC s.G.CC z.up.G.io s.φ M.up.h M.up.R z.up.β z.up.T xs ws
    z.up.G.io_norm s.φ_norm hlin hE).2 s.δ x).1
  have e1 : (fun a => s.φ (z.up.β a)) = s.β := funext fun a => (source_beta_eq_map_atEveryPrime s a).symm
  have e2 : z.up.T.map (PowerSeries.map s.φ) = s.T.map restrictYZero := by
    ext1 i j
    simp only [Up.ConstantClassPlane.SrcAtEveryPrime.T, Up.L0.PtAtEveryPrime.T, Matrix.map_apply, ho.2.2.1, source_onS_eq_map_atEveryPrime]
  have e3 : (Bz.map s.iwasawaToPlane).map restrictYZero = (Bz.map (iwasawaRestrictToSigmaAtEveryPrime z.up)).map (PowerSeries.map s.φ) := by
    ext1 i j
    simp only [Up.ConstantClassPlane.SrcAtEveryPrime.iwasawaToPlane, Matrix.map_apply, ho.2.2.1, source_onS_eq_map_atEveryPrime, iwasawaRestrictToSigma_apply_atEveryPrime, onZ]
  rw [e1, e2] at hK
  obtain ⟨h1, h2, h3⟩ := line_form_eq_zero_of_constantCoeff_eq_zero_atEveryPrime hD hFun z hM hCu Q x hx
  rw [← hB] at h1 h2 h3
  have := seriesMatrixForm_baseChange_swap_and_eq_zero s.φ (z.up.K x) _ hK (Bz.map (iwasawaRestrictToSigmaAtEveryPrime z.up)) h1 h2 h3
  rw [← e3] at this
  exact this

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
