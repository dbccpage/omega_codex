import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.WeightOneConstantTerms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.CuspClassLemmas
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.WeightOneConstantTerms.SenMatrixFixed

namespace AbsoluteGrothendieck.W83.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.ConstantClassPlane.Lft AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights Matrix Topology Filter

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem w1_main_atEveryPrime (h : InAtEveryPrime p) : W1_Cut_atEveryPrime p := by
  classical
  intro X M z hfull
  let T0 : Matrix (Fin M.R) (Fin M.R) ℂ_[p] := M.T.map (MvPowerSeries.constantCoeff (σ := Fin M.h) (R := ℂ_[p]))
  let Tc : Matrix (Fin M.R) (Fin M.R) z.G.CC := T0.map z.G.io
  have hTc : ∀ i r, PowerSeries.constantCoeff (z.T i r) = Tc i r := fun i r =>
    W71.Sn.onS_const z.G.io z.β (M.T i r)
  have hmem : ∀ v, v ∈ LinearMap.ker (Tc.mulVecLin - LinearMap.id) ↔ Tc *ᵥ v = v := fun v => by
    simp [sub_eq_zero]
  have hkey : ∀ x w, IsEig z.β z.T x w → Tc *ᵥ W72.ev0 w = W72.ev0 w := fun x w hw => by
    funext i
    have h1 := congrArg PowerSeries.constantCoeff (hw.2 i)
    simp only [ThetaConnection, map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul, zero_add, Matrix.mulVec,
      dotProduct, map_sum, hTc, map_one, PowerSeries.constantCoeff_C, mul_zero, add_zero, one_mul] at h1
    simpa [W72.ev0, Matrix.mulVec, dotProduct] using h1
  obtain ⟨-, -, act, cc, up, U, ⟨-, -, hab, -, -⟩, -, -⟩ := M.ex
  refine ⟨LinearMap.ker (Tc.mulVecLin - LinearMap.id), fun x w hw => ?_, fun y hy hc => ?_, fun y hy j => ?_,
    fun v hv hz => ?_⟩
  · refine Submodule.span_induction (p := fun w _ => W72.ev0 w ∈ LinearMap.ker (Tc.mulVecLin - LinearMap.id))
      (fun w hw' => (hmem _).mpr (hkey x w hw'.1)) ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hw
    · refine (hmem _).mpr ?_
      rw [show W72.ev0 (0 : Fin M.R → PowerSeries z.G.CC) = 0 from funext fun r => by simp [W72.ev0],
        Matrix.mulVec_zero]
    · have e : W72.ev0 (a + b) = W72.ev0 a + W72.ev0 b := funext fun r => by simp [W72.ev0]
      rw [e]; exact Submodule.add_mem _ ha hb
    · have e : W72.ev0 (c • a) = c • W72.ev0 a := funext fun r => by simp [W72.ev0]
      rw [e]; exact Submodule.smul_mem _ c ha
  · rw [hmem]
    have e : W72.ev0 (fun r => onZ z.G.io z.β (M.D y r)) = fun r => z.G.io (w1_eps_atEveryPrime M y r) :=
      funext fun r => W71.Ch.onZ_const _
    rw [e]
    funext i
    exact (RingHom.map_mulVec z.G.io T0 (w1_eps_atEveryPrime M y) i).symm.trans
      (congrArg z.G.io (congrFun (w1_cusp_atEveryPrime h M hy hc) i))
  · have hi : ∀ i, ∑ r, W72.ev0 (fun r => onZ z.G.io z.β (M.D y r)) r * z.G.zp (M.ab (M.b r) i) =
        z.G.io (GaussFieldAbelConverse.zc p (M.ab y i)) := fun i => by
      rw [← AbsoluteGrothendieck.W82.Eg.sum_constantCoeff_foxDerivative_mul_atEveryPrime M hy (fun v => M.ab v i) (hab i), map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [W72.ev0, W71.Ch.onZ_const, map_mul, map_mul]
      rfl
    simp only [yCAtEveryPrime, GaussField₂.frm, L1.yBAtEveryPrime, hi]
    rw [form, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_comm]
  · have hv' := (hmem v).mp hv
    obtain ⟨L, hL⟩ := exists_matrix_recovering_constant_terms_atEveryPrime h X M z hfull
    have hL' : L.map z.G.io * (w1_Y_atEveryPrime z).map z.G.io * Tc = Tc := by
      have := congrArg (fun A => A.map z.G.io) hL
      simpa only [Matrix.map_mul] using this
    have hY : (w1_Y_atEveryPrime z).map z.G.io *ᵥ v = 0 := by
      funext j
      have h1 := hz j
      simp only [GaussField₂.frm, Finset.mul_sum] at h1
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, w1_Y_atEveryPrime, Matrix.of_apply, form, map_sum, map_mul,
        Finset.sum_mul, Pi.zero_apply]
      rw [← h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
      show _ = z.G.io (z.c j i) * (v r * z.G.io ((GaussFieldAbelConverse.zc p) (M.ab (M.b r) i)))
      ring
    calc v = Tc *ᵥ v := hv'.symm
      _ = (L.map z.G.io * (w1_Y_atEveryPrime z).map z.G.io * Tc) *ᵥ v := by rw [hL']
      _ = L.map z.G.io *ᵥ ((w1_Y_atEveryPrime z).map z.G.io *ᵥ (Tc *ᵥ v)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hv', hY, Matrix.mulVec_zero]

end

end AbsoluteGrothendieck.W83.Du
