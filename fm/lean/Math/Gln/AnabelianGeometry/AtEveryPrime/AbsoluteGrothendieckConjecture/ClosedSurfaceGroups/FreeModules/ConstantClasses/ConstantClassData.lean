import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.ConstantClassData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.Statement

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Top
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

theorem beta_eq_phi_beta_atEveryPrime (a : M.B) : s.β a = s.φ (z.β a) := by
  simp only [SrcAtEveryPrime.β, beta, PtAtEveryPrime.β, map_sum, map_mul, s.φ_θ, s.mapCompEmbedding, s.c_eq]

theorem onS_eq_map_phi_atEveryPrime (f : padicComplexPowerSeries p M.h) : onS s.G.io s.β f = PowerSeries.map s.φ (onS z.G.io z.β f) := by
  have hs : MvPowerSeries.HasSubst (fun i : Fin M.h => (es (z.β (Pi.single i 1)) - 1 : PowerSeries z.G.CC)) := by
    refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => ?_
    show PowerSeries.constantCoeff _ = 0
    rw [map_sub, map_one, es, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
    simp
  have h := MvPowerSeries.map_subst hs (h := s.φ) (MvPowerSeries.map z.G.io f)
  have h2 : MvPowerSeries.map s.φ (MvPowerSeries.map z.G.io f) = MvPowerSeries.map s.G.io f := by
    ext I
    simp [s.mapCompEmbedding]
  rw [h2] at h
  refine Eq.trans ?_ h.symm
  unfold onS
  congr 1
  funext i
  rw [beta_eq_phi_beta_atEveryPrime, ← map_expSeries_fieldHom, map_sub, map_one]
  rfl

theorem map_res0_T_eq_map_phi_atEveryPrime (ho : s.OnP) : s.T.map restrictYZero = z.T.map (PowerSeries.map s.φ) := by
  ext1 i j
  simp only [SrcAtEveryPrime.T, PtAtEveryPrime.T, Matrix.map_apply, ho.2.2.1, onS_eq_map_phi_atEveryPrime]

theorem exists_ringHom_onP_iwasawaToPlane₂_atEveryPrime (ho : s.OnP) : ∃ (j : padicComplexPowerSeries p M.h →+* IteratedPowerSeries s.G.CC) (jz : padicIntMvPowerSeries p M.h →+* IteratedPowerSeries s.G.CC),
    s.onP = j ∧ s.iwasawaToPlane = jz := by
  obtain ⟨j, hj, -⟩ := ho.1
  exact ⟨j, j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p)), funext fun f => (hj f).symm, funext fun f => (hj _).symm⟩

theorem dP_theta_eq_euler_dP_atEveryPrime (ho : s.OnP) (hJ : ThetaEigenvalueOnJetsAtEveryPrime p) (hD : Dth_Cut_atEveryPrime p) (v : Fin M.R → IteratedPowerSeries s.G.CC) :
    dP s.β s.γ s.δ (ThP s.T v) = PlaneEulerOperator (dP s.β s.γ s.δ v) := by
  obtain ⟨t, u, hl⟩ := s.sen.2.2.2.2.1
  obtain ⟨j, jz, hj, -⟩ := exists_ringHom_onP_iwasawaToPlane₂_atEveryPrime s ho
  refine planeBoundary_theta_of_generators _ _ _ _ (fun r => ?_) v
  have h := congrArg s.onP (hD hJ X M z s t u hl r)
  rw [ho.2.2.2.2.1 t u hl] at h
  have h2 : ∀ a, j (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p a)) = ex (s.β a) (s.γ a) := fun a => by
    rw [← hj]; exact ho.2.1 a
  rw [hj, map_sum, h2] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_sub, map_one, h2, ← hj]
  rfl

theorem dP_U_mulVec_eq_a2_dP_atEveryPrime (ho : s.OnP) (hU : ActionCommutesWithBoundaryAtEveryPrime p) (σ : s.Γ) (v : Fin M.R → IteratedPowerSeries s.G.CC) :
    dP s.β s.γ s.δ ((s.U (s.O.res σ)).map s.iwasawaToPlane *ᵥ fun r => s.a2 σ (v r)) = s.a2 σ (dP s.β s.γ s.δ v) := by
  obtain ⟨j, jz, -, hj⟩ := exists_ringHom_onP_iwasawaToPlane₂_atEveryPrime s ho
  have h1 : ∀ r, ∑ i, s.iwasawaToPlane (s.U (s.O.res σ) i r) * (ex (s.β (s.δ i)) (s.γ (s.δ i)) - 1) =
      s.a2 σ (ex (s.β (s.δ r)) (s.γ (s.δ r)) - 1) := by
    intro r
    have h := congrArg s.iwasawaToPlane (hU X M z s _ (s.O.res_mem σ) r)
    rw [ho.2.2.2.2.2.2.1] at h
    simp only [← ho.2.1]
    rw [hj] at h ⊢
    simpa only [map_sum, map_mul, map_sub, map_one] using h
  simp only [dP, map_sum, map_mul, ← h1, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem map_U_mul_map_T_atEveryPrime (ho : s.OnP) (σ : s.Γ) (hσ : s.O.res σ ∈ s.H1) :
    (s.U (s.O.res σ)).map s.iwasawaToPlane * s.T.map (s.a2 σ) =
      ((s.U (s.O.res σ)).map s.iwasawaToPlane).map PlaneEulerOperator + s.T * (s.U (s.O.res σ)).map s.iwasawaToPlane := by
  obtain ⟨t, u, hl⟩ := s.sen.2.2.2.2.1
  obtain ⟨j, jz, hj, -⟩ := exists_ringHom_onP_iwasawaToPlane₂_atEveryPrime s ho
  have h := congrArg (fun A => A.map j) ((s.sen.2.2.2.2.2 t u hl).1 _ hσ)
  simp only [Matrix.map_mul, Matrix.map_add _ (map_add j)] at h
  have e1 : (cocycleOverPadicComplex p s.U (s.O.res σ)).map j = (s.U (s.O.res σ)).map s.iwasawaToPlane := by
    ext1 a b
    simp only [cocycleOverPadicComplex, Matrix.map_apply, SrcAtEveryPrime.iwasawaToPlane, hj, rankOneBaseCp_iota₂]
  have e2 : (M.T.map (semilinearSeriesAction₂ p s.act (s.O.res σ))).map j = s.T.map (s.a2 σ) := by
    ext1 a b
    simp only [Matrix.map_apply, SrcAtEveryPrime.T, ← hj]
    exact ho.2.2.2.2.2.1 σ _
  have e3 : ((cocycleOverPadicComplex p s.U (s.O.res σ)).map (senDerivation₂ p M.d M.e s.c t)).map j =
      ((s.U (s.O.res σ)).map s.iwasawaToPlane).map PlaneEulerOperator := by
    ext1 a b
    simp only [cocycleOverPadicComplex, Matrix.map_apply, SrcAtEveryPrime.iwasawaToPlane, ← hj, rankOneBaseCp_iota₂]
    exact ho.2.2.2.2.1 t u hl _
  rw [e1, e2, e3] at h
  rw [h, SrcAtEveryPrime.T, hj]

theorem map_U_res_mul_cocycle_atEveryPrime (ho : s.OnP) (σ τ : s.Γ) (hσ : s.O.res σ ∈ s.H0) (hτ : s.O.res τ ∈ s.H0) :
    (s.U (s.O.res (σ * τ))).map s.iwasawaToPlane =
      (s.U (s.O.res σ)).map s.iwasawaToPlane * ((s.U (s.O.res τ)).map s.iwasawaToPlane).map (s.a2 σ) := by
  obtain ⟨j, jz, -, hj⟩ := exists_ringHom_onP_iwasawaToPlane₂_atEveryPrime s ho
  rw [map_mul, s.gal.2.2.1 _ hσ _ hτ]
  have e : ((s.U (s.O.res τ)).map s.iwasawaToPlane).map (s.a2 σ) =
      ((s.U (s.O.res τ)).map (openActionSubst p s.act (s.O.res σ))).map s.iwasawaToPlane := by
    ext1 a b
    simp only [Matrix.map_apply, ho.2.2.2.2.2.2.1]
  rw [e, hj, Matrix.map_mul]

theorem map_U_one_atEveryPrime (ho : s.OnP) : (s.U 1).map s.iwasawaToPlane = 1 := by
  obtain ⟨j, jz, -, hj⟩ := exists_ringHom_onP_iwasawaToPlane₂_atEveryPrime s ho
  rw [s.gal.2.1, hj, Matrix.map_one _ (map_zero jz) (map_one jz)]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Top

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Top
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_eigBasis_and_isEig_zero_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) (ho : s.OnP) (hB : BaseChangeStatement p) (hC : ClassesOfPointAtEveryPrime p) :
    (∃ xs ws, EigBasis p s.β (s.T.map restrictYZero) xs ws) ∧
    ∃ w, IsEig s.β (s.T.map restrictYZero) 0 w ∧ dd s.β s.δ w = PowerSeries.X := by
  obtain ⟨⟨x, w, i0, he, hx, hd, -⟩, -, hl, -⟩ := hC X M z
  have hβ : s.β = fun a => s.φ (z.β a) := funext (beta_eq_phi_beta_atEveryPrime s)
  have h := (hB z.G.CC s.G.CC z.G.io s.φ M.h M.R z.β z.T x w z.G.io_norm s.φ_norm hl he).1
  rw [← hβ, ← map_res0_T_eq_map_phi_atEveryPrime s ho] at h
  refine ⟨⟨_, _, h⟩, fun r => PowerSeries.map s.φ (w i0 r), ?_, ?_⟩
  · have := h.1.2.2.1 i0
    simp only [hx, map_zero] at this
    exact this
  · have := congrArg (PowerSeries.map s.φ) hd
    rw [PowerSeries.map_X] at this
    rw [← this]
    simp only [dd, map_sum, map_mul, map_sub, map_one, map_expSeries_fieldHom, beta_eq_phi_beta_atEveryPrime, SrcAtEveryPrime.δ]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Top

end
