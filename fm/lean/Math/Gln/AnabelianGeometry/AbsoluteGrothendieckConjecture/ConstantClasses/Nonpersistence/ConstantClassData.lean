import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.ActionDifferentialStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.All
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants

namespace AbsoluteGrothendieck.ConstantClassPlane.Top
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X} {z : Pt M} (s : Src z)

theorem beta_eq_map_beta₂ (a : M.B) : s.β a = s.φ (z.β a) := by
  simp only [Src.β, beta, Pt.β, map_sum, map_mul, s.φ_θ, s.mapCompEmbedding, s.c_eq]

theorem map_expSeries_fieldHom {K K' : Type} [NontriviallyNormedField K] [CharZero K] [NontriviallyNormedField K'] [CharZero K']
    (φ : K →+* K') (b : K) : PowerSeries.map φ (es b) = es (φ b) := by
  rw [es, es, ← PowerSeries.map_exp φ, PowerSeries.rescale_map]

theorem onS_eq_map_onS (f : padicComplexPowerSeries p M.h) : onS s.G.io s.β f = PowerSeries.map s.φ (onS z.G.io z.β f) := by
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
  rw [beta_eq_map_beta₂, ← map_expSeries_fieldHom, map_sub, map_one]
  rfl

theorem map_restrictYZero_eq_map_map (ho : s.OnP) : s.T.map restrictYZero = z.T.map (PowerSeries.map s.φ) := by
  ext1 i j
  simp only [Src.T, Pt.T, Matrix.map_apply, ho.2.2.1, onS_eq_map_onS]

theorem exists_ringHom_onPlane_iwasawaToPlane (ho : s.OnP) : ∃ (j : padicComplexPowerSeries p M.h →+* IteratedPowerSeries s.G.CC) (jz : padicIntMvPowerSeries p M.h →+* IteratedPowerSeries s.G.CC),
    s.onP = j ∧ s.iwasawaToPlane = jz := by
  obtain ⟨j, hj, -⟩ := ho.1
  exact ⟨j, j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p)), funext fun f => (hj f).symm, funext fun f => (hj _).symm⟩

theorem rankOneBaseCp_iota₂ : (rankOneBaseCp p).ι = GaussFieldAbelConverse.zc p := RingHom.ext fun a => GaussFieldAbelConverse.Ch.rankOneBaseCp_iota a

theorem planeBoundary_theta_of_generators {K B : Type} [NontriviallyNormedField K] [CharZero K] {R : ℕ} (β γ : B → K) (δ : Fin R → B)
    (T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K))
    (h1 : ∀ r, ∑ i, T i r * (ex (β (δ i)) (γ (δ i)) - 1) = PlaneEulerOperator (ex (β (δ r)) (γ (δ r)))) (v : Fin R → IteratedPowerSeries K) :
    dP β γ δ (ThP T v) = PlaneEulerOperator (dP β γ δ v) := by
  have hE : ∀ (t : Finset (Fin R)) (f : Fin R → IteratedPowerSeries K), PlaneEulerOperator (∑ r ∈ t, f r) = ∑ r ∈ t, PlaneEulerOperator (f r) := by
    intro t f
    simp only [PlaneEulerOperator, map_sum, Finset.mul_sum]
  have hE1 : ∀ f : IteratedPowerSeries K, PlaneEulerOperator (f - 1) = PlaneEulerOperator f := fun f => by simp [PlaneEulerOperator]
  have key : ∀ (u a b : Fin R → IteratedPowerSeries K), (∀ r, ∑ i, T i r * u i = b r) →
      ∑ i, (a i + (T *ᵥ v) i) * u i = ∑ r, (a r * u r + v r * b r) := by
    intro u a b hb
    simp only [add_mul, Finset.sum_add_distrib, ← hb, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [dP, dP, hE]
  refine (key _ _ _ h1).trans (Finset.sum_congr rfl fun r _ => ?_)
  rw [planeEulerOperator_mul, hE1]

theorem planeBoundary_theta (ho : s.OnP) (hJ : ThetaEigenvalueOnJets p) (hD : Dth_Cut p) (v : Fin M.R → IteratedPowerSeries s.G.CC) :
    dP s.β s.γ s.δ (ThP s.T v) = PlaneEulerOperator (dP s.β s.γ s.δ v) := by
  obtain ⟨t, u, hl⟩ := s.sen.2.2.2.2.1
  obtain ⟨j, jz, hj, -⟩ := exists_ringHom_onPlane_iwasawaToPlane s ho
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

theorem planeBoundary_cocycle_mulVec (ho : s.OnP) (hU : ActionCommutesWithDifferential p) (σ : s.Γ) (v : Fin M.R → IteratedPowerSeries s.G.CC) :
    dP s.β s.γ s.δ ((s.U (s.O.res σ)).map s.iwasawaToPlane *ᵥ fun r => s.a2 σ (v r)) = s.a2 σ (dP s.β s.γ s.δ v) := by
  obtain ⟨j, jz, -, hj⟩ := exists_ringHom_onPlane_iwasawaToPlane s ho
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

theorem cocycle_mul_thetaMatrix (ho : s.OnP) (σ : s.Γ) (hσ : s.O.res σ ∈ s.H1) :
    (s.U (s.O.res σ)).map s.iwasawaToPlane * s.T.map (s.a2 σ) =
      ((s.U (s.O.res σ)).map s.iwasawaToPlane).map PlaneEulerOperator + s.T * (s.U (s.O.res σ)).map s.iwasawaToPlane := by
  obtain ⟨t, u, hl⟩ := s.sen.2.2.2.2.1
  obtain ⟨j, jz, hj, -⟩ := exists_ringHom_onPlane_iwasawaToPlane s ho
  have h := congrArg (fun A => A.map j) ((s.sen.2.2.2.2.2 t u hl).1 _ hσ)
  simp only [Matrix.map_mul, Matrix.map_add _ (map_add j)] at h
  have e1 : (cocycleOverPadicComplex p s.U (s.O.res σ)).map j = (s.U (s.O.res σ)).map s.iwasawaToPlane := by
    ext1 a b
    simp only [cocycleOverPadicComplex, Matrix.map_apply, Src.iwasawaToPlane, hj, rankOneBaseCp_iota₂]
  have e2 : (M.T.map (semilinearSeriesAction₂ p s.act (s.O.res σ))).map j = s.T.map (s.a2 σ) := by
    ext1 a b
    simp only [Matrix.map_apply, Src.T, ← hj]
    exact ho.2.2.2.2.2.1 σ _
  have e3 : ((cocycleOverPadicComplex p s.U (s.O.res σ)).map (senDerivation₂ p M.d M.e s.c t)).map j =
      ((s.U (s.O.res σ)).map s.iwasawaToPlane).map PlaneEulerOperator := by
    ext1 a b
    simp only [cocycleOverPadicComplex, Matrix.map_apply, Src.iwasawaToPlane, ← hj, rankOneBaseCp_iota₂]
    exact ho.2.2.2.2.1 t u hl _
  rw [e1, e2, e3] at h
  rw [h, Src.T, hj]

theorem cocycle_map_iwasawaToPlane_mul₂ (ho : s.OnP) (σ τ : s.Γ) (hσ : s.O.res σ ∈ s.H0) (hτ : s.O.res τ ∈ s.H0) :
    (s.U (s.O.res (σ * τ))).map s.iwasawaToPlane =
      (s.U (s.O.res σ)).map s.iwasawaToPlane * ((s.U (s.O.res τ)).map s.iwasawaToPlane).map (s.a2 σ) := by
  obtain ⟨j, jz, -, hj⟩ := exists_ringHom_onPlane_iwasawaToPlane s ho
  rw [map_mul, s.gal.2.2.1 _ hσ _ hτ]
  have e : ((s.U (s.O.res τ)).map s.iwasawaToPlane).map (s.a2 σ) =
      ((s.U (s.O.res τ)).map (openActionSubst p s.act (s.O.res σ))).map s.iwasawaToPlane := by
    ext1 a b
    simp only [Matrix.map_apply, ho.2.2.2.2.2.2.1]
  rw [e, hj, Matrix.map_mul]

theorem cocycle_map_iwasawaToPlane_one₂ (ho : s.OnP) : (s.U 1).map s.iwasawaToPlane = 1 := by
  obtain ⟨j, jz, -, hj⟩ := exists_ringHom_onPlane_iwasawaToPlane s ho
  rw [s.gal.2.1, hj, Matrix.map_one _ (map_zero jz) (map_one jz)]

end
end AbsoluteGrothendieck.ConstantClassPlane.Top
