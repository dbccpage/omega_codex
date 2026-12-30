import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.SectionMapEigensections

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem rankOneBaseCp_iota_eq₂ : (rankOneBaseCp p).ι = GaussFieldAbelConverse.zc p := RingHom.ext fun _ => rfl

section
variable {CC CC1 : Type} [NontriviallyNormedField CC] [CharZero CC] [NontriviallyNormedField CC1] [CharZero CC1]
  {h h1 : ℕ}

theorem hasSubst_es_sub_one₂ (β : (Fin h → ℤ_[p]) → CC) :
    MvPowerSeries.HasSubst fun i : Fin h => (es (β (Pi.single i 1)) - 1 : PowerSeries CC) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    show PowerSeries.constantCoeff (es (β (Pi.single i 1)) - 1 : PowerSeries CC) = 0
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, es, PowerSeries.coeff_rescale]
    simp

theorem onS_th_sub_one {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} (j : padicComplexPowerSeries p h →+* PowerSeries CC)
    (hj : ∀ f, j f = onS io β f) (hth : ∀ a, onZ io β (th p a) = es (β a)) (a : Fin h → ℤ_[p]) :
    j (iA p (th p a - 1)) = es (β a) - 1 := by
  rw [iA, map_sub, map_one, map_sub, map_one, hj, rankOneBaseCp_iota_eq₂, ← hth]; rfl

theorem onS_pshC {io : ℂ_[p] →+* CC} {io1 : ℂ_[p] →+* CC1} (γ : CC →+* CC1) (c : CC1) (σ : padicAbsGaloisGroup p)
    {β : (Fin h → ℤ_[p]) → CC} {β1 : (Fin h1 → ℤ_[p]) → CC1} (q : (Fin h → ℤ_[p]) → Fin h1 → ℤ_[p])
    (hio : ∀ a, γ (io a) = io1 (σ • a)) (hβ : ∀ a, β1 (q a) = c * γ (β a))
    (j : padicComplexPowerSeries p h1 →+* PowerSeries CC1) (hj : ∀ f, j f = onS io1 β1 f)
    (hth : ∀ a, onZ io1 β1 (th p a) = es (β1 a)) (f : padicComplexPowerSeries p h) :
    j (twistedSubstitutionCp p σ (latticeMapMatrix₂ p q) f) = mapRescaleRingHom γ c (onS io β f) := by
  rw [hj]
  unfold onS
  rw [rescaleMap_subst γ c _ (hasSubst_es_sub_one₂ β), SenEquivariantTransport.pshC_eq, MvPowerSeries.map_subst (SenEquivariantTransport.hasSubst_transportSubstSeries _),
    MvPowerSeries.subst_comp_subst_apply ((SenEquivariantTransport.hasSubst_transportSubstSeries _).map io1) (hasSubst_es_sub_one₂ β1)]
  congr 1
  · funext i
    have := onS_th_sub_one j hj hth (q (Pi.single i 1))
    rw [hj, hβ] at this
    rw [map_sub, map_one, rescaleMap_es, ← this]; rfl
  · ext I
    simp only [MvPowerSeries.coeff_map, hio]; rfl
end

section
variable {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} {z : Pt M} {z1 : Pt M1} (t : Tr z z1)

theorem beta_q_eq_chi_mul_gamma (a : M.B) : z1.β (t.y.q a) = z1.G.io (chi p t.y.σ) * t.γ (z.β a) := by
  simp only [Pt.β, t.lat.2.2, map_sum, map_mul, t.γ_θ, t.mapEmbeddingEqSmul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem norm_io_chi_eq_one : ‖z1.G.io (chi p t.y.σ)‖ = 1 := by
  rw [z1.G.io_norm, chi, ← rankOneBaseCp_iota_eq₂, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm, PadicInt.norm_units]
end

theorem exists_del_ne_zero {X : Ctx p} (M : Mod X) {act : OpenInertiaAction p M.h} (hP : Pair p X.ρ M.V act M.ab) :
    ∃ r, del p M r ≠ 0 := by
  by_contra hn
  have h0 : ∀ r, del p M r = 0 := fun r => by_contra fun e => hn ⟨r, e⟩
  obtain ⟨v, hv, e⟩ := hP.2.2.2.1 1
  have k := ab_expand M.ex.2.1 hP.2.2.1 ⟨v, hv⟩
  have k2 : M.ab v = 0 := k.trans (Finset.sum_eq_zero fun r _ => by
    rw [show basisAbelianImages M.ab M.b r = 0 from h0 r, smul_zero])
  have := congrFun (e.symm.trans k2) ⟨0, by show 0 < M.d + 1 + M.e; omega⟩
  exact one_ne_zero this

theorem beta_eq_point_beta₂ {X : Ctx p} {M : Mod X} (z : Pt M) {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])}
    (hc : ∀ j a, c j (toV p a) = form (z.c j) a) : beta p z.G.io z.G.θ c = z.β := by
  funext a
  simp only [beta, Pt.β, hc]
