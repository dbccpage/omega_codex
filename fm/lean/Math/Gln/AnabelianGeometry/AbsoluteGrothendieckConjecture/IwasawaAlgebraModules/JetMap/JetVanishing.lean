import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.JetMap.Coordinates
namespace AbsoluteGrothendieck.IwasawaAlgebraModules.JetMap₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.IwasawaAlgebraModules
  MvPowerSeries Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem end_jet_eq {h R n j m k : ℕ} (z : Fin h → ℂ_[p]) (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p]))
    (hπ : Coord p h n j π) (s : Fin m → padicIntMvPowerSeries p h) (hs : ∀ a, π (s a) = Pi.single a 1)
    (hkj : k + 1 ≤ j)
    (hadd : ∀ x y : Fin R → padicIntMvPowerSeries p h, padicSeriesVecJet p k z (x + y) = padicSeriesVecJet p k z x + padicSeriesVecJet p k z y)
    (hsm : ∀ (c : ℤ_[p]) (x : Fin R → padicIntMvPowerSeries p h), padicSeriesVecJet p k z (c • x) = padicIntToComplexPadic p c • padicSeriesVecJet p k z x)
    (hker : ∀ x : Fin R → padicIntMvPowerSeries p h, (∀ r, x r ∈ OmegaIdeal p h n ^ (k + 1)) → padicSeriesVecJet p k z x = 0)
    (x : Fin R → padicIntMvPowerSeries p h) : padicSeriesVecJet p k z x = coordinateJet p k z s (complexPadicCoordinates p π x) := by
  set d := x - ∑ q, pc p π x q • (Pi.single q.1 (s q.2) : Fin R → padicIntMvPowerSeries p h) with hd
  have h0 : ∀ r, ∃ e : ℕ, ((p : ℤ_[p]) ^ e) • d r ∈ OmegaIdeal p h n ^ j := fun r =>
    (hπ.2.1 (d r)).1 (end_coord_sub p π s hs x r)
  choose e he using h0
  have hE : ∀ r, ((p : ℤ_[p]) ^ (∑ r, e r)) • d r ∈ OmegaIdeal p h n ^ (k + 1) := by
    intro r
    have hle : e r ≤ ∑ r, e r := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    rw [← Nat.sub_add_cancel hle, pow_add (p : ℤ_[p]), mul_smul]
    exact Ideal.pow_le_pow_right hkj (Submodule.smul_of_tower_mem _ _ (he r))
  have hjd : padicSeriesVecJet p k z d = 0 := by
    have h2 := hker (((p : ℤ_[p]) ^ (∑ r, e r)) • d) hE
    rw [hsm] at h2
    exact (smul_eq_zero.mp h2).resolve_left (end_p_ne p _)
  let J : (Fin R → padicIntMvPowerSeries p h) →+ (Fin R → (Fin h →₀ ℕ) → ℂ_[p]) := AddMonoidHom.mk' (padicSeriesVecJet p k z) hadd
  have hx : x = d + ∑ q, pc p π x q • (Pi.single q.1 (s q.2) : Fin R → padicIntMvPowerSeries p h) := by
    rw [hd, sub_add_cancel]
  have key : padicSeriesVecJet p k z x = padicSeriesVecJet p k z d +
      ∑ q, padicSeriesVecJet p k z (pc p π x q • (Pi.single q.1 (s q.2) : Fin R → padicIntMvPowerSeries p h)) := by
    have h1 : padicSeriesVecJet p k z x = J (d + ∑ q, pc p π x q • (Pi.single q.1 (s q.2) : Fin R → padicIntMvPowerSeries p h)) := by
      rw [← hx]; rfl
    rw [h1, map_add, map_sum]; rfl
  rw [key, hjd, zero_add]
  simp only [coordinateJet, complexPadicCoordinates, hsm]

theorem coordinateJet_eq_zero_of_mem_filtration {h R n j m k : ℕ} (z : Fin h → ℂ_[p]) (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p]))
    (hπ : Coord p h n j π) (s : Fin m → padicIntMvPowerSeries p h) (hs : ∀ a, π (s a) = Pi.single a 1)
    (hkj : k + 1 ≤ j)
    (hadd : ∀ x y : Fin R → padicIntMvPowerSeries p h, padicSeriesVecJet p k z (x + y) = padicSeriesVecJet p k z x + padicSeriesVecJet p k z y)
    (hsm : ∀ (c : ℤ_[p]) (x : Fin R → padicIntMvPowerSeries p h), padicSeriesVecJet p k z (c • x) = padicIntToComplexPadic p c • padicSeriesVecJet p k z x)
    (hker : ∀ x : Fin R → padicIntMvPowerSeries p h, (∀ r, x r ∈ OmegaIdeal p h n ^ (k + 1)) → padicSeriesVecJet p k z x = 0) :
    ∀ v ∈ GG p n R π (k + 1), coordinateJet p k z s v = 0 := by
  intro v hv
  have hle : GG p n R π (k + 1) ≤ LinearMap.ker (coordinateJetLinearMap p k z s) := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨x, hx, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    show coordinateJet p k z s (complexPadicCoordinates p π x) = 0
    rw [← end_jet_eq p z π hπ s hs hkj hadd hsm hker x]
    exact hker x hx
  exact hle hv
end
end AbsoluteGrothendieck.IwasawaAlgebraModules.JetMap₂
