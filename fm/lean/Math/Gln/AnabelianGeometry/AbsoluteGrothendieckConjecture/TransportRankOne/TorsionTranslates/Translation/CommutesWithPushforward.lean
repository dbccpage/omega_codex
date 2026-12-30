import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation.Density
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation.FiniteOrderCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.Composition

namespace AbsoluteGrothendieck.TransportRankOne.Res
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem polyradiusGaussNorm_rescale {h : ℕ} {a : Fin h → ℂ_[p]} (ha : ∀ i, ‖a i‖ = 1) (r : ℝ) (f : padicComplexPowerSeries p h) :
    polyradiusGaussNorm (fun _ => r) (rescale a f) = polyradiusGaussNorm (fun _ => r) f := by
  unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
  congr 1
  funext t
  have key : ‖t.prod fun s m => a s ^ m‖ = 1 := by
    rw [Finsupp.prod, norm_prod]
    simp [norm_pow, ha]
  dsimp only
  rw [coeff_rescale, norm_mul, key, one_mul]

theorem shift_mem_and_gaussNorm_le {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) {r : ℝ} (hr0 : 0 < r)
    (hz : ∀ i, ‖ζ i - 1‖ ≤ r) {f : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    shift p ζ f ∈ tateAlgebraEqualRadius ℂ_[p] h r ∧
      polyradiusGaussNorm (fun _ => r) (shift p ζ f) ≤ polyradiusGaussNorm (fun _ => r) f := by
  rw [shift_eq_rescale_taylorSeriesAt]
  exact ⟨rescale_mem_tateAlgebraEqualRadius (norm_torsionPoint_eq_one hζ) (taylorSeriesAt_mem_tateAlgebraEqualRadius hr0 hz hf),
    (polyradiusGaussNorm_rescale (norm_torsionPoint_eq_one hζ) r _).le.trans (T_gauss' hr0 hz hf)⟩

variable {h0 h : ℕ} (σ : padicAbsGaloisGroup p) (M : Fin h0 → Fin h → ℤ_[p])

theorem Hd_pshC {f : padicComplexPowerSeries p h0} (hf : ConvergesOnOpenPolydisc₂ p f) : ConvergesOnOpenPolydisc₂ p (twistedSubstitutionCp p σ M f) := fun r hr =>
  (AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.th_gauss σ M (rs_pos hr) hr.2.1 (hf r hr)).1

theorem pshC_add (f g : padicComplexPowerSeries p h0) : twistedSubstitutionCp p σ M (f + g) = twistedSubstitutionCp p σ M f + twistedSubstitutionCp p σ M g := by
  rw [← AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.semilinearPushforwardRingHom_apply, ← AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.semilinearPushforwardRingHom_apply, ← AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.semilinearPushforwardRingHom_apply, map_add]

theorem pshC_mul (f g : padicComplexPowerSeries p h0) : twistedSubstitutionCp p σ M (f * g) = twistedSubstitutionCp p σ M f * twistedSubstitutionCp p σ M g := by
  rw [← AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.semilinearPushforwardRingHom_apply, ← AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.semilinearPushforwardRingHom_apply, ← AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.semilinearPushforwardRingHom_apply, map_mul]

theorem pshC_X (j : Fin h0) : twistedSubstitutionCp p σ M (X j) = iA p (th p (M j)) - 1 := by
  rw [AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.pshC_eq, map_X, subst_X (AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.hasSubst_transportSubstSeries M)]
  unfold AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.transportSubstSeries iA
  rw [map_sub, map_one]

omit σ M in
theorem torsionShift_X {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (j : Fin h) :
    shift p ζ (X j) = C (ζ j - 1) + C (ζ j) * X j := by
  obtain ⟨r, hr, -, hz⟩ := exists_admissibleRadius_of_torsionPoint hζ (s := 0) zero_lt_one
  rw [shift_eq_rescale_taylorSeriesAt, taylorShift_X (rs_pos hr) hz j, map_add, rescale_C_cpSeries, rescale_X_cpSeries]

omit σ M in
theorem torsionShift_iA_th_sub_one {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (a : Fin h → ℤ_[p]) :
    shift p ζ (iA p (th p a) - 1) = C (evZ p ζ (iA p (th p a))) * iA p (th p a) - 1 := by
  have e : iA p (th p a) - 1 = iA p (th p a) + C (-1) := by rw [map_neg, map_one, sub_eq_add_neg]
  rw [e, torsionShift_add hζ (Hd_iA _) (Hd_C _), torsionShift_iA_th hζ, torsionShift_C, map_neg, map_one,
    ← sub_eq_add_neg]

theorem torsionShift_pshC_comm {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (ζ0 : Fin h0 → ℂ_[p])
    (hσ : ∀ i, σ • ζ0 i = evZ p ζ (iA p (th p (M i)))) :
    IsPrimePowerTorsionPoint p ζ0 ∧ ∀ f, ConvergesOnOpenPolydisc₂ p f → shift p ζ (twistedSubstitutionCp p σ M f) = twistedSubstitutionCp p σ M (shift p ζ0 f) := by
  obtain ⟨n, hn⟩ := hζ
  have h0 : IsPrimePowerTorsionPoint p ζ0 := ⟨n, fun i => by
    have e : σ • (ζ0 i ^ p ^ n) = σ • (1 : ℂ_[p]) := by
      have h1 := map_pow (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) (ζ0 i) (p ^ n)
      have h2 := map_one (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ)
      simp only [MulSemiringAction.toRingHom_apply] at h1 h2
      exact h1.trans ((congrArg (· ^ p ^ n) (hσ i)).trans ((torsion_evZ_iA_th_pow_eq_one hn _).trans h2.symm))
    exact smul_left_cancel σ e⟩
  refine ⟨h0, fun f hf => ?_⟩
  obtain ⟨r1, hr1, -, hz1⟩ := exists_admissibleRadius_of_torsionPoint h0 (s := 0) zero_lt_one
  obtain ⟨r, hr, hrr, hz⟩ := exists_admissibleRadius_of_torsionPoint ⟨n, hn⟩ hr1.2.1
  have hz0 : ∀ i, ‖ζ0 i - 1‖ ≤ r := fun i => (hz1 i).trans hrr
  refine eq_on_convergent_of_gaussNorm_bounded (fun f => shift p ζ (twistedSubstitutionCp p σ M f)) (fun f => twistedSubstitutionCp p σ M (shift p ζ0 f))
    (fun f g hf hg => ⟨?_, ?_⟩) (fun f g hf hg => ⟨?_, ?_⟩) (fun a => ?_) (fun j => ?_) hr
    (fun f hf => ⟨?_, ?_⟩) hf
  · rw [pshC_add, torsionShift_add ⟨n, hn⟩ (Hd_pshC σ M hf) (Hd_pshC σ M hg)]
  · rw [torsionShift_add h0 hf hg, pshC_add]
  · rw [pshC_mul, torsionShift_mul ⟨n, hn⟩ (Hd_pshC σ M hf) (Hd_pshC σ M hg)]
  · rw [torsionShift_mul h0 hf hg, pshC_mul]
  · rw [AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.semilinear_pushforward_C, torsionShift_C, torsionShift_C, AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.semilinear_pushforward_C]
  · have hs : σ • (ζ0 j - 1) = σ • ζ0 j - 1 := by
      have e1 := map_sub (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) (ζ0 j) 1
      rw [map_one] at e1
      exact e1
    rw [pshC_X, torsionShift_iA_th_sub_one ⟨n, hn⟩, torsionShift_X h0, pshC_add, pshC_mul, AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.semilinear_pushforward_C,
      AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.semilinear_pushforward_C, pshC_X, hs, hσ j, map_sub, map_one]
    ring
  · obtain ⟨m1, g1⟩ := AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.th_gauss σ M (rs_pos hr) hr.2.1 (hf r hr)
    obtain ⟨m2, g2⟩ := shift_mem_and_gaussNorm_le ⟨n, hn⟩ (rs_pos hr) hz m1
    exact ⟨m2, g2.trans g1⟩
  · obtain ⟨m1, g1⟩ := shift_mem_and_gaussNorm_le h0 (rs_pos hr) hz0 (hf r hr)
    obtain ⟨m2, g2⟩ := AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport.th_gauss σ M (rs_pos hr) hr.2.1 m1
    exact ⟨m2, g2.trans g1⟩

end
end AbsoluteGrothendieck.TransportRankOne.Res
