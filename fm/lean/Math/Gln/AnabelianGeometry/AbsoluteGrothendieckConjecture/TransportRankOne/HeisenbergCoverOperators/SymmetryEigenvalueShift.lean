import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.KernelOnTranslate

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem symmetry_matrix_shifts_eigenvalue (hO : RestrictionToSigmaRingHom p) (hS : TorsionTranslationRingHom p) {CC : Type} [NontriviallyNormedField CC] [CharZero CC]
    {d e R : ℕ} (io : ℂ_[p] →+* CC) {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    {ζ : Fin (d + 1 + e) → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (hHT : openActionHodgeTateData p d e act c up)
    (hL : isLogHodgeTateDecomposition p d e c up t u) (tt : Fin (d + 1) → CC) (β : (Fin (d + 1 + e) → ℤ_[p]) → CC)
    (hβ : beta p io tt c = β) (δ : Fin R → padicComplexPowerSeries p (d + 1 + e))
    (T T' Φ Q : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (hδ : ∀ r, δ r ∈ polydiscFunctionSubring p _)
    (hT : ∀ i j, T i j ∈ polydiscFunctionSubring p _) (hT' : ∀ i j, T' i j ∈ polydiscFunctionSubring p _) (hΦ : ∀ i j, Φ i j ∈ polydiscFunctionSubring p _)
    (hQ : ∀ i j, Q i j ∈ polydiscFunctionSubring p _) (hQr : Q.map (res p io β ζ) = T'.map (res p io β ζ))
    (hE : Φ.map (senDerivation₂ p d e c t) + T * Φ = Φ * Q) (a : Fin (d + 1) → ℂ_[p]) (a0 : Fin e → ℂ_[p])
    (H : ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e), ∑ r, v r * δ r = 0 → ∀ i, T'.mulVec v i = T.mulVec v i +
      (∑ j, MvPowerSeries.C (a j) * t j + ∑ l, MvPowerSeries.C (a0 l) * u l) * v i)
    (i0 : Fin R) (h0 : res p io β ζ (δ i0) ≠ 0) (w : Fin R → PowerSeries CC)
    (hw : (fun r => res p io β ζ (δ r)) ⬝ᵥ w = 0) :
    ThetaConnection (T.map (res p io β ζ)) ((Φ.map (res p io β ζ)).mulVec w) = (Φ.map (res p io β ζ)).mulVec
      (ThetaConnection (T.map (res p io β ζ)) w + (PowerSeries.C (∑ j, tt j * io (a j)) * PowerSeries.X) • w) := by
  obtain ⟨o1, o2, o3⟩ := (hO d e c up CC io tt).2.2.2 act t u hHT hL
  rw [hβ] at o1 o2 o3
  obtain ⟨s1, s2⟩ := torsionShift_log_combinations hS hζ hHT hL
  have m1 : ∀ j, MvPowerSeries.C (a j) * t j ∈ polydiscFunctionSubring p _ := fun j => mul_mem (C_mem_polydiscFunctionSubring _) (s1 j).1
  have m2 : ∀ l, MvPowerSeries.C (a0 l) * u l ∈ polydiscFunctionSubring p _ := fun l => mul_mem (C_mem_polydiscFunctionSubring _) (s2 l).1
  have hla : res p io β ζ (∑ j, MvPowerSeries.C (a j) * t j + ∑ l, MvPowerSeries.C (a0 l) * u l) =
      PowerSeries.C (∑ j, tt j * io (a j)) * PowerSeries.X := by
    rw [translateRes_add io β hS hζ (sum_mem fun j _ => m1 j) (sum_mem fun l _ => m2 l), translateRes_sum io β hS hζ _ m1,
      translateRes_sum io β hS hζ _ m2, map_sum, Finset.sum_mul, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin e)))
        fun l _ => by rw [translateRes_mul io β hS hζ (C_mem_polydiscFunctionSubring _) (s2 l).1, res.eq_1 p io β ζ (u l), (s2 l).2, o2, mul_zero],
      add_zero]
    exact Finset.sum_congr rfl fun j _ => by
      rw [translateRes_mul io β hS hζ (C_mem_polydiscFunctionSubring _) (s1 j).1, translateRes_C io β hS hζ, res, (s1 j).2, o1, map_mul]
      ring
  have hk := res_mulVec_eq_add_smul_of_mem_ker io β hS hζ δ T T' _ hδ hT hT'
    (add_mem (sum_mem fun j _ => m1 j) (sum_mem fun l _ => m2 l)) H i0 h0 w hw
  rw [hla] at hk
  have hC : (Φ.map (res p io β ζ)).map (fun f => PowerSeries.X * PowerSeries.derivative (R := CC) f) +
      T.map (res p io β ζ) * Φ.map (res p io β ζ) = Φ.map (res p io β ζ) * T'.map (res p io β ζ) := by
    rw [← hQr, ← r_mat io β hS hζ hΦ hQ, ← hE, ← r_mat io β hS hζ hT hΦ]
    ext1 i j
    have hm : (T * Φ) i j ∈ polydiscFunctionSubring p _ := by
      rw [Matrix.mul_apply]
      exact sum_mem fun k _ => mul_mem (hT i k) (hΦ k j)
    simp only [Matrix.add_apply, Matrix.map_apply]
    rw [translateRes_add io β hS hζ (sh_E hS hζ hHT hL (hΦ i j)).1 hm, res.eq_1 p io β ζ (senDerivation₂ p d e c t _),
      (sh_E hS hζ hHT hL (hΦ i j)).2, o3]
    rfl
  rw [Th_mulVec_of_intertwining _ _ _ hC]
  congr 1
  funext i
  simp only [ThetaConnection, Pi.add_apply, hk, add_assoc]

end
end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
