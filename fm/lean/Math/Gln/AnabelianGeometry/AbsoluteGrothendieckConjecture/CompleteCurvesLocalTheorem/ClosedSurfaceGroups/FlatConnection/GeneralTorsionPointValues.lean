import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.StableWeightZeroVectors

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e R m q n : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
  {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}

attribute [local irreducible] evZ

theorem exists_mul_theta_eq_sum_smul (hS : TorsionTranslationRingHom p) (hD : TransportRankOne.PowerSeriesDivisionStep p) (hp : 3 ≤ p) {U Q} (hB : ClosedSurfaceClasses.IsFreeSenModuleWith p d e R act c up U T Q)
    (hL : isLogHodgeTateDecomposition p d e c up t u) (E : Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (W : Matrix (Fin R) (Fin q) (padicComplexPowerSeries p (d + 1 + e))) (L : Matrix (Fin n) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (hE : ∀ i j, E i j ∈ boundedFunctionSubring₂ hD hp _) (hW : ∀ i j, W i j ∈ boundedFunctionSubring₂ hD hp _) (hLB : ∀ i j, L i j ∈ boundedFunctionSubring₂ hD hp _)
    (hLW : L * W = 0) (hTE : ∀ ζ, IsPrimePowerTorsionPoint p ζ → ∀ y, ∃ z,
      (T.map (evZ p ζ)).mulVec ((E.map (evZ p ζ)).mulVec y) = (W.map (evZ p ζ)).mulVec z) :
    ∃ (a : Fin (d + 1) → Matrix (Fin n) (Fin m) (padicComplexPowerSeries p (d + 1 + e))) (a' : Fin e → Matrix (Fin n) (Fin m) (padicComplexPowerSeries p (d + 1 + e))),
      (∀ k i j, a k i j ∈ boundedFunctionSubring₂ hD hp _) ∧ (∀ k i j, a' k i j ∈ boundedFunctionSubring₂ hD hp _) ∧
      L * (E.map (senDerivation₂ p d e c t) + T * E) = ∑ j, t j • a j + ∑ l, u l • a' l := by
  obtain ⟨hHT, H0, H1, n1, c1, hG, hSA⟩ := id hB
  have hT : ∀ i j, T i j ∈ polydiscFunctionSubring p _ := fun i j r hr => hSA.2.2.1 r hr i j
  have hEH := fun i j => B_H hD hp (hE i j)
  have hLH := fun i j => B_H hD hp (hLB i j)
  have hO : ∀ i j, HasGrowthOrderLeOne p ((E.map (senDerivation₂ p d e c t) + T * E) i j) := fun i j => by
    have o1 : HasGrowthOrderLeOne p (senDerivation₂ p d e c t (E i j)) := by
      rw [sz_E_eq]
      refine O_sum hD hp _ fun k => ?_
      rw [mul_comm]
      exact hasGrowthOrderLeOne_mul_of_mem_boundedFunctionSubring hD hp (dth_mem_B_of_mem hD hp _ (hE _ _)) (O_t hD hp hHT hL k)
    have o2 : HasGrowthOrderLeOne p ((T * E) i j) := by
      rw [Matrix.mul_apply]
      refine O_sum hD hp _ fun k => ?_
      rw [mul_comm]
      exact hasGrowthOrderLeOne_mul_of_mem_boundedFunctionSubring hD hp (hE _ _) ⟨hT i k, n1, c1, fun n hn => hSA.2.2.2.1 n hn i k⟩
    exact (hD hp _).2.1 _ _ o1 o2
  refine exists_matrix_eq_sum_smul_add_sum_smul hD hp hL (fun i j => ?_) fun ζ hζ => ?_
  · rw [Matrix.mul_apply]
    exact O_sum hD hp _ fun k => hasGrowthOrderLeOne_mul_of_mem_boundedFunctionSubring hD hp (hLB _ _) (hO k j)
  · have h1 : ∀ i j, E.map (senDerivation₂ p d e c t) i j ∈ polydiscFunctionSubring p _ := fun i j => (E_mem_polydiscFunctionSubring_and_evZ_eq_zero hS hHT hL hζ (hEH i j)).1
    have h2 : (E.map (senDerivation₂ p d e c t)).map (evZ p ζ) = 0 :=
      Matrix.ext fun i j => (E_mem_polydiscFunctionSubring_and_evZ_eq_zero hS hHT hL hζ (hEH i j)).2
    have h3 : L.map (evZ p ζ) * W.map (evZ p ζ) = 0 := by
      rw [← matrix_map_evZ_mul hS hζ hLH fun i j => B_H hD hp (hW i j), hLW]
      exact Matrix.ext fun _ _ => evZ_zero hS hζ
    rw [matrix_map_evZ_mul hS hζ hLH fun i j => (hO i j).1, ev_addM hS hζ h1 (matrix_mul_apply_mem hT hEH), h2, zero_add,
      matrix_map_evZ_mul hS hζ hT hEH]
    refine Matrix.mulVec_injective (funext fun y => ?_)
    obtain ⟨z, hz⟩ := hTE ζ hζ y
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_mulVec, h3, Matrix.zero_mulVec,
      Matrix.zero_mulVec]

theorem exists_chi_smul_sub_eq_mulVec_add_mulVec {K : Type} [Field K] {g sg χ : K} (h0 : g ≠ 0) (h1 : sg ≠ 0) {E Y b : Matrix (Fin R) (Fin m) K}
    {W : Matrix (Fin R) (Fin q) K} {La : Matrix (Fin m) (Fin R) K} {La' : Matrix (Fin q) (Fin R) K}
    {cc : Matrix (Fin m) (Fin m) K} {Q : Matrix (Fin R) (Fin R) K} (hQ : g • (1 : Matrix _ _ K) = Q + E * La + W * La')
    (h : g • χ • (Q * Y) = sg • (b * cc)) (y : Fin m → K) : ∃ z z', χ • Y.mulVec (sg⁻¹ • y) -
      (g⁻¹ • b).mulVec ((g⁻¹ • cc).mulVec y) = E.mulVec z + W.mulVec z' := by
  refine ⟨((g⁻¹ * χ * sg⁻¹) • (La * Y)).mulVec y, ((g⁻¹ * χ * sg⁻¹) • (La' * Y)).mulVec y, ?_⟩
  rw [Matrix.mulVec_smul, ← Matrix.smul_mulVec, ← Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, ← Matrix.add_mulVec]
  congr 1
  have h2 := congrArg (· * Y) hQ
  have h3 : b * cc = (sg⁻¹ * g * χ) • (Q * Y) := by rw [mul_smul, mul_smul, h, inv_smul_smul₀ h1]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_smul] at h2 ⊢
  have h4 : Q * Y = g • Y - E * (La * Y) - W * (La' * Y) := by rw [h2]; abel
  rw [h3, h4]
  match_scalars <;> field_simp <;> ring

theorem map_evZ_smul_one₂ (hS : TorsionTranslationRingHom p) {h : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (g : padicComplexPowerSeries p h) :
    (g • (1 : Matrix (Fin n) (Fin n) (padicComplexPowerSeries p h))).map (evZ p ζ) = evZ p ζ g • (1 : Matrix (Fin n) (Fin n) ℂ_[p]) := by
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    apply_ite (evZ p ζ), evZ_zero hS hζ]

theorem general_torsionPoint_values (hS : TorsionTranslationRingHom p) (hp : 3 ≤ p) {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
    (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (E : Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (W : Matrix (Fin R) (Fin q) (padicComplexPowerSeries p (d + 1 + e))) (La : Matrix (Fin m) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (g : padicComplexPowerSeries p (d + 1 + e)) (cc : padicInertiaSubgroup p → Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (hE : ∀ i j, E i j ∈ polydiscFunctionSubring p _) (hW : ∀ i j, W i j ∈ polydiscFunctionSubring p _) (hLa : ∀ i j, La i j ∈ polydiscFunctionSubring p _) (hg : g ∈ polydiscFunctionSubring p _)
    (hc : ∀ σ i j, cc σ i j ∈ polydiscFunctionSubring p _) (h1 : La * E = g • (1 : Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))) (h2 : La * W = 0)
    (h3 : ∀ σ ∈ H, ∃ dd : Matrix (Fin q) (Fin m) (padicComplexPowerSeries p (d + 1 + e)), (∀ i j, dd i j ∈ polydiscFunctionSubring p _) ∧
      g • (cocycleOverPadicComplex p U σ * E.map (inertiaActionPowerSeriesHom act σ)) = E * cc σ + W * dd)
    {ζ : Fin (d + 1 + e) → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (h0 : evZ p ζ g ≠ 0) {dd : Fin R → ℂ_[p]}
    (hJ : ∃ Hz n π w dl y, TorsionPointFibre.IsFibreCoordinates (n := n) p act U ζ (T.map (evZ p ζ)) dd
      (LinearMap.range (W.map (evZ p ζ)).mulVecLin) Hz π w dl y)
    (hd : ∀ y, (E.map (evZ p ζ)).mulVec y ⬝ᵥ dd = 0)
    (hTW : T.map (evZ p ζ) * W.map (evZ p ζ) = W.map (evZ p ζ))
    (hTE : ∀ y, ∃ z, (T.map (evZ p ζ)).mulVec ((E.map (evZ p ζ)).mulVec y) = (W.map (evZ p ζ)).mulVec z) :
    ∃ H' : Subgroup (padicInertiaSubgroup p), H' ≤ H ∧ (∀ σ ∈ H', ∀ f ∈ polydiscFunctionSubring p _, evZ p ζ (inertiaActionPowerSeriesHom act σ f) = σ • evZ p ζ f) ∧
      (∀ σ ∈ H', ∀ (M : Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e))), (∀ i j, M i j ∈ polydiscFunctionSubring p _) →
        ∀ y, fib p U ζ σ ((M.map (evZ p ζ)).mulVec y) =
          ((cocycleOverPadicComplex p U σ * M.map (inertiaActionPowerSeriesHom act σ)).map (evZ p ζ)).mulVec fun j => σ • y j) ∧
      (∀ b : Matrix (Fin R) (Fin m) ℂ_[p], (∀ σ ∈ H', ∀ y, ∃ z z', chi p (σ : padicAbsGaloisGroup p) • fib p U ζ σ (b.mulVec y) -
        b.mulVec (((evZ p ζ g)⁻¹ • (cc σ).map (evZ p ζ)).mulVec fun j => σ • y j) =
          (E.map (evZ p ζ)).mulVec z + (W.map (evZ p ζ)).mulVec z') →
        ∀ y, ∃ z z', b.mulVec y = (E.map (evZ p ζ)).mulVec z + (W.map (evZ p ζ)).mulVec z') ∧
      ∀ Ω : Matrix (Fin m) (Fin m) ℂ_[p], (∀ σ ∈ H', chi p (σ : padicAbsGaloisGroup p) ^ 2 •
        (((evZ p ζ g)⁻¹ • (cc σ).map (evZ p ζ)) * Ω.map fun a => σ • a) =
          Ω * ((evZ p ζ g)⁻¹ • (cc σ).map (evZ p ζ))) → Ω = 0 := by
  obtain ⟨Hz, n, π, w, dl, y0, hJ⟩ := hJ
  have k1 := hJ.1
  have k3 : ∀ σ ∈ Hz, ∀ f ∈ polydiscFunctionSubring p _, evZ p ζ (inertiaActionPowerSeriesHom act σ f) = σ • evZ p ζ f := fun σ hσ f hf => by
    rw [← actA_eq_inertiaActionPowerSeriesHom]; exact hJ.2.2.1 σ hσ f hf
  have hUH : ∀ σ i j, cocycleOverPadicComplex p U σ i j ∈ polydiscFunctionSubring p _ := fun _ _ _ => (hS _).1 _
  have k5 : ∀ σ ∈ H ⊓ Hz, ∀ {n : ℕ} (M : Matrix (Fin R) (Fin n) (padicComplexPowerSeries p (d + 1 + e))), (∀ i j, M i j ∈ polydiscFunctionSubring p _) →
      ∀ y, fib p U ζ σ ((M.map (evZ p ζ)).mulVec y) =
        ((cocycleOverPadicComplex p U σ * M.map (inertiaActionPowerSeriesHom act σ)).map (evZ p ζ)).mulVec fun j => σ • y j := by
    intro σ hσ n M hM y
    rw [matrix_map_evZ_mul hS hζ (hUH σ) (B := M.map (inertiaActionPowerSeriesHom act σ)) (fun i j => inertiaAction_mem_polydiscFunctionSubring hS σ (hM i j)),
      ← Matrix.mulVec_mulVec, fib]
    congr 1
    funext r
    refine (RingHom.map_mulVec (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) _ y r).trans ?_
    congr 1
    exact Matrix.ext fun i j => (k3 σ hσ.2 _ (hM i j)).symm
  refine ⟨H ⊓ Hz, inf_le_left, fun σ hσ => k3 σ hσ.2, fun σ hσ M => k5 σ hσ M,
    torsionPoint_fibre_mod_weight_one hp _ _ hJ _ (hH.inter k1) inf_le_right (La.map (evZ p ζ)) _ h0 (fun σ => (evZ p ζ g)⁻¹ • (cc σ).map (evZ p ζ))
      (by rw [← matrix_map_evZ_mul hS hζ hLa hE, h1, map_evZ_smul_one₂ hS hζ]) ?_ hTW hd hTE fun σ hσ y => ?_⟩
  · rw [← matrix_map_evZ_mul hS hζ hLa hW, h2]
    exact Matrix.ext fun _ _ => evZ_zero hS hζ
  · obtain ⟨dd, hd, h5⟩ := h3 σ hσ.1
    have h6 : (g • (cocycleOverPadicComplex p U σ * E.map (inertiaActionPowerSeriesHom act σ))).map (evZ p ζ) = (E * cc σ + W * dd).map (evZ p ζ) := by
      rw [h5]
    rw [ev_smulM hS hζ hg (matrix_mul_apply_mem (hUH σ) (N := E.map (inertiaActionPowerSeriesHom act σ)) fun i j => inertiaAction_mem_polydiscFunctionSubring hS σ (hE i j)),
      ev_addM hS hζ (matrix_mul_apply_mem hE (hc σ)) (matrix_mul_apply_mem hW hd), matrix_map_evZ_mul hS hζ hE (hc σ), matrix_map_evZ_mul hS hζ hW hd] at h6
    refine ⟨((evZ p ζ g)⁻¹ • dd.map (evZ p ζ)).mulVec fun j => σ • y j, ?_⟩
    rw [k5 σ hσ E hE, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, Matrix.mul_smul,
      Matrix.mul_smul, ← smul_add, ← h6, inv_smul_smul₀ h0]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
