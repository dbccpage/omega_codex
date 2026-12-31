import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointWeights.ChainValueSubspace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.LinearPartSubgroup

namespace AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor lin)
open scoped MvPowerSeries.WithPiTopology
noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem one_apply_pow_prime_pow_zero {h : ℕ} : ∀ i, (1 : Fin h → ℂ_[p]) i ^ p ^ 0 = 1 := fun _ => by simp

theorem linearCoeff_add {h : ℕ} (f f' : padicIntMvPowerSeries p h) (i : Fin h) : lin p (f + f') i = lin p f i + lin p f' i := by
  simp [AbsoluteGrothendieck.DeterminantFactorization.lin]

theorem linearCoeff_finset_sum {h : ℕ} {ι : Type} (S : Finset ι) (f : ι → padicIntMvPowerSeries p h) (i : Fin h) :
    lin p (∑ j ∈ S, f j) i = ∑ j ∈ S, lin p (f j) i := by
  simp [AbsoluteGrothendieck.DeterminantFactorization.lin, map_sum]

theorem linearCoeff_mul {h : ℕ} (f f' : padicIntMvPowerSeries p h) (i : Fin h) :
    lin p (f * f') i = MvPowerSeries.constantCoeff f * lin p f' i + MvPowerSeries.constantCoeff f' * lin p f i := by
  have := congrFun ((AbsoluteGrothendieck.DeterminantFactorization.w64_GR p h).2.2.2.2.1 f f') i
  simpa using this

theorem linearCoeff_row_mem_chainValueRows {W : Subgroup F} (hWo : IsOpen (W : Set F)) (hPW : AbsoluteGrothendieck.SecondMomentDistributions.ProP p W) {g h : ℕ}
    {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]} {ψ : W →* (padicIntMvPowerSeries p h)ˣ}
    (hS : Sys p W g s) (hC : Chr p W ab ψ) (χ : W →* ℂ_[p]ˣ) (hχ : ∀ v, (χ v : ℂ_[p]) = ev p (1 : Fin h → ℂ_[p]) (ψ v))
    {y : W} {k} (hk : IsChainOf₂ p s ψ y k) (a : ProPSurfaceGroupDuality.Gen g 0 → padicIntMvPowerSeries p h) (ha : a ⬝ᵥ ProPSurfaceGroupDuality.rho (ψ ∘ s) = 0)
    (ha0 : ∀ t, MvPowerSeries.constantCoeff (a t) = 0) (i : Fin h) :
    (fun r => padicIntToComplexPadic p (lin p (a ((eG g).symm r)) i)) ∈ chainValueRows s χ 1 y k := by
  obtain ⟨φ, hφ, hφs⟩ := exists_isCoc_of_dotProduct_rho_eq_zero hWo hPW hS hC a ha
  have hev : ∀ f : padicIntMvPowerSeries p h, ev p 1 f = padicIntToComplexPadic p (MvPowerSeries.constantCoeff f) :=
    (AbsoluteGrothendieck.DeterminantFactorization.w64_EV p h).1
  have hz : ∀ w, MvPowerSeries.constantCoeff (φ w) = 0 := by
    have h0 : ProPSurfaceGroupDuality.IsCoc χ (fun _ : W => (0 : ℂ_[p])) := ⟨continuous_const, fun v w => by simp⟩
    have e := isCoc_eq_of_eq_on_generators₂ hWo hPW hS hC one_apply_pow_prime_pow_zero χ hχ (isCoc_ev_of_isCoc one_apply_pow_prime_pow_zero χ hχ hφ) h0 (fun j => by
      show ev p 1 (φ (s j)) = 0
      rw [show φ (s j) = a j from congrFun hφs j, hev, ha0]
      exact map_zero _)
    intro w
    have := congrFun e w
    simp only [hev] at this
    exact AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports.padicIntToComplexPadic_injective (this.trans (map_zero _).symm)
  have hc1 : ∀ v : W, MvPowerSeries.constantCoeff (ψ v : padicIntMvPowerSeries p h) = 1 := fun v => by
    rw [hC.2.2 v]; exact ((AbsoluteGrothendieck.DeterminantFactorization.w64_GR p h).2.2.1 _).1
  have hχ1 : ∀ v, (χ v : ℂ_[p]) = 1 := fun v => by rw [hχ, hev, hc1]; exact map_one _
  refine ⟨fun v => padicIntToComplexPadic p (lin p (φ v) i), ⟨?_, fun v w => ?_⟩, ?_, ?_⟩
  · exact (AbsoluteGrothendieck.TruncatedMagnusSeries.Top.continuous_padicIntToComplexPadic p).comp ((MvPowerSeries.WithPiTopology.continuous_coeff ℤ_[p] _).comp hφ.1)
  · simp only [hφ.2 v w, linearCoeff_add, linearCoeff_mul, hc1, hz, hχ1]
    simp [map_add]
  · funext r; rw [← hφs]; rfl
  · show padicIntToComplexPadic p (lin p (φ y) i) = _
    rw [hk φ hφ, linearCoeff_finset_sum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [linearCoeff_mul, hev, show φ (s ((eG g).symm r)) = a ((eG g).symm r) from congrFun hφs _, ha0]
    simp only [zero_mul, zero_add, padicIntToComplexPadic, map_mul]
    ring
end
end
end AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
