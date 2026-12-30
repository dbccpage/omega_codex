import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointWeights.RowsAsCrossedHoms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.LevelCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.LinearPartSubgroup

namespace AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor lin)
open scoped MvPowerSeries.WithPiTopology
noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

def chainValueRows {W : Subgroup F} {g h : ℕ} (s : ProPSurfaceGroupDuality.Gen g 0 → W) (χ : W →* ℂ_[p]ˣ) (ζ : Fin h → ℂ_[p]) (y : W)
    (k : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h) :
    Submodule ℂ_[p] (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → ℂ_[p]) where
  carrier := {x | ∃ φ : W → ℂ_[p], ProPSurfaceGroupDuality.IsCoc χ φ ∧ x = (fun r => φ (s ((eG g).symm r))) ∧
    φ y = ∑ r, x r * ev p ζ (k r)}
  add_mem' := by
    rintro x x' ⟨φ, hφ, rfl, hy⟩ ⟨φ', hφ', rfl, hy'⟩
    refine ⟨φ + φ', ⟨hφ.1.add hφ'.1, fun v w => ?_⟩, rfl, ?_⟩
    · simp only [Pi.add_apply, hφ.2 v w, hφ'.2 v w]; ring
    · simp only [Pi.add_apply, hy, hy', add_mul, Finset.sum_add_distrib]
  zero_mem' := ⟨0, ⟨continuous_const, fun v w => by simp⟩, rfl, by simp⟩
  smul_mem' := by
    rintro c x ⟨φ, hφ, rfl, hy⟩
    refine ⟨c • φ, ⟨continuous_const.mul hφ.1, fun v w => ?_⟩, rfl, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hφ.2 v w]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, hy, Finset.mul_sum, mul_assoc]

theorem isCoc_ev_of_isCoc {W : Subgroup F} {h : ℕ} {ψ : W →* (padicIntMvPowerSeries p h)ˣ} {n : ℕ} {ζ : Fin h → ℂ_[p]}
    (hζ : ∀ i, ζ i ^ p ^ n = 1) (χ : W →* ℂ_[p]ˣ) (hχ : ∀ v, (χ v : ℂ_[p]) = ev p ζ (ψ v))
    {φ : W → padicIntMvPowerSeries p h} (hφ : ProPSurfaceGroupDuality.IsCoc ψ φ) : ProPSurfaceGroupDuality.IsCoc χ (fun v => ev p ζ (φ v)) := by
  obtain ⟨E, hE, -, -⟩ := ((AbsoluteGrothendieck.DeterminantFactorization.w64_EV p h).2.2 n ζ hζ).1
  refine ⟨?_, fun v w => ?_⟩
  · rw [← continuousOn_univ]
    exact ((AbsoluteGrothendieck.DeterminantFactorization.w64_EV p h).2.2 n ζ hζ).2.2.2.2.2 W Set.univ φ fun I =>
      ((MvPowerSeries.WithPiTopology.continuous_coeff ℤ_[p] I).comp hφ.1).continuousOn
  · simp only [← hE, hφ.2 v w, map_add, map_mul, hχ]

theorem exists_isCoc_of_dotProduct_rho_eq_zero {W : Subgroup F} [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (hWo : IsOpen (W : Set F)) (hPW : AbsoluteGrothendieck.SecondMomentDistributions.ProP p W) {g h : ℕ}
    {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]} {ψ : W →* (padicIntMvPowerSeries p h)ˣ}
    (hS : Sys p W g s) (hC : Chr p W ab ψ) (a : ProPSurfaceGroupDuality.Gen g 0 → padicIntMvPowerSeries p h)
    (ha : a ⬝ᵥ ProPSurfaceGroupDuality.rho (ψ ∘ s) = 0) : ∃ φ : W → padicIntMvPowerSeries p h, ProPSurfaceGroupDuality.IsCoc ψ φ ∧ φ ∘ s = a := by
  haveI : CompactSpace W := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hWo).isCompact
  have hP := pres_of_sys hS
  obtain ⟨-, hL2⟩ := ProPSurfaceGroupDuality.cuspGroupConditionsImply_holds p W g 0 s hPW hP (padicIntMvPowerSeries p h) ((ProPSurfaceGroupDuality.coefficientProperties_holds p).2 h).1 ψ (continuous_groupRing_character hC)
  have hrel : ProPSurfaceGroupDuality.surfaceRelator₄ (ψ ∘ s) = 1 := by rw [AbsoluteGrothendieck.W71.Du.map_relG, hP.1, map_one]
  obtain ⟨φ, ⟨hφ, hφs⟩, -⟩ := hL2 a (by rw [(ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ (padicIntMvPowerSeries p h) g 0 (ψ ∘ s) hrel).1]; exact ha)
  exact ⟨φ, hφ, hφs⟩

theorem eval_row_mem_chainValueRows {W : Subgroup F} [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (hWo : IsOpen (W : Set F)) (hPW : AbsoluteGrothendieck.SecondMomentDistributions.ProP p W) {g h : ℕ}
    {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]} {ψ : W →* (padicIntMvPowerSeries p h)ˣ}
    (hS : Sys p W g s) (hC : Chr p W ab ψ) {n : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : ∀ i, ζ i ^ p ^ n = 1)
    (χ : W →* ℂ_[p]ˣ) (hχ : ∀ v, (χ v : ℂ_[p]) = ev p ζ (ψ v)) {y : W} {k} (hk : IsChainOf₂ p s ψ y k)
    (a : ProPSurfaceGroupDuality.Gen g 0 → padicIntMvPowerSeries p h) (ha : a ⬝ᵥ ProPSurfaceGroupDuality.rho (ψ ∘ s) = 0) :
    (fun r => ev p ζ (a ((eG g).symm r))) ∈ chainValueRows s χ ζ y k := by
  obtain ⟨E, hE, -, -⟩ := ((AbsoluteGrothendieck.DeterminantFactorization.w64_EV p h).2.2 n ζ hζ).1
  obtain ⟨φ, hφ, hφs⟩ := exists_isCoc_of_dotProduct_rho_eq_zero hWo hPW hS hC a ha
  refine ⟨fun v => ev p ζ (φ v), isCoc_ev_of_isCoc hζ χ hχ hφ, ?_, ?_⟩
  · funext r; rw [← hφs]; rfl
  · show ev p ζ (φ y) = _
    rw [hk φ hφ, ← hE, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, hE, hE, ← hφs]; rfl
end
end
end AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
