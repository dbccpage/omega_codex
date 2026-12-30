import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.AssociativityTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.FoxMatrixSurjective

namespace AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def padicIntAlgebraCp : Algebra ℤ_[p] ℂ_[p] := ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).toAlgebra

theorem isCoef_padicComplex : @ProPSurfaceGroupDuality.IsCoef p _ ℂ_[p] _ (padicIntAlgebraCp p) _ := by
  letI := padicIntAlgebraCp p
  exact @(ProPSurfaceGroupDuality.coefficientProperties_holds p).1 ℂ_[p] _ _ _ (IsScalarTower.of_algebraMap_eq fun _ => rfl) _ _

section
variable {p} {F : Type} [Group F] [TopologicalSpace F]

theorem pres_of_sys {W : Subgroup F} {g : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} (hS : Sys p W g s) : ProPSurfaceGroupDuality.Pres p s := by
  obtain ⟨-, hrel, hU⟩ := hS
  refine ⟨?_, fun P _ _ hPg σ hσ => ?_⟩
  · unfold ProPSurfaceGroupDuality.surfaceRelator₄
    simp only [List.ofFn_zero, List.prod_nil, mul_one]
    exact hrel
  · obtain ⟨t, ht, hu⟩ := hU P hPg (fun i => σ (ProPSurfaceGroupDuality.ga i)) (fun i => σ (ProPSurfaceGroupDuality.gb i))
      (by unfold ProPSurfaceGroupDuality.surfaceRelator₄ at hσ; simpa using hσ)
    refine ⟨t, ⟨ht.1, ?_⟩, fun t' ht' => hu t' ⟨ht'.1, fun i => ht'.2 (ProPSurfaceGroupDuality.ga i), fun i => ht'.2 (ProPSurfaceGroupDuality.gb i)⟩⟩
    rintro (i | i | c)
    · exact ht.2.1 i
    · exact ht.2.2 i
    · exact c.elim0

theorem proP_of_isOpen_subgroup₂ [IsTopologicalGroup F] [CompactSpace F] (hP : AbsoluteGrothendieck.SecondMomentDistributions.ProP p F) {W : Subgroup F}
    (hW : IsOpen (W : Set F)) : AbsoluteGrothendieck.SecondMomentDistributions.ProP p W :=
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hW

theorem continuous_groupRing_character {W : Subgroup F} {h : ℕ} {ab : F → Fin h → ℤ_[p]} {ψ : W →* (padicIntMvPowerSeries p h)ˣ}
    (hC : Chr p W ab ψ) : Continuous fun v : W => (ψ v : padicIntMvPowerSeries p h) := by
  have e : (fun v : W => (ψ v : padicIntMvPowerSeries p h)) = fun v : W => th p (ab (v : F)) := funext hC.2.2
  rw [e]
  exact AbsoluteGrothendieck.W71.Du.continuous_of_isLocallyConstant_mk_pow fun k => AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus.isLocallyConstant_mk_binomialMonomial hC.1 k

theorem continuous_character_at_torsion_point {W : Subgroup F} {h : ℕ} {ab : F → Fin h → ℤ_[p]} {ψ : W →* (padicIntMvPowerSeries p h)ˣ}
    (hC : Chr p W ab ψ) {n : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : ∀ i, ζ i ^ p ^ n = 1)
    (χ : W →* ℂ_[p]ˣ) (hχ : ∀ v, (χ v : ℂ_[p]) = ev p ζ (ψ v)) : Continuous fun v : W => (χ v : ℂ_[p]) := by
  have e : (fun v : W => (χ v : ℂ_[p])) = fun v : W => ev p ζ (ψ v) := funext hχ
  rw [e, ← continuousOn_univ]
  refine ((AbsoluteGrothendieck.DeterminantFactorization.w64_EV p h).2.2 n ζ hζ).2.2.2.2.2 W Set.univ (fun v => (ψ v : padicIntMvPowerSeries p h)) fun I => ?_
  exact ((MvPowerSeries.WithPiTopology.continuous_coeff ℤ_[p] I).comp (continuous_groupRing_character hC)).continuousOn
end

section
variable {p} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem dotProduct_rho_eq_fox {W : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
    {ψ : W →* (padicIntMvPowerSeries p h)ˣ} (N : Subgroup F) (hS : Sys p W g s) {n : ℕ} {ζ : Fin h → ℂ_[p]}
    (hζ : ∀ i, ζ i ^ p ^ n = 1) (χ : W →* ℂ_[p]ˣ) (hχ : ∀ v, (χ v : ℂ_[p]) = ev p ζ (ψ v))
    (x : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → ℂ_[p]) :
    x ⬝ᵥ (al p s ab ψ N).ρz ζ = ProPSurfaceGroupDuality.foxRelatorValue (χ ∘ s) (fun t => x (eG g t)) := by
  obtain ⟨E, hE, -, -⟩ := ((AbsoluteGrothendieck.DeterminantFactorization.w64_EV p h).2.2 n ζ hζ).1
  have hP := pres_of_sys hS
  have hrelψ : ProPSurfaceGroupDuality.surfaceRelator₄ (ψ ∘ s) = 1 := by rw [AbsoluteGrothendieck.W71.Du.map_relG, hP.1, map_one]
  have hrelχ : ProPSurfaceGroupDuality.surfaceRelator₄ (χ ∘ s) = 1 := by rw [AbsoluteGrothendieck.W71.Du.map_relG, hP.1, map_one]
  have hb := (ProPSurfaceGroupDuality.leafBaseOverGaussField_holds.1 (padicIntMvPowerSeries p h) ℂ_[p] E g 0 (ψ ∘ s) (χ ∘ s) hrelψ
    (fun t => by simp only [Function.comp_apply, hE, hχ])).1
  rw [(ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ ℂ_[p] g 0 (χ ∘ s) hrelχ).1, hb]
  simp only [dotProduct, Function.comp_apply, hE]
  rw [← (eG g).symm.sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Equiv.apply_symm_apply]
  rfl

theorem dotProduct_rho_eq_zero_iff_exists_isCoc {W : Subgroup F} (hWo : IsOpen (W : Set F)) (hPW : AbsoluteGrothendieck.SecondMomentDistributions.ProP p W) {g h : ℕ}
    {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]} {ψ : W →* (padicIntMvPowerSeries p h)ˣ} (N : Subgroup F)
    (hS : Sys p W g s) (hC : Chr p W ab ψ) {n : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : ∀ i, ζ i ^ p ^ n = 1)
    (χ : W →* ℂ_[p]ˣ) (hχ : ∀ v, (χ v : ℂ_[p]) = ev p ζ (ψ v)) (x : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → ℂ_[p]) :
    x ⬝ᵥ (al p s ab ψ N).ρz ζ = 0 ↔ ∃ φ : W → ℂ_[p], ProPSurfaceGroupDuality.IsCoc χ φ ∧ x = fun r => φ (s ((eG g).symm r)) := by
  letI := padicIntAlgebraCp p
  haveI : CompactSpace W := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hWo).isCompact
  obtain ⟨hL1, hL2⟩ := ProPSurfaceGroupDuality.cuspGroupConditionsImply_holds p W g 0 s hPW (pres_of_sys hS) ℂ_[p] (isCoef_padicComplex p) χ
    (continuous_character_at_torsion_point hC hζ χ hχ)
  rw [dotProduct_rho_eq_fox N hS hζ χ hχ x]
  constructor
  · intro hx
    obtain ⟨φ, ⟨hφ, hφs⟩, -⟩ := hL2 _ hx
    refine ⟨φ, hφ, funext fun r => ?_⟩
    have := congrFun hφs ((eG g).symm r)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    exact this.symm
  · rintro ⟨φ, hφ, rfl⟩
    have e : (fun t => φ (s ((eG g).symm (eG g t)))) = φ ∘ s := by
      funext t; simp only [Equiv.symm_apply_apply, Function.comp_apply]
    rw [e]
    exact hL1 φ hφ

theorem isCoc_eq_of_eq_on_generators₂ {W : Subgroup F} (hWo : IsOpen (W : Set F)) (hPW : AbsoluteGrothendieck.SecondMomentDistributions.ProP p W) {g h : ℕ}
    {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]} {ψ : W →* (padicIntMvPowerSeries p h)ˣ}
    (hS : Sys p W g s) (hC : Chr p W ab ψ) {n : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : ∀ i, ζ i ^ p ^ n = 1)
    (χ : W →* ℂ_[p]ˣ) (hχ : ∀ v, (χ v : ℂ_[p]) = ev p ζ (ψ v)) {φ φ' : W → ℂ_[p]}
    (hφ : ProPSurfaceGroupDuality.IsCoc χ φ) (hφ' : ProPSurfaceGroupDuality.IsCoc χ φ') (he : ∀ j, φ (s j) = φ' (s j)) : φ = φ' := by
  letI := padicIntAlgebraCp p
  haveI : CompactSpace W := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hWo).isCompact
  obtain ⟨hL1, hL2⟩ := ProPSurfaceGroupDuality.cuspGroupConditionsImply_holds p W g 0 s hPW (pres_of_sys hS) ℂ_[p] (isCoef_padicComplex p) χ
    (continuous_character_at_torsion_point hC hζ χ hχ)
  obtain ⟨φ0, -, hu⟩ := hL2 (φ ∘ s) (hL1 φ hφ)
  have e1 := hu φ ⟨hφ, rfl⟩
  have e2 := hu φ' ⟨hφ', funext fun j => (he j).symm⟩
  exact e1.trans e2.symm
end
end
end AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
