import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.CuspCocycles
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries Matrix
open AbsoluteGrothendieck.L0 (form chi toV shift)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint ConvergesOnOpenPolydisc₂)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem logForm_eq_sum_add_sum {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up t u) (x : Fin (d + 1 + e) → ℂ_[p]) :
    OpenSubgroupModule.lg p x = ∑ j, C (∑ i, x i * c j (Pi.single i 1)) * t j + ∑ l, C (∑ i, x i * up l (Pi.single i 1)) * u l := by
  have h : ∀ i, logOneAddX₂ p i = _ := hL
  simp only [OpenSubgroupModule.lg, h, mul_add, Finset.sum_add_distrib, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  congr 1 <;> exact Finset.sum_comm

theorem eq_zero_of_logForm_eq_zero {h : ℕ} {x : Fin h → ℂ_[p]} (hx : OpenSubgroupModule.lg p x = 0) : x = 0 := by
  funext j
  have h1 := OpenSubgroupModule.Sec.sc_ex_lin x j
  have h2 := OpenSubgroupModule.Sec.sc_ex_lin (0 : Fin h → ℂ_[p]) j
  have h3 : OpenSubgroupModule.lg p (0 : Fin h → ℂ_[p]) = 0 := by simp [OpenSubgroupModule.lg]
  rw [hx] at h1
  rw [h3] at h2
  exact h1.symm.trans h2

theorem eucl_lam_N {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up t u) {lam : Fin (d + 1 + e) → ℂ_[p]} (h0 : Lam p c up lam)
    {N : Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℂ_[p]}
    (h1 : ∀ j, N.mulVec (fun i => c j (Pi.single i 1)) = fun i => c j (Pi.single i 1))
    (h2 : ∀ l, N.mulVec (fun i => up l (Pi.single i 1)) = 0) : Matrix.vecMul lam N = 0 := by
  have h3 : ∀ v : Fin (d + 1 + e) → ℂ_[p], ∑ i, Matrix.vecMul lam N i * v i = ∑ i, lam i * N.mulVec v i :=
    fun v => (Matrix.dotProduct_mulVec lam N v).symm
  refine eq_zero_of_logForm_eq_zero ?_
  rw [logForm_eq_sum_add_sum hL]
  simp only [h3, h1, h2, h0.1]
  simp

theorem eucl_mat {act : OpenInertiaAction p (d + 1 + e)} (hT : openActionHodgeTateData p d e act c up) (σ : padicInertiaSubgroup p)
    (φ : padicRationalSpace p (d + 1 + e) →+ ℂ_[p]) (hφ : Continuous φ) (i : Fin (d + 1 + e)) :
    ∑ j, (rankOneBaseCp p).ι (openActionMatrixEntry p act σ i j) * φ (Pi.single j 1) = φ (act σ (Pi.single i 1)) := by
  have h1 : act σ (Pi.single i 1) = toV p (openActionMatrixEntry p act σ i) := by
    funext j
    have h2 : ‖act σ (Pi.single i 1) j‖ ≤ 1 := hT.1 σ _ (fun k => by
      by_cases hk : k = i <;> simp [hk]) j
    simp [toV, openActionMatrixEntry, h2]
  rw [h1, W71.Ex.apply_toV_eq_form φ hφ, W71.Ch.rankOneBaseCp_iota_eq_zc]
  rfl

theorem eucl_lam_fix {act : OpenInertiaAction p (d + 1 + e)} (hT : openActionHodgeTateData p d e act c up)
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up t u) {lam : Fin (d + 1 + e) → ℂ_[p]}
    (h0 : ∀ j, ∑ i, lam i * c j (Pi.single i 1) = 0) {σ : padicInertiaSubgroup p} (hσ : σ ∈ act.G)
    (h1 : ∀ l, σ • (∑ i, lam i * up l (Pi.single i 1)) = ∑ i, lam i * up l (Pi.single i 1)) :
    semilinearSeriesAction₂ p act σ (OpenSubgroupModule.lg p lam) = OpenSubgroupModule.lg p lam := by
  have h3 : ∀ φ : padicRationalSpace p (d + 1 + e) →+ ℂ_[p], Continuous φ →
      ∑ j, Matrix.vecMul (fun i => σ • lam i) (OpenSubgroupModule.Sen.latticeMapMatrix (openActionMatrixEntry p act σ)) j * φ (Pi.single j 1) =
        ∑ i, σ • lam i * φ (act σ (Pi.single i 1)) := fun φ hφ => by
    simp only [← eucl_mat hT σ φ hφ]
    exact (Matrix.dotProduct_mulVec _ (OpenSubgroupModule.Sen.latticeMapMatrix (openActionMatrixEntry p act σ)) fun j => φ (Pi.single j 1)).symm
  have h4 : ∀ v : Fin (d + 1 + e) → ℂ_[p], σ • (∑ i, lam i * v i) = ∑ i, σ • lam i * σ • v i := fun v => by
    have h5 := map_sum (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (σ : padicAbsGaloisGroup p)) (fun i => lam i * v i)
      Finset.univ
    simp only [map_mul] at h5
    exact h5
  rw [OpenSubgroupModule.Sec.act_logForm, logForm_eq_sum_add_sum hL, logForm_eq_sum_add_sum hL lam]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h6 := h4 fun i => c j (Pi.single i 1)
    rw [h0, show σ • (0 : ℂ_[p]) = 0 from smul_zero (σ : padicAbsGaloisGroup p)] at h6
    rw [h3 _ (hT.2.2.1 j), h0]
    simp only [hT.2.2.2.2.2.1 σ hσ, mul_left_comm _ ((rankOneBaseCp p).ι _), ← Finset.mul_sum, ← h6, mul_zero]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [h3 _ (hT.2.2.2.1 l), ← h1 l, h4]
    simp only [hT.2.2.2.2.2.2.1 σ hσ]

theorem vanishesToOrderModuloSpan_range {h R f : ℕ} {S : Set (Fin R → padicIntMvPowerSeries p h)} {ρ : Fin f → Fin R → padicIntMvPowerSeries p h}
    (hS : ∀ m ∈ S, ∃ a : Fin f → padicIntMvPowerSeries p h, ∑ k, a k • ρ k = m) {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) {k : ℕ}
    {u : Fin R → padicComplexPowerSeries p h} (hu : VanishesToOrderModuloSpan p S ζ k u) : VanishesToOrderModuloSpan p (Set.range ρ) ζ k u := by
  obtain ⟨hH, -, -, -, -, hs⟩ := TransportRankOne.torsionTranslationRingHom_main p h
  obtain ⟨-, hs1, hs2, -⟩ := hs ζ hζ
  let j : padicIntMvPowerSeries p h →+* padicComplexPowerSeries p h :=
    { toFun := fun g => shift p ζ (iA p g)
      map_one' := by simpa [iA] using hs2 1
      map_zero' := by simpa [iA] using hs2 0
      map_mul' := fun a b => by rw [← (hs1 _ _ (hH a) (hH b)).2, iA, map_mul]; rfl
      map_add' := fun a b => by rw [← (hs1 _ _ (hH a) (hH b)).1, iA, map_add]; rfl }
  obtain ⟨n, g, m, hm, hj⟩ := hu
  choose a ha using fun i => hS _ (hm i)
  refine ⟨f, fun q => ∑ i, g i * j (a i q), ρ, fun q => ⟨q, rfl⟩, fun r I hI => ?_⟩
  rw [← hj r I hI]
  congr 2
  have h1 : ∀ i, vectorAtPoint p ζ (m i) r = ∑ q, j (a i q) * vectorAtPoint p ζ (ρ q) r := fun i => by
    show j (m i r) = ∑ q, j (a i q) * j (ρ q r)
    simp [← ha i]
  simp only [h1, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
