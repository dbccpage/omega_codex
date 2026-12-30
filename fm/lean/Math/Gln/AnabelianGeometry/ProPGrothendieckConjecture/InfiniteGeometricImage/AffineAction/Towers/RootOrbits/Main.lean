import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootOrbits.FiniteOrbits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootOrbits.InverseRoots

namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.U ProPGrothendieck.SO.C ProPGrothendieck.SO.F
open MulAut (conj)
theorem am_rlC_of_FR_TX (fr : AffineActionFrame) (tx : RootTowerProperties) : ForallTowerHomologyModules fun _ _ _ X O _ _ _ t u _ => rlC X O t u := by
  intro p _ Y τ s q u₀ h1 h2 h3 h4 k bk O σ Γ u π dp nn md
  obtain ⟨tw, -⟩ := tx p Y τ s q u₀ h1 h2 h3 h4 k bk
  obtain ⟨-, hm, vu, -⟩ := fr p Y τ s q u₀ h1 h2 h3 h4
  exact ⟨tw, dp.1, h3, hm, vu, h1.2.2.2.2, md.1, md.2.1, md.2.2.1, fun U o y => mem_saturated_image_iff_log_kernel_forms_vanish h1 h2 h3 h4 o⟩
theorem finiteRootOrbits_of_rootTower (fr : AffineActionFrame) (ro : RootsMapOntoRoots) (tx : RootTowerProperties) (r2 : R2) : FiniteRootOrbitsStatement := by
  intro p _ Y τ s q u₀ h1 h2 h3 h4 k bk O σ Γ u π dp nn md
  have h : rlC (ImageRootWeightZeroSubgroup (τ (.ofAdd 1)) s) O (τ (.ofAdd 1)) u := am_rlC_of_FR_TX fr tx p Y τ s q u₀ h1 h2 h3 h4 k bk O σ Γ u π dp nn md
  obtain ⟨r, a, ha, cov⟩ := h.fm ro r2
  exact ⟨r, a, Rs_of_orbit_cover h ro a cov, ha, cov⟩
theorem rootOrbit_join (fr : AffineActionFrame) (tx : RootTowerProperties) (rf : FiniteRootOrbitsStatement) (rs : RootsMovedToRoots) : RootOrbitsPermuted := by
  intro p _ Y τ s q u₀ h1 h2 h3 h4 k bk O σ Γ u π dp nn md
  have h : rlC (ImageRootWeightZeroSubgroup (τ (.ofAdd 1)) s) O (τ (.ofAdd 1)) u := am_rlC_of_FR_TX fr tx p Y τ s q u₀ h1 h2 h3 h4 k bk O σ Γ u π dp nn md
  obtain ⟨r, a, r1, r2, r3⟩ := rf p Y τ s q u₀ h1 h2 h3 h4 k bk O σ Γ u π dp nn md
  obtain ⟨s1, s2⟩ := rs p Y τ s q u₀ h1 h2 h3 h4 k bk O σ Γ u π dp nn md
  refine ⟨r, a, r1, fun j => ?_⟩
  obtain ⟨a', ra, sa⟩ := s1 _ (r2 j)
  obtain ⟨j', y, yO, e⟩ := r3 a' ra
  obtain ⟨-, kb, -, -, hm, -, hc, I, -, hI⟩ := md
  have yh : y * (u y)⁻¹ ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (.ofAdd 1)) s) O := by simpa using inv_mem ((kb.2 y).2 yO)
  have cj : y * (a j' : Y.Q) * y⁻¹ ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (.ofAdd 1)) s) O := Subgroup.mem_iInf.2 fun i => ((h.cj i yO).2 _).2 (Hs_le_Vn i (a j').2)
  have aO : (a j' : Y.Q) ∈ O := t0_le 0 (Hs_le_Vn 0 (a j').2)
  have eb : y * (a j' : Y.Q) * (u y)⁻¹ = y * (a j' : Y.Q) * y⁻¹ * (y * (u y)⁻¹) := by group
  have e1 : Γ.st ⟨y, yO⟩ (π (a j')) = π (y * a j' * (u y)⁻¹) := by
    rw [FloorPairingModule.st, eb, hm.2 _ cj _ yh, hc ⟨y, yO⟩]
    exact congrArg (· + _) ((hI ⟨a j', aO⟩ (a j').2).2.2 ⟨y, yO⟩).1
  have e2 := s2 a' ra.1 _ (eb ▸ mul_mem cj yh) e
  refine ⟨j', ⟨y, yO⟩, ?_⟩
  rw [FloorPairingModule.PowerKillsAffineDifference] at sa ⊢
  rw [e1, show Γ.S (π (a j)) + Γ.η - Γ.q • π (y * a j' * (u y)⁻¹) = Γ.S (π (a j)) + Γ.η - Γ.q • π a' + (Γ.q : ℤ_[p]) • (π a' - π (y * a j' * (u y)⁻¹)) by
    simp only [Units.smul_def, smul_sub]
    abel, map_add, sa, map_smul, e2, smul_zero, add_zero]
theorem rootOrbitsPermuted_of_rootTower (fr : AffineActionFrame) (ro : RootsMapOntoRoots) (tx : RootTowerProperties) (r2 : R2) : RootOrbitsPermuted := rootOrbit_join fr tx (finiteRootOrbits_of_rootTower fr ro tx r2) (rootsMovedToRoots_of_rootTower tx)
end ProPGrothendieck.SO.A.B
