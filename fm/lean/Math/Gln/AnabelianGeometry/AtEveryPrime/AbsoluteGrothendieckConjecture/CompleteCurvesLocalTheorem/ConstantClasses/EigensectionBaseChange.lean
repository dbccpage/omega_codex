import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.EigensectionBaseChange
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.LineCoordinates

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Top AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem Kx_eq_span_baseChange_image_atEveryPrime (D : ConstantClassModuloVectorDataAtEveryPrime p h R) (φ : K →+* D.K) (hφ : ∀ a, ‖φ a‖ = ‖a‖) {β : (Fin h → ℤ_[p]) → K}
    {T : Matrix (Fin R) (Fin R) (PowerSeries K)} {c : Fin R → PowerSeries K} {x : K}
    (hβ : D.β = fun a => φ (β a)) (hT : D.T.map restrictYZero = T.map (PowerSeries.map φ)) (hc : D.cu0 = mapSeriesVector φ c)
    (hx : D.x = φ x) (P : Submodule K (Fin R → PowerSeries K)) (hP : ∀ v ∈ P, IsHolomorphicEigencycleModulo β T D.δ c x v) {N : ℕ}
    {xs : Fin N → K} {ws : Fin N → Fin R → PowerSeries K} (hw : ∀ j, IsHolomorphicEigencycleModulo β T D.δ c (xs j) (ws j))
    (hi : LinearIndependent (PowerSeries D.K) (fun j => wg D.cu0 (mapSeriesVector φ (ws j))))
    (hs : ∀ v : Fin R → PowerSeries D.K, dd D.β D.δ v = 0 → ∃ (a : PowerSeries D.K) (f : Fin N → PowerSeries D.K),
      a ≠ 0 ∧ wg D.cu0 (a • v - ∑ j, f j • mapSeriesVector φ (ws j)) = 0)
    (hm : ∀ j, Eqv β (xs j) x → es (x - xs j) • ws j ∈ P) :
    D.Kx = Submodule.span D.K (mapSeriesVector φ '' (P.map ((wedgeFixedVectorMap c).restrictScalars K) :
      Set (Fin (R * R) → PowerSeries K))) := by
  classical
  have key : ∀ y v, IsHolomorphicEigencycleModulo β T D.δ c y v → IsHolomorphicEigencycleModulo D.β (D.T.map restrictYZero) D.δ D.cu0 (φ y) (mapSeriesVector φ v) := fun y v hv => by
    rw [hβ, hT, hc]; exact eigL_map φ β D.δ hφ hv
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨w, hw', rfl⟩
    obtain ⟨n, hn⟩ := eventually_expConvergenceRadius_lt_of_not_eqv_atEveryPrime D.toPBAtEveryPrime (insert D.x (Finset.univ.image fun j => φ (xs j)))
    obtain ⟨κ, h1, h2⟩ := exists_eigensection_coordinates_atEveryPrime D (fun j => key _ _ (hw j)) hi hs (hn n le_rfl) (fun j => by simp)
      (Finset.mem_insert_self _ _) (fun r => hw'.1 r _ (D.r_pos n)) hw'.2.1 hw'.2.2
    rw [SetLike.mem_coe, h2]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : Eqv D.β (φ (xs j)) D.x
    · obtain ⟨a, ha⟩ := hj
      rw [← PowerSeries.smul_eq_C_mul, smul_assoc]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, hm j ⟨a, φ.injective ?_⟩, rfl⟩, ?_⟩)
      · rw [← hx, ha, hβ, map_add]
      · rw [hc, hx, wedge_baseChange, ← map_sub, ← powerSeries_map_es]
        funext q
        simp [mapSeriesVector, wedgeFixedVectorMap, wedge_smul_right]
    · rw [h1 j hj]; simp
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨mapSeriesVector φ v, hx ▸ key _ _ (hP v hv), ?_⟩
    rw [hc, wedge_baseChange]; rfl

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
