import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.MaximalIndependentFamily
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.ClassZeroCusp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.LineCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.FieldDescent

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Top AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {K : Type} [NontriviallyNormedField K] [CharZero K]

section
variable {K' : Type} [NontriviallyNormedField K'] [CharZero K'] (φ : K →+* K') (β : (Fin h → ℤ_[p]) → K)
  (δ : Fin R → Fin h → ℤ_[p])

theorem powerSeries_map_es (a : K) : PowerSeries.map φ (es a) = es (φ a) := by
  rw [es, es, ← PowerSeries.map_exp φ, PowerSeries.rescale_map]

theorem dd_baseChange (v : Fin R → PowerSeries K) :
    dd (fun a => φ (β a)) δ (mapSeriesVector φ v) = PowerSeries.map φ (dd β δ v) := by
  simp only [dd, mapSeriesVector, map_sum, map_mul, map_sub, map_one, powerSeries_map_es]

omit [CharZero K] [CharZero K'] in
theorem wedge_baseChange (c v : Fin R → PowerSeries K) : wg (mapSeriesVector φ c) (mapSeriesVector φ v) = mapSeriesVector φ (wg c v) :=
  funext fun q => (ringHom_map_wedge (PowerSeries.map φ) c v q).symm

theorem eigL_map (hφ : ∀ a, ‖φ a‖ = ‖a‖) {T : Matrix (Fin R) (Fin R) (PowerSeries K)} {c w : Fin R → PowerSeries K}
    {x : K} (hw : IsHolomorphicEigencycleModulo β T δ c x w) :
    IsHolomorphicEigencycleModulo (fun a => φ (β a)) (T.map (PowerSeries.map φ)) δ (mapSeriesVector φ c) (φ x) (mapSeriesVector φ w) := by
  refine ⟨fun r => hol_map_of_isometry φ hφ β (hw.1 r), by rw [dd_baseChange, hw.2.1, map_zero], ?_⟩
  have e : ThetaConnection (T.map (PowerSeries.map φ)) (mapSeriesVector φ w) -
      (1 + PowerSeries.C (φ x) * PowerSeries.X : PowerSeries K') • mapSeriesVector φ w =
      mapSeriesVector φ (ThetaConnection T w - (1 + PowerSeries.C x * PowerSeries.X : PowerSeries K) • w) := by
    funext i
    simp only [ThetaConnection, mapSeriesVector, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_add, map_mul, map_one,
      PowerSeries.map_X, PowerSeries.map_C, powerSeries_map_derivative₄, mulVec, dotProduct, map_sum, Matrix.map_apply]
  rw [e, wedge_baseChange, hw.2.2]
  funext q
  exact map_zero _

theorem exists_wedge_relation_baseChange (c : Fin R → PowerSeries K') {ws : Fin R → Fin R → PowerSeries K} {i0 : Fin R}
    {A : Matrix (Fin R) (Fin R) (PowerSeries K)}
    (hA : (PowerSeries.X : PowerSeries K) • (1 : Matrix (Fin R) (Fin R) (PowerSeries K)) = (Matrix.of ws)ᵀ * A)
    (h0 : dd β δ (ws i0) = PowerSeries.X) (h1 : ∀ i, i ≠ i0 → dd β δ (ws i) = 0) :
    ∃ (N : ℕ) (e : Fin N → Fin R), (∀ j, e j ≠ i0) ∧
      LinearIndependent (PowerSeries K') (fun j => wg c (mapSeriesVector φ (ws (e j)))) ∧
      ∀ v : Fin R → PowerSeries K', dd (fun a => φ (β a)) δ v = 0 →
        ∃ (a : PowerSeries K') (f : Fin N → PowerSeries K'), a ≠ 0 ∧
          wg c (a • v - ∑ j, f j • mapSeriesVector φ (ws (e j))) = 0 := by
  obtain ⟨N, e, h2, h3⟩ := exists_maximal_linearIndependent_subfamily (A := PowerSeries K') fun i => if i = i0 then 0 else wg c (mapSeriesVector φ (ws i))
  have h4 : ∀ j, e j ≠ i0 := fun j hj => h2.ne_zero j (if_pos hj)
  simp only [if_neg (h4 _)] at h2 h3
  refine ⟨N, e, h4, h2, fun v hv => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin R → PowerSeries K', (PowerSeries.X : PowerSeries K') • v = ∑ i, g i • mapSeriesVector φ (ws i) := by
    refine ⟨A.map (PowerSeries.map φ) *ᵥ v, ?_⟩
    have h5 := congrArg (fun B => B.map (PowerSeries.map φ) *ᵥ v) hA
    simp only [Matrix.map_mul, ← Matrix.mulVec_mulVec] at h5
    funext r
    have h6 := congrFun h5 r
    simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, apply_ite (PowerSeries.map φ), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, PowerSeries.map_X, transpose_apply, of_apply] at h6
    simp only [Pi.smul_apply, smul_eq_mul, h6, Finset.sum_apply, mapSeriesVector, mulVec, dotProduct, Matrix.map_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h7 : g i0 = 0 := by
    have h8 : dd (fun a => φ (β a)) δ (∑ i, g i • mapSeriesVector φ (ws i)) =
        ∑ i, g i * dd (fun a => φ (β a)) δ (mapSeriesVector φ (ws i)) := by
      simp only [dd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have h9 : dd (fun a => φ (β a)) δ ((PowerSeries.X : PowerSeries K') • v) = 0 := by
      simp only [dd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hv ⊢
      rw [hv, mul_zero]
    rw [← hg, h9, Finset.sum_eq_single i0 (fun i _ hi => by rw [dd_baseChange, h1 i hi, map_zero, mul_zero]) (by simp),
      dd_baseChange, h0, PowerSeries.map_X] at h8
    exact (mul_eq_zero.mp h8.symm).resolve_right PowerSeries.X_ne_zero
  obtain ⟨a, f, ha, hf⟩ := h3 g
  refine ⟨a * PowerSeries.X, f, mul_ne_zero ha PowerSeries.X_ne_zero, ?_⟩
  rw [wedge_sub_eq_zero_iff, mul_smul, hg, wedge_smul_right, wedge_sum_right, wedge_sum_right]
  simp only [wedge_smul_right]
  rw [← hf]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  split_ifs with hi
  · rw [hi, h7, zero_smul, zero_smul]
  · rfl
end

theorem Kx_eq_span_baseChange_image (D : ConstantClassModuloVectorData p h R) (φ : K →+* D.K) (hφ : ∀ a, ‖φ a‖ = ‖a‖) {β : (Fin h → ℤ_[p]) → K}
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
    obtain ⟨n, hn⟩ := eventually_expConvergenceRadius_lt_of_not_eqv D.toPB (insert D.x (Finset.univ.image fun j => φ (xs j)))
    obtain ⟨κ, h1, h2⟩ := exists_eigensection_coordinates D (fun j => key _ _ (hw j)) hi hs (hn n le_rfl) (fun j => by simp)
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
