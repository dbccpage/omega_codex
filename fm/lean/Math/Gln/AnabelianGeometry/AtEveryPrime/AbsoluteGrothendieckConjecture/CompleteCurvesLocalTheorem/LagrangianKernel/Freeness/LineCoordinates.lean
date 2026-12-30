import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.LineCoordinates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.Eigensections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.ExponentialIndependence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.DivisionByVariable


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R)

theorem exists_wedge_cu0_eq_sum_es_smul_atEveryPrime {N : ℕ} {xs : Fin N → D.K} {ws : Fin N → Fin R → PowerSeries D.K}
    (hw : ∀ i, IsHolomorphicEigencycleModulo D.β (D.T.map restrictYZero) D.δ D.cu0 (xs i) (ws i))
    (hi : LinearIndependent (PowerSeries D.K) (fun i => wg D.cu0 (ws i))) {y : D.K} {v : Fin R → PowerSeries D.K}
    (hv : wg D.cu0 (ThetaConnection (D.T.map restrictYZero) v - (1 + PowerSeries.C y * PowerSeries.X : PowerSeries D.K) • v) = 0)
    {c : PowerSeries D.K} {f : Fin N → PowerSeries D.K} (hc : c ≠ 0) (hf : wg D.cu0 (c • v - ∑ i, f i • ws i) = 0) :
    ∃ κ : Fin N → D.K, wg D.cu0 v = ∑ i, (PowerSeries.C (κ i) * es (y - xs i)) • wg D.cu0 (ws i) := by
  obtain ⟨r, hr⟩ := exists_res0_cu_ne_zero_atEveryPrime D
  have h1 := wedgeMap_Th_eq_zero _ (c := D.cu0) hr (Th_res0_cu0_atEveryPrime D) hf
  have h2 := fun i => (hw i).2.2
  simp only [wedge_eq_wedgeMap, map_sub, map_smul, map_sum, sub_eq_zero] at h2 hv hf hi ⊢
  rw [Th_sub_line, Th_finset_sum_line] at h1
  simp only [Th_powerSeries_smul, map_sub, map_add, map_smul, map_sum, h2, hv, smul_smul, ← add_smul, sub_eq_zero] at h1
  have h3 := Fintype.linearIndependent_iff.1 hi (fun i =>
    (PowerSeries.X * PowerSeries.derivative (R := D.K) c + c * (1 + PowerSeries.C y * PowerSeries.X)) * f i -
      c * (PowerSeries.X * PowerSeries.derivative (R := D.K) (f i) + f i * (1 + PowerSeries.C (xs i) * PowerSeries.X))) (by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul _ (f _), mul_smul c, ← Finset.smul_sum, ← hf, ← h1]
    rw [smul_comm, sub_self])
  obtain ⟨-, -, -, -, -, -, -, hI, -⟩ := D.hFun D.K D.io h D.β D.io_norm D.β_lin
  choose κ hκ using fun i => hI (y - xs i) (f i) c hc (mul_left_cancel₀ PowerSeries.X_ne_zero (by
    rw [map_sub]; linear_combination -h3 i))
  refine ⟨κ, smul_right_injective _ hc ?_⟩
  simp only [hf, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [hκ i, mul_comm c]

theorem cu0_mem_holomorphic_atEveryPrime (n : ℕ) (r : Fin R) : D.cu0 r ∈ levelDiscFunctionsAtEveryPrime D.toPBAtEveryPrime n :=
  D.holomorphic_restrictYZero_of_levelRing ((fr_mem_atEveryPrime _ _ _).1 (cu_mem_frA_atEveryPrime D n r))

theorem exists_eigensection_coordinates_atEveryPrime {n N : ℕ} {xs : Fin N → D.K} {ws : Fin N → Fin R → PowerSeries D.K}
    (hw : ∀ i, IsHolomorphicEigencycleModulo D.β (D.T.map restrictYZero) D.δ D.cu0 (xs i) (ws i))
    (hi : LinearIndependent (PowerSeries D.K) (fun i => wg D.cu0 (ws i)))
    (hs : ∀ v : Fin R → PowerSeries D.K, dd D.β D.δ v = 0 → ∃ (c : PowerSeries D.K) (f : Fin N → PowerSeries D.K),
      c ≠ 0 ∧ wg D.cu0 (c • v - ∑ i, f i • ws i) = 0) {W : Finset D.K}
    (hW : ∀ y ∈ W, ∀ y' ∈ W, ¬ Eqv D.β y' y → ∀ a, expConvergenceRadius p < D.r n * ‖(y - y') - D.β a‖)
    (hx : ∀ i, xs i ∈ W) {y : D.K} (hy : y ∈ W) {v : Fin R → PowerSeries D.K} (hH : ∀ r, v r ∈ levelDiscFunctionsAtEveryPrime D.toPBAtEveryPrime n)
    (hd : dd D.β D.δ v = 0)
    (hv : wg D.cu0 (ThetaConnection (D.T.map restrictYZero) v - (1 + PowerSeries.C y * PowerSeries.X : PowerSeries D.K) • v) = 0) :
    ∃ κ : Fin N → D.K, (∀ i, ¬ Eqv D.β (xs i) y → κ i = 0) ∧
      wg D.cu0 v = ∑ i, (PowerSeries.C (κ i) * es (y - xs i)) • wg D.cu0 (ws i) := by
  classical
  obtain ⟨c, f, hc, hf⟩ := hs v hd
  obtain ⟨κ, hκ⟩ := exists_wedge_cu0_eq_sum_es_smul_atEveryPrime D hw hi hv hc hf
  refine ⟨fun i => if Eqv D.β (xs i) y then κ i else 0, fun i h0 => if_neg h0, funext fun q => ?_⟩
  have hn : ∀ a b : D.K, Eqv D.β (-a) (-b) ↔ Eqv D.β a b := fun a b =>
    ⟨fun ⟨t, e⟩ => ⟨-t, by rw [(D.β_neg t).1]; linear_combination -e⟩,
      fun ⟨t, e⟩ => ⟨-t, by rw [(D.β_neg t).1]; linear_combination -e⟩⟩
  let z : Option (Fin N) → D.K := fun o => o.elim y xs
  have hz : ∀ o, z o ∈ W := fun o => by cases o; exacts [hy, hx _]
  have e0 : ∀ i, es (-xs i) = es (-y) * es (y - xs i) := fun i => by rw [← expSeries_add₅]; congr 1; ring
  have h1 := sum_class_es_mul_eq_zero_atEveryPrime D.toPBAtEveryPrime (n := n) (fun o => -z o)
    (fun o => o.elim (-wg D.cu0 v q) fun i => PowerSeries.C (κ i) * wg D.cu0 (ws i) q)
    (fun i j hE a => by
      have := hW _ (hz j) _ (hz i) (fun h2 => hE ((hn _ _).2 (fr_eqv_symm_atEveryPrime _ h2))) a
      convert this using 4; ring)
    (fun o => by
      cases o
      · exact neg_mem (wedge_mem_subring (cu0_mem_holomorphic_atEveryPrime D n) hH q)
      · exact mul_mem (holR_C_atEveryPrime _ n _) (wedge_mem_subring (cu0_mem_holomorphic_atEveryPrime D n) (fun r => (hw _).1 r _ (D.r_pos n)) q))
    (by
      rw [Fintype.sum_option, hκ]
      simp only [z, Option.elim, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum, e0]
      rw [neg_add_eq_zero]
      exact Finset.sum_congr rfl fun i _ => by ring) none
  rw [Finset.sum_filter, Fintype.sum_option, if_pos ⟨0, by rw [fr_β0_atEveryPrime, add_zero]⟩] at h1
  simp only [z, Option.elim, hn, e0, mul_neg, neg_add_eq_zero] at h1
  refine mul_left_cancel₀ (expSeries_ne_zero (-y)) ?_
  rw [h1, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h2
  · simp only [Pi.smul_apply, smul_eq_mul, if_pos h2]; ring
  · simp [h2]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
