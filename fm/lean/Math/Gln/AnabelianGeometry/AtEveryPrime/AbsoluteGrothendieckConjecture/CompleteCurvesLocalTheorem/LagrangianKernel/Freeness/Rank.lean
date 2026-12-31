import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.Rank
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.WedgeMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.Surjectivity


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R)

theorem res0_wedge_atEveryPrime (v : Fin R → IteratedPowerSeries D.K) :
    (fun q => restrictYZero (wg D.cu v q)) = wg D.cu0 fun r => restrictYZero (v r) := (wedge_map_ringHom restrictYZero D.cu v).symm

theorem linearIndependent_res0_wedge_atEveryPrime {n m : ℕ} {e : Fin m → Fin R → IteratedPowerSeries D.K} {g : Matrix (Fin m) (Fin m) (TT D.K (D.ρ n))}
    (h1 : ∀ i, D.d (e i) = 0)
    (hg : ∀ i k, bP D.Bm (e i) (e k) = PowerSeries.X * PowerSeries.C (g i k : PowerSeries D.K)) (hd : IsUnit g.det) :
    LinearIndependent D.K (fun i => fun q => restrictYZero (wg D.cu (e i) q)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  obtain ⟨r, hr⟩ := exists_res0_cu_ne_zero_atEveryPrime D
  let φ : TT D.K (D.ρ n) →+* D.K := (PowerSeries.constantCoeff (R := D.K)).comp (TT D.K (D.ρ n)).subtype
  have hd0 : (φ.mapMatrix g).det ≠ 0 := by rw [← RingHom.map_det]; exact (hd.map φ).ne_zero
  have h0 : wg D.cu0 (fun r => restrictYZero ((∑ i, (kC (a i) : IteratedPowerSeries D.K) • e i) r)) = 0 := by
    rw [← res0_wedge_atEveryPrime, ← ha, wedge_eq_wedgeMap, map_sum]
    funext q
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, restrictYZero_planeConst,
      PowerSeries.smul_eq_C_mul, wedge_eq_wedgeMap]
  refine congrFun (Matrix.eq_zero_of_vecMul_eq_zero hd0 (funext fun k => ?_))
  set w := ∑ i, (kC (a i) : IteratedPowerSeries D.K) • e i with hw
  have h2 : restrictYZero (bP D.Bm (D.cu r • w) (e k)) = restrictYZero (bP D.Bm (w r • D.cu) (e k)) := by
    unfold bP dotProduct
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := congrFun (smul_eq_smul_of_wedge_eq_zero h0 r) l
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, ConstantClassModuloVectorDataAtEveryPrime.cu0] at this ⊢
    rw [this]
  rw [bP_smul_left_atEveryPrime, bP_smul_left_atEveryPrime, bP_cu_eq_zero_atEveryPrime D (h1 k), mul_zero, map_zero, map_mul, hw, fr_b_left] at h2
  have h3 := congrArg (PowerSeries.coeff 1) ((mul_eq_zero.1 h2).resolve_left hr)
  simp only [hg, map_sum, map_mul, restrictYZero_planeConst, fr_res_X, fr_res_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_one_X, one_mul, map_zero] at h3
  exact h3

theorem sum_es_smul_wedge_mem_Kx_atEveryPrime {N : ℕ} {xs : Fin N → D.K} {ws : Fin N → Fin R → PowerSeries D.K}
    (hw : ∀ i, IsHolomorphicEigencycleModulo D.β (D.T.map restrictYZero) D.δ D.cu0 (xs i) (ws i)) {κ : Fin N → D.K}
    (hκ : ∀ i, ¬ Eqv D.β (xs i) D.x → κ i = 0) :
    ∑ i, (PowerSeries.C (κ i) * es (D.x - xs i)) • wg D.cu0 (ws i) ∈ D.Kx := by
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : Eqv D.β (xs i) D.x
  · obtain ⟨a, ha⟩ := hi
    rw [← PowerSeries.smul_eq_C_mul, smul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨es (D.x - xs i) • ws i, ⟨fun r ρ hρ => ?_, ?_, ?_⟩, ?_⟩)
    · refine ((D.hFun D.K D.io h D.β D.io_norm D.β_lin).1 _ hρ _ _ ?_ ((hw i).1 r _ hρ)).2.1
      rw [ha, add_sub_cancel_left]
      exact ⟨{a}, fun _ => 1, by simp, fun _ _ => (fr_TT_iff hρ _).1 (one_mem _)⟩
    · have := (hw i).2.1
      simp only [dd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at this ⊢
      rw [this, mul_zero]
    · have := (hw i).2.2
      rw [wedge_eq_wedgeMap, map_sub, sub_eq_zero] at this ⊢
      rw [Th_powerSeries_smul, derivative_expSeries₂]
      simp only [map_add, map_smul, this, smul_smul, ← add_smul, map_sub]
      congr 1; ring
    · rw [wedge_eq_wedgeMap, wedge_eq_wedgeMap, map_smul]
  · rw [hκ i hi]; simp

open Classical in
theorem exists_eq_sum_class_smul_atEveryPrime {M N : ℕ} {xb : Fin M → D.K} {ε : Fin M → Fin (R * R) → PowerSeries D.K}
    (hi : LinearIndependent (PowerSeries D.K) ε) {ys : Fin N → D.K} {u : Fin (R * R) → PowerSeries D.K}
    {v : Fin N → Fin (R * R) → PowerSeries D.K}
    (hu : ∃ c : Fin M → D.K, (∀ i, ¬ Eqv D.β (xb i) D.x → c i = 0) ∧
      u = ∑ i, (PowerSeries.C (c i) * es (D.x - xb i)) • ε i)
    (hv : ∀ j, ∃ c : Fin M → D.K, (∀ i, ¬ Eqv D.β (xb i) (ys j) → c i = 0) ∧
      v j = ∑ i, (PowerSeries.C (c i) * es (ys j - xb i)) • ε i) (hx : ∀ j, Eqv D.β D.x (ys j) → ys j = D.x)
    {t : PowerSeries D.K} (ht : t ≠ 0) (φ : Fin N → PowerSeries D.K) (hφ : t • u = ∑ j, φ j • v j) :
    ∃ a : Fin N → D.K, u = ∑ j ∈ Finset.univ.filter (fun j => ys j = D.x), a j • v j := by
  obtain ⟨c, hc, hu'⟩ := hu
  choose e he hv' using hv
  obtain ⟨m, hm⟩ : ∃ m, PowerSeries.coeff m t ≠ 0 := by
    by_contra h0
    push Not at h0
    exact ht (PowerSeries.ext h0)
  have h1 := Fintype.linearIndependent_iff.1 hi (fun i => t * (PowerSeries.C (c i) * es (D.x - xb i)) -
      ∑ j, φ j * (PowerSeries.C (e j i) * es (ys j - xb i))) (by
    simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, mul_smul _ (_ * _)]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, ← hu', ← hv', hφ, sub_self])
  refine ⟨fun j => (PowerSeries.coeff m t)⁻¹ * PowerSeries.coeff m (φ j), ?_⟩
  have h2 : ∀ i, c i = ∑ j ∈ Finset.univ.filter (fun j => ys j = D.x),
      (PowerSeries.coeff m t)⁻¹ * PowerSeries.coeff m (φ j) * e j i := by
    intro i
    by_cases hi : Eqv D.β (xb i) D.x
    · have h3 := sub_eq_zero.1 (h1 i)
      have h4 : ∑ j, φ j * (PowerSeries.C (e j i) * es (ys j - xb i)) =
          (∑ j ∈ Finset.univ.filter (fun j => ys j = D.x), φ j * PowerSeries.C (e j i)) * es (D.x - xb i) := by
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rw [hj, mul_assoc]
        · rw [he j i fun h5 => hj (hx j (fr_eqv_trans_atEveryPrime _ (fr_eqv_symm_atEveryPrime _ hi) h5))]; simp
      rw [h4, ← mul_assoc] at h3
      have h5 := congrArg (PowerSeries.coeff m) (mul_right_cancel₀ (expSeries_ne_zero _) h3)
      simp only [PowerSeries.coeff_mul_C, map_sum] at h5
      simp only [mul_assoc, ← Finset.mul_sum, ← h5, inv_mul_cancel_left₀ hm]
    · rw [hc i hi]
      refine (Finset.sum_eq_zero fun j hj => ?_).symm
      rw [he j i (by rwa [(Finset.mem_filter.1 hj).2]), mul_zero]
  rw [hu']
  simp only [h2, map_sum, Finset.sum_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hv' j, Finset.smul_sum, (Finset.mem_filter.1 hj).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_assoc, PowerSeries.smul_eq_C_mul, map_mul _ _ (e j i), mul_assoc]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
