import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SemisimpleJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.EigenvectorLifting

namespace AbsoluteGrothendieck.UniformWeights.LC
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine AbsoluteGrothendieck.OpenSubgroupModule.Kos2 AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries
open AbsoluteGrothendieck.L0 (form shift)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]

theorem lc_eig_span {K V ι : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [Fintype ι]
    (B : Module.End K V) (z : ι → V) (e : ι → ℤ) (hz : ∀ j, B (z j) = (e j : K) • z j) (y : V) (k : ℤ)
    (hy : B y = (k : K) • y) (hs : y ∈ Submodule.span K (Set.range z)) :
    ∃ t : ι → K, (∀ j, e j ≠ k → t j = 0) ∧ y = ∑ j, t j • z j := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hs
  let P : Polynomial K := ∏ j ∈ Finset.univ.filter (fun j => e j ≠ k), (Polynomial.X - Polynomial.C (e j : K))
  have hk : P.eval (k : K) ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact fun h => (Finset.mem_filter.mp hj).2 (Int.cast_injective h).symm
  have h0 : ∀ j, e j ≠ k → P.eval (e j : K) = 0 := fun j hj => by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) (by simp)
  have h1 := k1_aeval_eig B y _ hy P
  conv_lhs at h1 => rw [← hc]
  simp only [map_sum, map_smul, fun j => k1_aeval_eig B (z j) _ (hz j) P, smul_smul] at h1
  refine ⟨fun j => (P.eval (k : K))⁻¹ * (c j * P.eval (e j : K)), fun j hj => by simp only [h0 j hj, mul_zero], ?_⟩
  simp only [mul_smul (P.eval (k : K))⁻¹]
  rw [← Finset.smul_sum, h1, smul_smul, inv_mul_cancel₀ hk, one_smul]

variable {m R : ℕ}

theorem lc_dec [CharZero CC] {g : PS m CC} (hg : constantCoeff g = 0) : ∃ q : Fin (m + 1) → PS m CC,
    g = ∑ k, q k * X k ∧ ∀ k, constantCoeff (q k) = coeff (Finsupp.single k 1) g := by
  classical
  let G : PS m CC := fun I => (((∑ i, (1 : ℤ) * (I i : ℤ) : ℤ) : CC))⁻¹ * coeff I g
  have hG : WeightedEulerOperator (fun _ => 1) G = g := by
    ext I
    rw [coeff_seriesEuler]
    show _ * ((((∑ i, (1 : ℤ) * (I i : ℤ) : ℤ) : CC))⁻¹ * coeff I g) = _
    by_cases hI : I = 0
    · rw [hI, coeff_zero_eq_constantCoeff_apply, hg, mul_zero, mul_zero]
    · refine mul_inv_cancel_left₀ (Int.cast_ne_zero.mpr fun h => hI (Finsupp.ext fun i => ?_)) _
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h i (Finset.mem_univ i)
      simpa using this
  have e : g = ∑ k, pderiv (R := CC) k G * X k := by
    rw [← hG, euler_eq_sum_pderiv]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  refine ⟨fun k => pderiv (R := CC) k G, e, fun k => ?_⟩
  conv_rhs => rw [e]
  rw [map_sum, Finset.sum_eq_single k (fun j _ hj => by
    rw [k2_coeff_lin _ _ (constantCoeff_X _), coeff_X, if_neg (fun h => hj
      (Finsupp.single_left_injective one_ne_zero h).symm), mul_zero]) (by simp),
    k2_coeff_lin _ _ (constantCoeff_X _), coeff_X, if_pos rfl, mul_one]

theorem lc_X_mem [CharZero CC] (d : Fin R → PS m CC) (d0 : ∀ r, constantCoeff (d r) = 0)
    (hd : LinearIndependent CC fun (k : Fin (m + 1)) (r : Fin R) => coeff (Finsupp.single k 1) (d r))
    (i : Fin (m + 1)) : ∃ e : Fin R → PS m CC, ∑ r, e r * d r = X i := by
  classical
  choose q hq hq0 using fun r => lc_dec (d0 r)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (Fintype.linearCombination CC fun (k : Fin (m + 1)) (r : Fin R) => coeff (Finsupp.single k 1) (d r))
    (LinearMap.ker_eq_bot'.mpr fun t ht => funext (Fintype.linearIndependent_iff.mp hd t ht))
  have hc : ∀ j k, ∑ r, g (Pi.single r 1) j * coeff (Finsupp.single k 1) (d r) = if j = k then 1 else 0 := by
    intro j k
    have h1 := congrFun (LinearMap.congr_fun hg (Pi.single k 1)) j
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, LinearMap.id_apply,
      Pi.single_apply, LinearMap.pi_apply_eq_sum_univ] at h1
    rw [← h1, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have e : (Pi.single r 1 : Fin R → CC) = fun s => if r = s then 1 else 0 := by
      funext s
      simp [Pi.single_apply, eq_comm]
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, e]
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) (PS m CC) := fun j k => ∑ r, C (g (Pi.single r 1) j) * q r k
  have hA : IsUnit A.det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det]
    have : (constantCoeff : PS m CC →+* CC).mapMatrix A = 1 := by
      ext j k
      show constantCoeff (∑ r, C (g (Pi.single r 1) j) * q r k) = _
      simp only [map_sum, map_mul, constantCoeff_C, hq0, hc, Matrix.one_apply]
    rw [this, Matrix.det_one]
    exact isUnit_one
  refine ⟨fun r => ∑ j, A⁻¹ i j * C (g (Pi.single r 1) j), ?_⟩
  have h2 : ∀ j, ∑ r, C (g (Pi.single r 1) j) * d r = ∑ k, A j k * X k := by
    intro j
    simp only [A, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    conv_lhs => rw [hq r]
    simp only [Finset.mul_sum, mul_assoc]
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h2]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul A hA, Matrix.one_apply]
  simp

end
end AbsoluteGrothendieck.UniformWeights.LC
