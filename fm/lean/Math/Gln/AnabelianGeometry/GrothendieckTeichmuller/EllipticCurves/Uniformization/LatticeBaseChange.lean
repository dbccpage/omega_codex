import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Statement
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.LatticeDefs
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.PlaneCubicComplement.WeierstrassUniformisation
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Lattice
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.InvariantsDetermineLattice
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Matrix UpperHalfPlane MatrixGroups PeriodPair

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem weierstrassP_mul_of_lattice_scale (L M : PeriodPair) (μ : ℂ) (hμ : μ ≠ 0)
    (h : ∀ z, μ * z ∈ M.lattice ↔ z ∈ L.lattice) (z : ℂ) :
    ℘[M] (μ * z) = (μ⁻¹) ^ 2 * ℘[L] z := by
  let e : L.lattice ≃ M.lattice := (Equiv.mulLeft₀ μ hμ).subtypeEquiv (fun z => (h z).symm)
  simp only [weierstrassP]
  rw [← e.tsum_eq, ← tsum_mul_left]
  congr with l
  have : ((e l : M.lattice) : ℂ) = μ * l := rfl
  rw [this, ← mul_sub]
  simp only [one_div, mul_pow, mul_inv, inv_pow]
  ring

def ScaledPeriodPair (L : PeriodPair) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair where
  ω₁ := μ * L.ω₁
  ω₂ := μ * L.ω₂
  indep := by
    have := L.indep
    rw [LinearIndependent.pair_iff] at this ⊢
    intro s t h
    apply this s t
    apply mul_left_cancel₀ hμ
    simp only [Complex.real_smul] at h ⊢
    linear_combination h

theorem mul_mem_scaledPeriodPair_lattice_iff (L : PeriodPair) (μ : ℂ) (hμ : μ ≠ 0) (z : ℂ) :
    μ * z ∈ (ScaledPeriodPair L μ hμ).lattice ↔ z ∈ L.lattice := by
  simp only [mem_lattice, ScaledPeriodPair]
  refine exists_congr fun m => exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · apply mul_left_cancel₀ hμ
    linear_combination h
  · linear_combination μ * h

theorem derivWeierstrassP_eq_zero_of_two_mul_mem (L : PeriodPair) (u : ℂ) (h : 2 * u ∈ L.lattice) : ℘'[L] u = 0 := by
  have h1 := L.derivWeierstrassP_sub_coe u ⟨_, h⟩
  have h2 : u - 2 * u = -u := by ring
  simp only [h2, derivWeierstrassP_neg] at h1
  linear_combination (-1 / 2 : ℂ) * h1

theorem weierstrassP_cubic_eq_zero_of_two_mul_mem (L : PeriodPair) (u : ℂ) (hu : u ∉ L.lattice) (h : 2 * u ∈ L.lattice) :
    4 * ℘[L] u ^ 3 - L.g₂ * ℘[L] u - L.g₃ = 0 := by
  rw [← L.derivWeierstrassP_sq u hu, derivWeierstrassP_eq_zero_of_two_mul_mem L u h]; simp

theorem two_mul_half_omega_one_mem (L : PeriodPair) : 2 * (L.ω₁ / 2) ∈ L.lattice := by
  rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₁_mem_lattice

theorem two_mul_half_omega_two_mem (L : PeriodPair) : 2 * (L.ω₂ / 2) ∈ L.lattice := by
  rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice

theorem g2_g3_eq_of_weierstrassP_half_eq (L M : PeriodPair) (h1 : ℘[L] (L.ω₁ / 2) = ℘[M] (M.ω₁ / 2))
    (h2 : ℘[L] (L.ω₂ / 2) = ℘[M] (M.ω₂ / 2)) (hne : ℘[M] (M.ω₁ / 2) ≠ ℘[M] (M.ω₂ / 2)) :
    L.g₂ = M.g₂ ∧ L.g₃ = M.g₃ := by
  have a1 := weierstrassP_cubic_eq_zero_of_two_mul_mem L _ L.ω₁_div_two_notMem_lattice (two_mul_half_omega_one_mem L)
  have a2 := weierstrassP_cubic_eq_zero_of_two_mul_mem L _ L.ω₂_div_two_notMem_lattice (two_mul_half_omega_two_mem L)
  have b1 := weierstrassP_cubic_eq_zero_of_two_mul_mem M _ M.ω₁_div_two_notMem_lattice (two_mul_half_omega_one_mem M)
  have b2 := weierstrassP_cubic_eq_zero_of_two_mul_mem M _ M.ω₂_div_two_notMem_lattice (two_mul_half_omega_two_mem M)
  rw [h1] at a1
  rw [h2] at a2
  have e : L.g₂ = M.g₂ := by
    apply mul_right_cancel₀ (sub_ne_zero.2 hne)
    linear_combination b1 - b2 - a1 + a2
  refine ⟨e, ?_⟩
  rw [e] at a1
  linear_combination b1 - a1

theorem sub_mem_lattice_of_weierstrassP_half_eq (L M : PeriodPair) (h : L.lattice = M.lattice) (u u' : ℂ)
    (hu : u ∉ L.lattice) (hu' : u' ∉ M.lattice) (t : 2 * u ∈ L.lattice)
    (t' : 2 * u' ∈ M.lattice) (e : ℘[L] u = ℘[M] u') : u' - u ∈ L.lattice := by
  have hP : ℘[M] u' = ℘[L] u' := by
    simpa using weierstrassP_mul_of_lattice_scale L M 1 one_ne_zero (by simp [h]) u'
  rw [← h] at hu' t'
  exact PlaneCubicComplement.wp_inj L hu hu' (e.trans hP) (by rw [derivWeierstrassP_eq_zero_of_two_mul_mem L _ t, derivWeierstrassP_eq_zero_of_two_mul_mem L _ t'])

theorem sum_roots_depressed_cubic_eq_zero {a b c p q : ℂ} (ha : 4 * a ^ 3 - p * a - q = 0) (hb : 4 * b ^ 3 - p * b - q = 0)
    (hc : 4 * c ^ 3 - p * c - q = 0) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : a + b + c = 0 := by
  have e1 : 4 * (a ^ 2 + a * b + b ^ 2) = p := by
    apply mul_right_cancel₀ (sub_ne_zero.2 ab)
    linear_combination ha - hb
  have e2 : 4 * (a ^ 2 + a * c + c ^ 2) = p := by
    apply mul_right_cancel₀ (sub_ne_zero.2 ac)
    linear_combination ha - hc
  apply mul_right_cancel₀ (sub_ne_zero.2 bc)
  linear_combination (1 / 4 : ℂ) * (e1 - e2)

theorem int_eq_zero_of_mul_add_eq_zero (τ : ℍ) (m n : ℤ) (h : (m : ℂ) * τ + n = 0) : m = 0 ∧ n = 0 := by
  have him := congrArg Complex.im h
  simp at him
  have hm : m = 0 := him.resolve_right τ.im_pos.ne'
  subst hm
  simpa using h

theorem det_eq_one_of_base_change (τ τ' : ℍ) (μ : ℂ) (hμ : μ ≠ 0) (a b c d a' b' c' d' : ℤ)
    (h1 : (τ' : ℂ) = μ * (a * τ + b)) (h2 : (1 : ℂ) = μ * (c * τ + d))
    (h3 : μ * τ = a' * τ' + b') (h4 : μ = c' * τ' + d') : a * d - b * c = 1 := by
  obtain ⟨e1, e2⟩ := int_eq_zero_of_mul_add_eq_zero τ (a' * a + b' * c - 1) (a' * b + b' * d) (by
    apply mul_left_cancel₀ hμ
    push_cast
    linear_combination -h3 - a' * h1 - b' * h2)
  obtain ⟨e3, e4⟩ := int_eq_zero_of_mul_add_eq_zero τ (c' * a + d' * c) (c' * b + d' * d - 1) (by
    apply mul_left_cancel₀ hμ
    push_cast
    linear_combination -h4 - c' * h1 - d' * h2)
  have hd : (a * d - b * c) * (a' * d' - b' * c') = 1 := by
    linear_combination (c' * b + d' * d) * e1 + e4 - (c' * a + d' * c) * e2
  have h5 : (τ' : ℂ) * (c * τ + d) = a * τ + b := by
    linear_combination (c * τ + d) * h1 - (a * τ + b) * h2
  have hre := congrArg Complex.re h5
  have him := congrArg Complex.im h5
  simp at hre him
  have h6 : τ'.im * ((c * τ.re + d) ^ 2 + (c * τ.im) ^ 2) = τ.im * (a * d - b * c : ℤ) := by
    push_cast
    linear_combination (c * τ.re + d) * him - (c * τ.im) * hre
  have h7 : (0 : ℝ) ≤ (a * d - b * c : ℤ) := by
    have p := τ.im_pos
    have p' := τ'.im_pos
    have : 0 ≤ τ.im * (a * d - b * c : ℤ) := by rw [← h6]; positivity
    exact nonneg_of_mul_nonneg_right this p
  exact Int.eq_one_of_mul_eq_one_right (by exact_mod_cast h7) hd

theorem exists_levelTwo_smul_of_half_periods (τ τ' : ℍ) (μ : ℂ) (hμ : μ ≠ 0)
    (h : (ScaledPeriodPair (DoubledPeriodPair τ) μ hμ).lattice = (DoubledPeriodPair τ').lattice)
    (h1 : (DoubledPeriodPair τ').ω₁ / 2 - (ScaledPeriodPair (DoubledPeriodPair τ) μ hμ).ω₁ / 2 ∈ (ScaledPeriodPair (DoubledPeriodPair τ) μ hμ).lattice)
    (h2 : (DoubledPeriodPair τ').ω₂ / 2 - (ScaledPeriodPair (DoubledPeriodPair τ) μ hμ).ω₂ / 2 ∈ (ScaledPeriodPair (DoubledPeriodPair τ) μ hμ).lattice) :
    ∃ g, G2 g ∧ τ' = g • τ := by
  have h3 := h ▸ (ScaledPeriodPair (DoubledPeriodPair τ) μ hμ).ω₁_mem_lattice
  have h4 := h ▸ (ScaledPeriodPair (DoubledPeriodPair τ) μ hμ).ω₂_mem_lattice
  simp only [mem_lattice, ScaledPeriodPair, Lt_ω₁, Lt_ω₂] at h1 h2 h3 h4
  obtain ⟨m, n, h1⟩ := h1
  obtain ⟨p, q, h2⟩ := h2
  obtain ⟨a', b', h3⟩ := h3
  obtain ⟨c', d', h4⟩ := h4
  have k1 : (τ' : ℂ) = μ * ((2 * m + 1 : ℤ) * τ + (2 * n : ℤ)) := by
    push_cast; linear_combination -h1
  have k2 : (1 : ℂ) = μ * ((2 * p : ℤ) * τ + (2 * q + 1 : ℤ)) := by
    push_cast; linear_combination -h2
  have hd := det_eq_one_of_base_change τ τ' μ hμ _ _ _ _ a' b' c' d' k1 k2
    (by linear_combination (-1 / 2 : ℂ) * h3) (by linear_combination (-1 / 2 : ℂ) * h4)
  refine ⟨⟨!![2 * m + 1, 2 * n; 2 * p, 2 * q + 1], by rw [Matrix.det_fin_two_of]; exact hd⟩, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · have hne : ((2 * p : ℤ) : ℂ) * τ + (2 * q + 1 : ℤ) ≠ 0 := by
      intro h0
      rw [h0] at k2
      simp at k2
    have : (τ' : ℂ) = ((2 * m + 1 : ℤ) * τ + (2 * n : ℤ)) / ((2 * p : ℤ) * τ + (2 * q + 1 : ℤ)) := by
      rw [eq_div_iff hne]
      linear_combination (((2 * p : ℤ) : ℂ) * τ + (2 * q + 1 : ℤ)) * k1 -
        (((2 * m + 1 : ℤ) : ℂ) * τ + (2 * n : ℤ)) * k2
    ext1
    refine Eq.trans ?_ (coe_specialLinearGroup_apply _ τ).symm
    rw [this]
    simp

theorem ne_two_mul_int_of_eq_one_or_neg_one (m : ℤ) (x : ℝ) (hx : x = 1 ∨ x = -1) : x ≠ ((2 * m : ℤ) : ℝ) := by
  rcases hx with rfl | rfl <;> intro h
  · have : (1 : ℤ) = 2 * m := by exact_mod_cast h
    omega
  · have : (-1 : ℤ) = 2 * m := by exact_mod_cast h
    omega

theorem not_lat_two_of_eq_one_or_neg_one (v : V) (k : Fin 2) (hx : v k = 1 ∨ v k = -1) : ¬ Lat 2 v := fun h => by
  obtain ⟨m, hm⟩ := h k
  exact ne_two_mul_int_of_eq_one_or_neg_one m _ hx hm

theorem not_pole_ep₃ (i : Fin 3) : ¬ Pole (ep i) := by
  fin_cases i
  · exact not_lat_two_of_eq_one_or_neg_one _ 1 (by simp [ep])
  · exact not_lat_two_of_eq_one_or_neg_one _ 0 (by simp [ep])
  · exact not_lat_two_of_eq_one_or_neg_one _ 0 (by simp [ep])

theorem wp_ep_pairwise_ne (hA : PillowcaseCoordinate wp) (τ : ℍ) : wp τ (ep 0) ≠ wp τ (ep 1) ∧ wp τ (ep 0) ≠ wp τ (ep 2) ∧
    wp τ (ep 1) ≠ wp τ (ep 2) := by
  simp only [Ne, hA.eq_iff τ _ _ (not_pole_ep₃ _) (not_pole_ep₃ _), not_or]
  exact ⟨⟨not_lat_two_of_eq_one_or_neg_one _ 0 (by simp [ep]), not_lat_two_of_eq_one_or_neg_one _ 0 (by simp [ep])⟩,
    ⟨not_lat_two_of_eq_one_or_neg_one _ 0 (by simp [ep]), not_lat_two_of_eq_one_or_neg_one _ 0 (by simp [ep])⟩,
    ⟨not_lat_two_of_eq_one_or_neg_one _ 1 (by simp [ep]), not_lat_two_of_eq_one_or_neg_one _ 1 (by simp [ep])⟩⟩

theorem wp_ep_cubic_eq_zero (τ : ℍ) (i : Fin 3) :
    4 * wp τ (ep i) ^ 3 - (DoubledPeriodPair τ).g₂ * wp τ (ep i) - (DoubledPeriodPair τ).g₃ = 0 := by
  rw [wp_eq]
  refine weierstrassP_cubic_eq_zero_of_two_mul_mem _ _ (fun h => not_pole_ep₃ i ((zz_sub_one_mem_lattice_iff τ _).1 h)) ?_
  rw [mem_Lt_iff]
  fin_cases i
  · exact ⟨0, -1, by simp [zz, ep]⟩
  · exact ⟨1, -1, by simp [zz, ep, sub_eq_add_neg]⟩
  · exact ⟨1, 0, by simp [zz, ep]⟩

theorem sum_wp_ep_eq_zero (hA : PillowcaseCoordinate wp) (τ : ℍ) : wp τ (ep 0) + wp τ (ep 1) + wp τ (ep 2) = 0 :=
  sum_roots_depressed_cubic_eq_zero (wp_ep_cubic_eq_zero τ 0) (wp_ep_cubic_eq_zero τ 1) (wp_ep_cubic_eq_zero τ 2) (wp_ep_pairwise_ne hA τ).1
    (wp_ep_pairwise_ne hA τ).2.1 (wp_ep_pairwise_ne hA τ).2.2

theorem weierstrassP_half_omega_two_eq_wp_ep (τ : ℍ) : ℘[DoubledPeriodPair τ] ((DoubledPeriodPair τ).ω₂ / 2) = wp τ (ep 0) := by
  rw [wp_eq, ← weierstrassP_neg]
  simp [zz, ep, Lt_ω₂]

theorem weierstrassP_half_omega_one_eq_wp_ep (τ : ℍ) : ℘[DoubledPeriodPair τ] ((DoubledPeriodPair τ).ω₁ / 2) = wp τ (ep 2) := by
  rw [wp_eq]
  simp [zz, ep, Lt_ω₁]

theorem exists_levelTwo_smul_of_lam_wp_eq (hA : PillowcaseCoordinate wp) (τ τ' : ℍ) (h : lam wp τ = lam wp τ') : ∃ g, G2 g ∧ τ' = g • τ := by
  have s := sum_wp_ep_eq_zero hA τ
  have s' := sum_wp_ep_eq_zero hA τ'
  have n := sub_ne_zero.2 (wp_ep_pairwise_ne hA τ).1.symm
  have n' := sub_ne_zero.2 (wp_ep_pairwise_ne hA τ').1.symm
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq
    ((wp τ' (ep 1) - wp τ' (ep 0)) / (wp τ (ep 1) - wp τ (ep 0))) two_pos
  rw [eq_div_iff n] at hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact n' (by simpa using hc.symm)
  unfold lam at h
  rw [div_eq_div_iff n n'] at h
  have h2 : c ^ 2 * (wp τ (ep 2) - wp τ (ep 0)) = wp τ' (ep 2) - wp τ' (ep 0) := by
    apply mul_right_cancel₀ n
    linear_combination h + (wp τ (ep 2) - wp τ (ep 0)) * hc
  have e0 : c ^ 2 * wp τ (ep 0) = wp τ' (ep 0) := by
    linear_combination (-1 / 3 : ℂ) * (hc + h2 - c ^ 2 * s + s')
  have e2 : c ^ 2 * wp τ (ep 2) = wp τ' (ep 2) := by linear_combination h2 + e0
  have hμ : c⁻¹ ≠ 0 := inv_ne_zero hc0
  have sc := weierstrassP_mul_of_lattice_scale (DoubledPeriodPair τ) _ c⁻¹ hμ (mul_mem_scaledPeriodPair_lattice_iff (DoubledPeriodPair τ) c⁻¹ hμ)
  rw [inv_inv] at sc
  have a1 : ℘[ScaledPeriodPair (DoubledPeriodPair τ) c⁻¹ hμ] ((ScaledPeriodPair (DoubledPeriodPair τ) c⁻¹ hμ).ω₁ / 2) =
      ℘[DoubledPeriodPair τ'] ((DoubledPeriodPair τ').ω₁ / 2) := by
    rw [weierstrassP_half_omega_one_eq_wp_ep, ← e2, ← weierstrassP_half_omega_one_eq_wp_ep, ← sc, ← mul_div_assoc]; rfl
  have a2 : ℘[ScaledPeriodPair (DoubledPeriodPair τ) c⁻¹ hμ] ((ScaledPeriodPair (DoubledPeriodPair τ) c⁻¹ hμ).ω₂ / 2) =
      ℘[DoubledPeriodPair τ'] ((DoubledPeriodPair τ').ω₂ / 2) := by
    rw [weierstrassP_half_omega_two_eq_wp_ep, ← e0, ← weierstrassP_half_omega_two_eq_wp_ep, ← sc, ← mul_div_assoc]; rfl
  obtain ⟨g2, g3⟩ := g2_g3_eq_of_weierstrassP_half_eq _ _ a1 a2 (by
    rw [weierstrassP_half_omega_two_eq_wp_ep, weierstrassP_half_omega_one_eq_wp_ep]; exact (wp_ep_pairwise_ne hA τ').2.1.symm)
  have hL := lattice_eq_of_g _ _ g2 g3
  exact exists_levelTwo_smul_of_half_periods τ τ' _ hμ hL
    (sub_mem_lattice_of_weierstrassP_half_eq _ _ hL _ _ (ω₁_div_two_notMem_lattice _) (ω₁_div_two_notMem_lattice _)
      (two_mul_half_omega_one_mem _) (two_mul_half_omega_one_mem _) a1)
    (sub_mem_lattice_of_weierstrassP_half_eq _ _ hL _ _ (ω₂_div_two_notMem_lattice _) (ω₂_div_two_notMem_lattice _)
      (two_mul_half_omega_two_mem _) (two_mul_half_omega_two_mem _) a2)

end PadicSections.GrothendieckTeichmullerTheory.R
