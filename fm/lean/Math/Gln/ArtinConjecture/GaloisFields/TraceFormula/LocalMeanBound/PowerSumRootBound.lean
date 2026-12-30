import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.SidesOfPlace
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalTraceVariables

theorem geo_bd (z : ℂ) (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) (N : ℕ) :
    ‖∑ m ∈ Finset.range N, z ^ (m + 1)‖ ≤ 2 / ‖z - 1‖ := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have e : ∑ m ∈ Finset.range N, z ^ (m + 1) = z * ((z ^ N - 1) / (z - 1)) := by
    rw [← geom_sum_eq h1 N, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e, norm_mul, norm_div]
  have hzN : ‖z ^ N - 1‖ ≤ 2 := by
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [norm_pow, norm_one]
        exact add_le_add (pow_le_one₀ (norm_nonneg _) hz) le_rfl
      _ = 2 := by norm_num
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr hz1
  calc ‖z‖ * (‖z ^ N - 1‖ / ‖z - 1‖) ≤ 1 * (2 / ‖z - 1‖) :=
        mul_le_mul hz (div_le_div_of_nonneg_right hzN hpos.le) (by positivity) zero_le_one
    _ = _ := one_mul _

theorem root_le' {ι : Type} [Fintype ι] (g : ι → ℂ) (C ρ : ℝ) (hρ : 0 < ρ)
    (h : ∀ m : ℕ, 1 ≤ m → ‖∑ i, g i ^ m‖ ≤ C * Real.sqrt m * ρ ^ m) (i₀ : ι) : ‖g i₀‖ ≤ ρ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖g i‖) ⟨i₀, Finset.mem_univ _⟩
  have hr : ρ < ‖g j‖ := lt_of_lt_of_le hlt (hj i₀ (Finset.mem_univ _))
  set r := ‖g j‖ with hr_def
  have hr0 : 0 < r := hρ.trans hr
  set γ : ι → ℂ := fun i => g i / (r : ℂ) with hγ
  have hγn : ∀ i, ‖γ i‖ = ‖g i‖ / r := fun i => by
    simp only [hγ, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hγ1 : ∀ i, ‖γ i‖ ≤ 1 := fun i => by
    rw [hγn]; exact (div_le_one hr0).mpr (hj i (Finset.mem_univ _))
  have hγj : γ j * conj (γ j) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hγn, ← hr_def, div_self hr0.ne']
    norm_num
  set t := ρ / r with ht
  have ht0 : 0 < t := div_pos hρ hr0
  have ht1 : t < 1 := (div_lt_one hr0).mpr hr
  have hb : ∀ m : ℕ, ‖∑ i, γ i ^ (m + 1)‖ ^ 2 ≤ C ^ 2 * (((m + 1 : ℕ) : ℝ) * (t ^ 2) ^ (m + 1)) := by
    intro m
    have e : ∑ i, γ i ^ (m + 1) = (∑ i, g i ^ (m + 1)) / (r : ℂ) ^ (m + 1) := by
      simp only [hγ, div_pow, Finset.sum_div]
    have h1 := h (m + 1) (by omega)
    have hn : ‖∑ i, γ i ^ (m + 1)‖ ≤ |C| * Real.sqrt ((m + 1 : ℕ) : ℝ) * t ^ (m + 1) := by
      rw [e, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_le_iff₀ (by positivity)]
      calc _ ≤ C * Real.sqrt ((m + 1 : ℕ) : ℝ) * ρ ^ (m + 1) := h1
        _ ≤ |C| * Real.sqrt ((m + 1 : ℕ) : ℝ) * ρ ^ (m + 1) := by gcongr; exact le_abs_self C
        _ = _ := by rw [ht, div_pow]; field_simp
    calc _ ≤ (|C| * Real.sqrt ((m + 1 : ℕ) : ℝ) * t ^ (m + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = _ := by rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have ht2 : ‖t ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; nlinarith
  have hsum := summable_pow_mul_geometric_of_norm_lt_one 1 ht2
  set E := C ^ 2 * ∑' m : ℕ, (m : ℝ) ^ 1 * (t ^ 2) ^ m with hE
  have hup : ∀ N : ℕ, ∑ m ∈ Finset.range N, ‖∑ i, γ i ^ (m + 1)‖ ^ 2 ≤ E := by
    intro N
    calc _ ≤ ∑ m ∈ Finset.range N, C ^ 2 * (((m + 1 : ℕ) : ℝ) * (t ^ 2) ^ (m + 1)) := Finset.sum_le_sum fun m _ => hb m
      _ = C ^ 2 * ∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ) ^ 1 * (t ^ 2) ^ (m + 1)) := by
        rw [Finset.mul_sum]; simp
      _ ≤ C ^ 2 * ∑ m ∈ Finset.range (N + 1), ((m : ℝ) ^ 1 * (t ^ 2) ^ m) := by
        rw [Finset.sum_range_succ' (fun m : ℕ => (m : ℝ) ^ 1 * (t ^ 2) ^ m)]
        gcongr
        simp
      _ ≤ E := by
        rw [hE]; gcongr
        exact Summable.sum_le_tsum _ (fun _ _ => by positivity) hsum
  set z : ι × ι → ℂ := fun p => γ p.1 * conj (γ p.2) with hz
  have hz1 : ∀ p, ‖z p‖ ≤ 1 := fun p => by
    simp only [hz, norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (hγ1 _) (norm_nonneg _) (hγ1 _)
  have hid : ∀ m : ℕ, ‖∑ i, γ i ^ (m + 1)‖ ^ 2 = (∑ p : ι × ι, z p ^ (m + 1)).re := by
    intro m
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj, map_sum,
      Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hz, map_pow, mul_pow]
  set D := ∑ p : ι × ι, (if z p = 1 then 0 else 2 / ‖z p - 1‖) with hD
  have hlow : ∀ N : ℕ, (N : ℝ) - D ≤ ∑ m ∈ Finset.range N, ‖∑ i, γ i ^ (m + 1)‖ ^ 2 := by
    intro N
    have e : ∑ m ∈ Finset.range N, ‖∑ i, γ i ^ (m + 1)‖ ^ 2 =
        ∑ p : ι × ι, (∑ m ∈ Finset.range N, z p ^ (m + 1)).re := by
      simp only [hid, ← Complex.re_sum]
      rw [Finset.sum_comm]
    rw [e]
    have hp : ∀ p : ι × ι, (if p = (j, j) then (N : ℝ) else 0) - (if z p = 1 then 0 else 2 / ‖z p - 1‖) ≤
        (∑ m ∈ Finset.range N, z p ^ (m + 1)).re := by
      intro p
      by_cases h1 : z p = 1
      · rw [if_pos h1, h1]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Complex.natCast_re, sub_zero]
        split_ifs <;> simp
      · have hpj : p ≠ (j, j) := fun hpj => h1 (by rw [hpj]; exact hγj)
        rw [if_neg h1, if_neg hpj, zero_sub]
        exact (neg_le_neg (geo_bd _ (hz1 p) h1 N)).trans ((neg_le_neg (Complex.abs_re_le_norm _)).trans
          (neg_abs_le _))
    calc (N : ℝ) - D = ∑ p : ι × ι, ((if p = (j, j) then (N : ℝ) else 0) - (if z p = 1 then 0 else 2 / ‖z p - 1‖)) := by
          rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq']
      _ ≤ _ := Finset.sum_le_sum fun p _ => hp p
  obtain ⟨N, hN⟩ := exists_nat_gt (D + E)
  linarith [hlow N, hup N]

theorem list_sum_get (f : ℂ → ℂ) : ∀ l : List ℂ, (l.map f).sum = ∑ i : Fin l.length, f (l.get i)
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.sum_cons, list_sum_get f l]
    show _ = ∑ i : Fin (l.length + 1), f ((a :: l).get i)
    rw [Fin.sum_univ_succ]
    simp

theorem root_le (M : Multiset ℂ) (C ρ : ℝ) (hρ : 0 < ρ)
    (h : ∀ m : ℕ, 1 ≤ m → ‖(M.map (· ^ m)).sum‖ ≤ C * Real.sqrt m * ρ ^ m) : ∀ β ∈ M, ‖β‖ ≤ ρ := by
  intro β hβ
  have hM : M = (M.toList : Multiset ℂ) := (Multiset.coe_toList M).symm
  have hs : ∀ m : ℕ, (M.map (· ^ m)).sum = ∑ i : Fin M.toList.length, M.toList.get i ^ m := by
    intro m
    conv_lhs => rw [hM]
    rw [Multiset.map_coe, Multiset.sum_coe, list_sum_get]
  have hβ' : β ∈ M.toList := Multiset.mem_toList.mpr hβ
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hβ'
  rw [← hi]
  exact root_le' (fun i => M.toList.get i) C ρ hρ (fun m hm => by rw [← hs]; exact h m hm) i
end ArtinGaloisProofs.LocalTraceVariables
