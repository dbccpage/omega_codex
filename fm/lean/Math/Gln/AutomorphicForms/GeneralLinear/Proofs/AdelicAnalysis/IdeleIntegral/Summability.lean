import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Convergence

open Filter
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleIntegralSummability
open GeneralLinearForms.AdelicAnalysis

theorem summable_pi {P : Type} [Fintype P] (u : ℤ → ℝ) (h0 : ∀ i, 0 ≤ u i) (hu : Summable u) :
    Summable fun j : P → ℤ => ∏ w, u (j w) := by
  refine summable_of_sum_le (c := (∑' i, u i) ^ Fintype.card P) (fun j => Finset.prod_nonneg fun w _ => h0 _) fun s => ?_
  have hsub : s ⊆ Fintype.piFinset fun w : P => s.image fun j => j w := by
    intro j hj
    exact Fintype.mem_piFinset.2 fun w => Finset.mem_image_of_mem (fun j : P → ℤ => j w) hj
  calc ∑ j ∈ s, ∏ w, u (j w) ≤ ∑ j ∈ Fintype.piFinset fun w : P => s.image fun j => j w, ∏ w, u (j w) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => Finset.prod_nonneg fun w _ => h0 _
    _ = ∏ w : P, ∑ i ∈ s.image fun j => j w, u i := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _w : P, ∑' i, u i :=
        Finset.prod_le_prod₀ (fun w _ => Finset.sum_nonneg fun i _ => h0 i) fun w _ => hu.sum_le_tsum _ fun i _ => h0 i
    _ = (∑' i, u i) ^ Fintype.card P := by rw [Finset.prod_const, Finset.card_univ]

theorem bound (σ δ a : ℝ) (N₀ : ℕ) (hδ : 0 ≤ δ) (ha1 : δ ≤ a) (ha2 : a ≤ 2 * σ) (hN : a + δ ≤ N₀) (i : ℤ) :
    (2 : ℝ) ^ (a * ((i : ℝ) + 1)) / (1 + (2 : ℝ) ^ i) ^ N₀ ≤ (2 : ℝ) ^ (2 * σ) * ((2 : ℝ) ^ (-δ)) ^ i.natAbs := by
  have h2 : (1 : ℝ) ≤ 2 := by norm_num
  have h2' : (0 : ℝ) < 2 := by norm_num
  have hr : (2 : ℝ) ^ (2 * σ) * ((2 : ℝ) ^ (-δ)) ^ i.natAbs = (2 : ℝ) ^ (2 * σ - δ * (i.natAbs : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2'.le, ← Real.rpow_add h2']
    congr 1; ring
  rw [hr]
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [Int.natAbs_natCast, zpow_natCast, div_le_iff₀ (by positivity)]
    have h3 : ((2 : ℝ) ^ n) ^ N₀ ≤ (1 + (2 : ℝ) ^ n) ^ N₀ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h4 : ((2 : ℝ) ^ n) ^ N₀ = (2 : ℝ) ^ ((n : ℝ) * N₀) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h2'.le]
    calc (2 : ℝ) ^ (a * (((n : ℤ) : ℝ) + 1)) ≤ (2 : ℝ) ^ (2 * σ - δ * (n : ℝ) + (n : ℝ) * N₀) := by
          refine Real.rpow_le_rpow_of_exponent_le h2 ?_
          push_cast
          nlinarith [mul_nonneg hn (sub_nonneg.2 hN)]
      _ = (2 : ℝ) ^ (2 * σ - δ * (n : ℝ)) * ((2 : ℝ) ^ n) ^ N₀ := by rw [Real.rpow_add h2', h4]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    have hp : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    have h3 : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ (-(n : ℤ))) ^ N₀ := one_le_pow₀ (by linarith)
    calc (2 : ℝ) ^ (a * (((-(n : ℤ) : ℤ) : ℝ) + 1)) / (1 + (2 : ℝ) ^ (-(n : ℤ))) ^ N₀ ≤ (2 : ℝ) ^ (a * (((-(n : ℤ) : ℤ) : ℝ) + 1)) :=
          div_le_self (by positivity) h3
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le h2 ?_
          push_cast
          nlinarith [mul_nonneg hn (sub_nonneg.2 ha1)]

theorem main : DyadicProductSummable := by
  intro P _ σ c hσ hc
  set δ : ℝ := min σ 1 with hδ
  have hδ0 : 0 < δ := lt_min hσ one_pos
  set N₀ : ℕ := ⌈2 * σ⌉₊ + 1 with hN₀
  have hN : 2 * σ + 1 ≤ (N₀ : ℝ) := by
    rw [hN₀]; push_cast
    linarith [Nat.le_ceil (2 * σ)]
  refine ⟨N₀, ?_⟩
  set ρ : ℝ := (2 : ℝ) ^ (-δ) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set u : ℤ → ℝ := fun i => (2 : ℝ) ^ (2 * σ) * ρ ^ i.natAbs with hu
  have hgeo : Summable fun n : ℕ => (2 : ℝ) ^ (2 * σ) * ρ ^ n := (summable_geometric_of_lt_one hρ0.le hρ1).mul_left _
  have husum : Summable u := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa [hu] using hgeo
    · simpa [hu] using hgeo
  have hu0 : ∀ i, 0 ≤ u i := fun i => by positivity
  refine Summable.of_nonneg_of_le (fun j => Finset.prod_nonneg fun w _ => by positivity) (fun j => ?_) (summable_pi (P := P) u hu0 husum)
  refine Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_
  have h1 : (1 : ℝ) ≤ c w := by exact_mod_cast (hc w).1
  have h2 : (c w : ℝ) ≤ 2 := by exact_mod_cast (hc w).2
  refine bound σ δ (σ * c w) N₀ hδ0.le ?_ ?_ ?_ (j w)
  · calc δ ≤ σ := min_le_left _ _
      _ ≤ σ * c w := by nlinarith
  · nlinarith
  · have : δ ≤ 1 := min_le_right _ _
    nlinarith

end GeneralLinearForms.Proofs₂.IdeleIntegralSummability
