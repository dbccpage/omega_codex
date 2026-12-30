import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.IntermediateStatements
import Gln.ForMathlib.Compatibility.MemLp
namespace AbsoluteGrothendieck.LocalSteinbergForms.CupProductNonvanishing
noncomputable section
open Polynomial

theorem nz_le_sum {ι M : Type} [SeminormedAddCommGroup M] [IsUltrametricDist M]
    (s : Finset ι) (v : ι → M)
    (h : ∀ i ∈ s, ∀ j ∈ s, v i ≠ 0 → v j ≠ 0 → ‖v i‖ = ‖v j‖ → i = j) :
    ∀ j ∈ s, ‖v j‖ ≤ ‖∑ i ∈ s, v i‖ := by
  classical
  intro j hj
  by_cases hv : v j = 0
  · rw [hv, norm_zero]; exact norm_nonneg _
  have hS : j ∈ s.filter (fun i => v i ≠ 0) := Finset.mem_filter.2 ⟨hj, hv⟩
  rw [← Finset.sum_filter_ne_zero, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨j, hS⟩ ?_]
  · exact Finset.le_sup' (fun i => ‖v i‖) hS
  · intro a ha b hb hab heq
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    exact hab (h a ha.1 b hb.1 ha.2 hb.2 heq)

theorem nz_sum_lt {ι M : Type} [SeminormedAddCommGroup M] [IsUltrametricDist M] [Nonempty ι]
    (s : Finset ι) (v : ι → M) {C : ℝ} (hC : 0 < C) (h : ∀ i ∈ s, ‖v i‖ < C) :
    ‖∑ i ∈ s, v i‖ < C := by
  obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le s v
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hs, Finset.sum_empty, norm_zero]; exact hC
  · exact hle.trans_lt (h i (hi hs))

theorem nz_pow_val {K : Type} [Monoid K] {p : ℕ} [NeZero p] {z : K} (hz : z ^ p = 1) (u v : ZMod p) :
    z ^ (u + v).val = z ^ u.val * z ^ v.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (u.val + v.val) p, pow_add, pow_mul, hz, one_pow, mul_one]

theorem nz_norm_root {K : Type} [NormedField K] {n : ℕ} (hn : n ≠ 0) {z : K} (hz : z ^ n = 1) :
    ‖z‖ = 1 := by
  have h : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 h

theorem nz_root_near {K : Type} [NormedField K] [IsAlgClosed K] {n : ℕ} (hn : 0 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) {r : ℝ} (hr : 0 < r) (x : K) (hx : ‖x‖ ≤ r ^ n) :
    ∃ α : K, α ^ n = 1 - x ∧ ‖α - 1‖ ≤ r := by
  classical
  obtain ⟨α0, h0⟩ := IsAlgClosed.exists_pow_nat_eq (1 - x) hn
  have hprod : α0 ^ n - 1 = ∏ z ∈ nthRootsFinset n (1 : K), (α0 - z) := by
    have := congrArg (Polynomial.eval α0) (X_pow_sub_one_eq_prod hn hζ)
    simpa [Polynomial.eval_prod] using this
  obtain ⟨z, hz, hzr⟩ : ∃ z ∈ nthRootsFinset n (1 : K), ‖α0 - z‖ ≤ r := by
    by_contra hc
    push Not at hc
    have hne : (nthRootsFinset n (1 : K)).Nonempty := ⟨ζ, (mem_nthRootsFinset hn 1).2 hζ.pow_eq_one⟩
    have hlt := Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => hr) hc hne
    rw [Finset.prod_const, hζ.card_nthRootsFinset, ← norm_prod, ← hprod, h0,
      show (1 : K) - x - 1 = -x by ring, norm_neg] at hlt
    exact absurd hx (not_le.2 hlt)
  have hz1 : z ^ n = 1 := (mem_nthRootsFinset hn 1).1 hz
  have hzn : ‖z‖ = 1 := nz_norm_root hn.ne' hz1
  have hz0 : z ≠ 0 := by rintro rfl; simp at hzn
  refine ⟨α0 * z⁻¹, by rw [mul_pow, inv_pow, hz1, inv_one, mul_one, h0], ?_⟩
  rw [show α0 * z⁻¹ - 1 = (α0 - z) * z⁻¹ by field_simp, norm_mul, norm_inv, hzn, inv_one, mul_one]
  exact hzr

end
end AbsoluteGrothendieck.LocalSteinbergForms.CupProductNonvanishing
