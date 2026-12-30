import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexReduction.Defs

open Finset Circuit
open Fintype (card piFinset)
open Matrix (vecCons vecTail)

namespace PlaneNet

open Weight

variable {I : Type} [Fintype I] {e c t n V : ℕ}

open Classical in
theorem sum_pow_card_le {S : Type} [Fintype S] (h : card S ≤ 2 ^ n) :
    ∑ K : I → Finset S, (2 ^ (n + 1) : ℝ)⁻¹ ^ ∑ i, #(K i) ≤ 2 ^ card I := by
  set δ : ℝ := (2 ^ (n + 1))⁻¹
  have sets : ∑ K : Finset S, δ ^ #K ≤ 2 :=
    calc _ = ∏ _ : S, (1 + δ) := by simp only [prod_one_add, prod_const, powerset_univ]
      _ ≤ Real.exp 2⁻¹ := by
        grw [Real.prod_one_add_le_exp_sum _ (by bound), sum_const, card_univ, h]
        simp [δ, field, pow_succ]
      _ ≤ 2 := by grw [Real.exp_bound_div_one_sub_of_interval] <;> norm_num
  calc _ = ∏ _ : I, ∑ K : Finset S, δ ^ #K := by simp only [Fintype.prod_sum, prod_pow_eq_pow_sum]
    _ ≤ _ := by grw [sets, prod_const, card_univ]

theorem norm_read_term_sub_le {τ : Exponent (c + 2)} {cap : Exponent c} {a k : ℕ} (sites : k ≤ τ 1)
    (large : vecTail (vecTail τ) ∈ Set.Icc 0 cap → V < τ 1 → n * τ 1 ≤ τ 0) (room : a + 2 ≤ n) :
    ‖read (vecCons ↑(n * V) (vecCons V cap)) (term τ) - read cap (forget (forget (term τ)))‖ ≤
      (2 ^ (a * k + V))⁻¹ := by
  rw [forget_dyadic, forget_dyadic]
  obtain high | low := le_or_gt ((a * k + V + 1 : ℕ) : ℤ) (τ 0)
  · grw [norm_sub_le, norm_read_dyadic_le high, norm_read_dyadic_le high]
    exact le_of_eq (by ring)
  have bound {j : ℤ} (hk : k ≤ j) (hV : V ≤ j) : τ 0 + j ≤ n * j :=
    calc _ ≤ a * k + V + j := by lia
      _ ≤ (a + 2 : ℕ) * j := by grw [hk, hV]; lia
      _ ≤ _ := by grw [room]; omega
  have few (within) : τ 1 ∈ Set.Icc (0 : ℤ) V := ⟨k.cast_nonneg.trans sites,
    not_lt.1 fun many => by linarith [bound sites many.le, large within many]⟩
  have halves (few : τ 1 ≤ V) : τ 0 ∈ Set.Icc 0 ↑(n * V) ∨ τ 0 ≤ 0 := by
    grind [bound (sites.trans few) le_rfl]
  rw [read_cons_dyadic fun within => halves (within.2 0),
    read_cons_dyadic fun within => .inl (few within), sub_self, norm_zero]
  positivity

theorem DiscModel.norm_valueModOne_sub_le {𝒟 : DiscModel e t (c + 4)} {x : I → _} {β M : ℕ} {w}
    (rewrites : Rewrites β M w (∏ i, 𝒟.value (x i))) (ht : 2 ≤ t) (hβ : t ^ 4 ≤ β)
    {cap : Exponent (c + 1)} (small : 2 * M * cap 1 + 3 * β * cap 0 ≤ β * V) :
    ‖𝒟.valueModOne (vecCons (cap 1) cap) V x - read cap w‖ ≤ 2 ^ card I / 2 ^ V := by
  classical
  let τ (K : I → _) := ∑ s ∈ univ.sigma K, 𝒟.exponent s.2
  let families := piFinset fun i => 𝒟.configurations (x i)
  have expand : ∏ i, 𝒟.value (x i) = ∑ K ∈ families, term (τ K) := by
    simp only [VertexModel.partitionFunction, prod_univ_sum, prod_term, τ, sum_sigma, families]
  let n := t ^ 4
  let cap' := vecCons (cap 1) cap
  have large {K} (hK : K ∈ families) (within : vecTail (vecTail (τ K)) ∈ Set.Icc 0 cap')
      (many : V < τ K 1) : n * τ K 1 ≤ τ K 0 := by
    have ⟨twos, ports, old⟩ : τ K 2 ≤ cap 1 ∧ τ K 3 ≤ cap 0 ∧ 0 ≤ τ K 4 :=
      ⟨within.2 0, within.2 1, within.1 2⟩
    have bound := calc 2 * β * τ K 1
      _ ≤ τ K 0 - τ K 4 + 2 * M * τ K 2 + 3 * β * τ K 3 :=
          le_of_sum_term_mem_fewVertices (expand ▸ rewrites.few) hK
      _ ≤ τ K 0 + β * τ K 1 := by grw [twos, ports, ← old, sub_zero, Int.add_assoc, small, many]
    grw [show n ≤ β from hβ] <;> lia
  let δ : ℝ := (2 ^ (n / 32 + 1))⁻¹
  have tiny (K) (hK : K ∈ families) : ‖read (vecCons ↑(n * V) (vecCons V cap')) (term (τ K)) -
      read cap' (forget (forget (term (τ K))))‖ ≤ δ ^ (∑ i, #(K i)) / 2 ^ V := by
    rw [← card_sigma, inv_pow, ← pow_mul, div_eq_mul_inv, ← mul_inv, ← pow_add]
    exact norm_read_term_sub_le (𝒟.card_le_sum_exponent ..) (large hK)
      (by grind [Nat.pow_le_pow_left ht 4])
  rw [← rewrites.forget_eq, ← read_cons_of_mem_twoAdic rewrites.counted le_rfl]
  calc _ ≤ ∑ K ∈ families, δ ^ (∑ i, #(K i)) / 2 ^ V := by
        simp only [valueModOne, expand, map_sum, ← sum_sub_distrib]
        exact norm_sum_le_of_le _ tiny
    _ ≤ _ := by grw [← sum_div, subset_univ families, sum_pow_card_le 𝒟.card_site]

end PlaneNet
