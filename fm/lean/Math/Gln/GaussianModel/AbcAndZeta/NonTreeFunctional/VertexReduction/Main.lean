import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexReduction.PatchReplacement
import Gln.GaussianModel.AbcAndZeta.NonTreeFunctional.VertexReduction.Truncation

open Finset Circuit
open Fintype (card)
open Matrix (vecCons)

namespace PlaneNet

open Weight Tensor VertexModel

variable {I : Type} [Fintype I] {e c t E V : ℕ}

theorem DiscModel.read_patchValue_eq {r : ℕ} (𝒟 : DiscModel e t c) {cap : Exponent c}
    (sites : cap 1 = V) (legs : card I * (e + 1) ≤ E) (x : I → _) :
    read (vecCons (8 * V / 2 ^ r + E : ℕ) cap) (∏ i, 𝒟.patchValue r (x i)) =
      read cap (∏ i, 𝒟.value (x i)) := by
  classical
  choose cut cut_le divided using fun i => exists_partitionFunction_patchModel_eq (g := r)
    (Weight (c + 1)) 𝒟.formsDiscs 𝒟.length_le (constantString ∘ x i)
  set G := 2 ^ r
  have marked (i) : 𝒟.patchValue r (x i) = ∑ S ∈ 𝒟.configurations (x i),
      (∏ s ∈ S, extend (𝒟.table s)) * firstVariable ^ cut i S :=
    divided i (extend <| 𝒟.table ·) _
  simp only [marked, DiscModel.value, partitionFunction, prod_univ_sum, map_sum]
  refine sum_congr rfl fun K hK => ?_
  let τ := ∑ s ∈ univ.sigma K, 𝒟.exponent s.2
  let ℓ := ∑ i, cut i (K i)
  have plain_term : ∏ i, ∏ s ∈ K i, 𝒟.table s = term τ := by rw [prod_sigma', prod_term]
  have marked_term : ∏ i, (∏ s ∈ K i, extend (𝒟.table s)) * firstVariable ^ cut i (K i) =
      dyadic (τ 0) (vecCons ℓ τ) :=
    calc _ = extend (∏ i, ∏ s ∈ K i, 𝒟.table s) * firstVariable ^ ℓ := by
          simp only [prod_mul_distrib, map_prod, prod_pow_eq_pow_sum, ℓ]
      _ = _ := by rw [plain_term, extend_dyadic_mul_firstVariable_pow]
  have few_ports (within : τ ∈ Set.Icc 0 cap) : ℓ ≤ 8 * V / G + E := by
    have few_sites : ∑ i, #(K i) ≤ V := by
      grind [card_sigma, 𝒟.card_le_sum_exponent (univ.sigma K) (·.2), within.2 1]
    rw [← Nat.add_mul_div_left _ _ r.two_pow_pos, Nat.le_div_iff_mul_le r.two_pow_pos]
    calc ℓ * G = ∑ i, G * cut i (K i) := by rw [mul_comm, mul_sum]
      _ ≤ ∑ i, (8 * #(K i) + G * (e + 1)) :=
          sum_le_sum fun i _ => cut_le i _ (Fintype.mem_piFinset.1 hK i)
      _ = 8 * ∑ i, #(K i) + G * (card I * (e + 1)) := by
          simp [sum_add_distrib, mul_sum, mul_left_comm]
      _ ≤ 8 * V + G * E := by gcongr
  have kept : read (vecCons (8 * V / G + E : ℕ) cap) (dyadic (τ 0) (vecCons ℓ τ)) =
      read cap (term τ) :=
    read_cons_dyadic fun within => .inl ⟨Nat.cast_nonneg ℓ, Int.ofNat_le.2 (few_ports within)⟩
  rw [marked_term, plain_term, kept]

theorem eventually_reducesVertices_mul {O : Type} [NormedDomain O]
    (h : ¬HasNonTreeFunctional O) {g : ℕ} (hg : 2 ≤ g) : ∀ᶠ t in Filter.atTop, ∀ {g₀ t₀ : ℕ},
      ReducesVertices g₀ t₀ t → ReducesVertices (g₀ * g) t₀ (16 * t) := by
  let G := 2 ^ (65536 * g)
  have gain : 65536 * g ≤ G := Nat.lt_two_pow_self.le
  obtain ⟨M, le_M, rewrite⟩ := DiscModel.eventually_exists_rewrite (65536 * g) h
  filter_upwards [rewrite, Filter.eventually_ge_atTop 2] with t rewrite ht g₀ t₀ old V
  obtain ⟨c, hc, cap, old⟩ := old (g * V)
  let n := t ^ 4
  let ports := 8 * (g * V) / G + V / 4
  let cap' := vecCons ↑ports (vecCons ↑(n * (g * V)) (vecCons ↑(g * V) cap))
  let β := M * (G * n)
  have small : 2 * M * (n * (g * V)) + 3 * β * ports ≤ β * V := by
    have ports_le : G * ports ≤ 8 * (g * V) + G * (V / 4) := by
      grw [mul_add, Nat.mul_div_le]
    calc _ = M * n * (2 * (g * V) + 3 * (G * ports)) := by ring
      _ ≤ M * n * (26 * g * V + 3 * (G * (V / 4))) := by
          gcongr M * n * ?_
          linarith
      _ ≤ M * n * (G * V) := by
          gcongr
          nlinarith only [gain, Nat.div_mul_le_self V 4]
      _ = β * V := by ring
  have le_β := calc (16 * t) ^ 4
    _ = 1 * (65536 * n) := by ring
    _ ≤ M * (G * n) := by gcongr <;> omega
  refine ⟨c + 4, by omega, vecCons (cap' 1) cap', fun I _ e 𝒟₀ legs => ?_⟩
  have fewer : V + 1 ≤ g * V := by nlinarith only [hg, legs.pos]
  obtain ⟨𝒟, near⟩ := old I 𝒟₀ (by omega)
  obtain ⟨𝒟', rewrites⟩ := rewrite 𝒟 hc
  refine ⟨𝒟', fun x => ?_⟩
  let ε : ℝ := 2 ^ card I / 2 ^ V
  have divided : read cap' (∏ i, 𝒟.patchValue _ (x i)) = 𝒟.valueModOne cap (g * V) x :=
    𝒟.read_patchValue_eq rfl (by omega) x
  have new_error :
      ‖𝒟'.valueModOne (vecCons (cap' 1) cap') V x - 𝒟.valueModOne cap (g * V) x‖ ≤ ε := by
    rw [← divided]
    exact 𝒟'.norm_valueModOne_sub_le (.prod fun i => rewrites (x i)) (by omega) le_β
      (cap := cap') (Int.ofNat_le.2 small)
  have old_error : ‖𝒟.valueModOne cap (g * V) x - 𝒟₀.valueModOne ![] (g₀ * g * V) x‖ ≤ ε :=
    calc _ ≤ 2 * (2 ^ card I / 2 ^ (g * V) : ℝ) := mul_assoc g₀ g V ▸ near x
      _ ≤ 2 * (2 ^ card I / 2 ^ (V + 1) : ℝ) := by gcongr; exact one_le_two
      _ = 2 ^ card I / 2 ^ V := by field
  calc _ ≤ ε + ε := (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add new_error old_error)
    _ = 2 * ε := (two_mul ε).symm

end PlaneNet
