import Gln.GaussianModel.AllRanks.CountingFunctions.Sizes

noncomputable section
namespace Grand.Count
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {X E : Sys Ω} {N A K K' : Ω.Sub Unit} {R U u v v' q : ℝ} {J : ℕ}

theorem layer_le (r : k.Rich) (i : IsMinimiser k v N A K) (i' : IsMinimiser k v' N A K') (le : K' ≤ K) (e : E.Over k ⊤) (size : E.size ≤ R * E.rank) :
    exc K (A ⊔ K') * (R * v - (sys K (A ⊔ K') * E).hull k (R * v)) ≤ exc N A * (R * (sys N A).hull k v - (sys N A * E).hull k (R * v)) ∧
    ∀ (Z : Sys Ω) Λ, Z.Over k ⊤ → R * v ≤ Λ → exc K (A ⊔ K') * ((sys K (A ⊔ K') * E * Z).hull k Λ - R * v') ≤
      exc N A * ((sys N A * E * Z).hull k Λ - (sys N A * E).hull k Λ + (R * (sys N A).hull k v - (sys N A * E).hull k (R * v))) := by
  have n := i.source
  have R0 : 0 ≤ R := nonneg_of_mul_nonneg_left ((size_nonneg E).trans size) e.pos
  have l := mul_nonneg R0 i.nonneg
  have sub {C Λ} (c : k C) (l : 0 ≤ Λ) : exc N A * (sys N A * E).hull k Λ ≤ exc C A * (sys C A * E).hull k Λ + R * exc N C := by
    rw [Sys.excess_mul_hull_mul n e l, Sys.excess_mul_hull_mul c e l, div_add' _ _ _ e.pos.ne']
    have := exc_nonneg N C
    exact div_le_div_of_nonneg_right (by linear_combination Sys.raw_mul_le_add_excess (k := k) l N C A E + exc N C * size) e.pos.le
  have cost : exc N A * (sys N A).hull k v = exc N K + v * exc K A := by
    simpa [i.eq] using Sys.rank_mul_hull (X := sys N A) (Sys.source_mem_sys.2 n) i.nonneg
  refine ⟨by linear_combination Sys.deficit_mul_quot i.mem e l (le_sup_left (a := A) (b := K')) + sub i.mem l - R * cost, fun Z Λ z big => ?_⟩
  have l' := l.trans big
  have more {C t} (c : k C) (A) (l : 0 ≤ t) (h : t ≤ Λ) : exc C A * (sys C A * E).hull k t ≤ exc C A * (sys C A * E * Z).hull k Λ :=
    mul_le_mul_of_nonneg_left ((Sys.hull_mono l h).trans (Sys.hull_le_mul r (Sys.source_mem_mul (Sys.source_mem_sys.2 c) e.source) z l')) (by simp)
  have a := Sys.hull_mul_add_quot i.mem n (e.mul z) l' i.le A
  have b := Sys.hull_mul_add_quot i'.mem i.mem (e.mul z) l' le A
  simp only [← mul_assoc _ E Z] at a b
  linear_combination a + b + more i'.mem A l' le_rfl + more n (A ⊔ K) l big + sub i'.mem l' + Sys.deficit_mul_quot n e l (le_sup_left (a := A) (b := K)) -
    R * cost + R * i'.cost_minimiser_excess_add_le i.mem - R * v * exc_sup_eq_sub_of_le i.le A - R * v' * exc_sup_eq_sub_of_le le A

theorem exists_layer (r : k.Rich) (H : Sizes k) (x : X.Over k ⊤) (U0 : 0 < U) (u0 : 0 < u) (q1 : 1 ≤ q) (lo : 3 / 4 ≤ X.hull k (4 * u * U) / (4 * u * U))
    (hi : X.hull k (q ^ J * u * U) / (q ^ J * u * U) ≤ 1 / 4) :
    ∃ j < J, ∃ P : Sys Ω, P.Over k ⊤ ∧ (∀ T ≥ 0, H.tilt P T ≤ 4 * J * H.tilt X T) ∧
      ∀ (E : Sys Ω) V θ, E.Over k ⊤ → 0 < V → 0 ≤ θ → E.size ≤ V / U * E.rank → X.hull k (q ^ j * u * U) / U ≤ (X * E).hull k (q ^ j * u * V) / V + θ →
        (q ^ j * u - 4 * J * θ) * V ≤ (P * E).hull k (q ^ j * u * V) ∧ ∀ (Z : Sys Ω) Λ, Z.Over k ⊤ → q ^ j * u ≤ Λ →
          (X * E * Z).hull k (Λ * V) / V ≤ (X * E).hull k (Λ * V) / V + θ → (P * E * Z).hull k (Λ * V) ≤ (q * (q ^ j * u) + 8 * J * θ) * V := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, -, p⟩ := Sys.over_sys.1 x
  let K (j : ℕ) := minimiser k (q ^ j * u * U) N A
  have i (j : ℕ) : IsMinimiser k (q ^ j * u * U) N A (K j) := isMinimiser n (by positivity) A
  rw [Sys.hull_sys, div_div] at lo hi
  rw [le_div_iff₀ (by positivity)] at lo
  rw [div_le_iff₀ (by positivity)] at hi
  have first : exc N A / 2 ≤ exc (K 0) A := le_of_mul_le_mul_right (a := 4 * u * U) (by
    linear_combination lo + (i 0).tangent (Λ' := 4 * u * U) (by positivity) + unnormalisedHull_le_mul (A := A) n (i 0).nonneg + u * U * exc_nonneg (K 0) A) (by positivity)
  have last : exc (K J) A ≤ exc N A / 4 := le_of_mul_le_mul_right (a := q ^ J * u * U) (by linear_combination hi + (i J).mul_share_le) (by positivity)
  obtain ⟨j, m, big⟩ : ∃ j ∈ range J, exc N A ≤ 4 * J * (exc (K j) A - exc (K (j + 1)) A) := by
    refine exists_le_of_sum_le (nonempty_range_iff.2 (by rintro rfl; linarith)) ?_
    rw [← mul_sum, sum_range_sub' fun j => exc (K j) A, sum_const, card_range, nsmul_eq_mul]
    linear_combination (4 * J : ℝ) * (first + last)
  have le : K (j + 1) ≤ K j := minimiser_mono n n (i j).nonneg (by gcongr; omega) le_rfl le_rfl
  rw [← exc_sup_eq_sub_of_le le] at big
  have share {a b : ℝ} (b0 : 0 ≤ b) (h : exc (K j) (A ⊔ K (j + 1)) * a ≤ exc N A * b) : a ≤ 4 * J * b := by
    obtain a0 | a0 := le_total a 0
    · exact a0.trans (by positivity)
    · exact le_of_mul_le_mul_left (by linear_combination a * big + (4 * J : ℝ) * h) p
  refine ⟨j, mem_range.1 m, sys (K j) (A ⊔ K (j + 1)), Sys.over_sys.2 ⟨(i j).mem, trivial, pos_of_mul_pos_right (p.trans_le big) (by positivity)⟩,
    fun T l => share (H.tilt_nonneg _ l) ?_, fun E V θ e V0 θ0 size gap => ?_⟩
  · have z (C A : Ω.Sub Unit) := mul_nonneg (exc_nonneg C A) (H.tilt_nonneg (sys C A) l)
    linarith [H.tilt_pieces n (i j).mem (i j).le A l, H.tilt_pieces (i j).mem (i _).mem le A l, z N (A ⊔ K j), z (K (j + 1)) A]
  obtain ⟨a, b⟩ := layer_le r (i j) (i (j + 1)) le e size
  have eq (y : ℝ) : V / U * (y * U) = y * V := by field_simp
  simp only [eq] at a b
  replace gap : V / U * (sys N A).hull k (q ^ j * u * U) - (sys N A * E).hull k (q ^ j * u * V) ≤ θ * V := by
    rw [← sub_le_iff_le_add, le_div_iff₀ V0] at gap; linear_combination gap
  refine ⟨by linarith [share (by positivity) (a.trans (mul_le_mul_of_nonneg_left gap p.le))], fun Z Λ z l diff => ?_⟩
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ V0] at diff
  linear_combination share (by positivity) ((b Z (Λ * V) z (by gcongr ?_ * _)).trans (mul_le_mul_of_nonneg_left (add_le_add diff gap) p.le))

end Grand.Count
