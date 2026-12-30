import Gln.GaussianModel.AllRanks.SmallDirections.WeilDivisorPoles
import Gln.GaussianModel.RankTwo.Planes.Polynomials.AdmissibleRing
namespace Grand.Theta
open GaussianFoundations Maass RankTwoForms.Planes Filter Topology Polynomial Finset Weil Real
open GaussianFoundations.Motives (Qbar)
variable {K α : Type} [Field K] {S : Finset α} {c : α → K}

theorem abv_coeff_prod_le (v : AbsoluteValue K ℝ) {z : ℝ} (p : 0 < z) (m : α → ℕ) {b : α → ℝ}
    (h : ∀ t ∈ S, z + v (c t) ≤ b t ∨ IsNonarchimedean v ∧ z ≤ b t ∧ v (c t) ≤ b t) :
    ∀ j, v ((∏ t ∈ S, (X + C (c t)) ^ m t).coeff j) * z ^ j ≤ ∏ t ∈ S, b t ^ m t := by
  induction S using Finset.cons_induction with
  | empty => rintro (_ | j) <;> simp [coeff_one]
  | cons t S _ ih =>
    rw [forall_mem_cons] at h
    simp only [prod_cons]
    induction m t with
    | zero => simpa using ih h.2
    | succ k ih =>
      simp only [pow_succ', mul_assoc]
      generalize (X + C (c t)) ^ k * _ = q, b t ^ k * _ = B at ih
      have B0 : 0 ≤ B := le_trans (by positivity) (ih 0)
      rintro (_ | j)
      · simpa using mul_le_mul (h.1.elim (fun h => by linarith) (·.2.2) : v (c t) ≤ b t) (ih 0) (by positivity) (by have := v.nonneg (c t); grind)
      have h₁ : v (q.coeff j) * z ^ (j + 1) ≤ z * B := by grw [← ih j]; exact le_of_eq (by ring)
      have h₂ : v (c t * q.coeff (j + 1)) * z ^ (j + 1) ≤ v (c t) * B := by grw [map_mul, mul_assoc, ih]
      rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
      obtain l | ⟨u, l, l'⟩ := h.1
      · grw [v.add_le, add_mul, h₁, h₂, ← l, add_mul]
      · grw [u _ _, max_mul_of_nonneg _ _ (by positivity), h₁, h₂, l', l, max_self]

variable [NumberField K] {τ : Scale} {e : K →+* Qbar} {D : Weil.Divisor K} {m : α → τ → ℕ} {a : α → ℝ} {κ u : ℝ} {j : τ → ℕ}

theorem poles_coeff (r : ∀ t ∈ S, (Width.N τ).Ratio (m t) (a t)) (p : 0 ≤ D) (l : ∀ t ∈ S, |logs (c t)| ≤ D) (u0 : 0 ≤ u)
    (le : ∀ᶠ i in τ.𝒰, j i ≤ κ * τ.N i) : Poles e (∑ t ∈ S, a t • logs (c t) + (κ • D + ((∑ t ∈ S, a t) * exp (-u) + κ * u) • Weil.infty K))
      fun i => (∏ t ∈ S, (X + C (e (c t))) ^ m t i).coeff (j i) := by
  refine ⟨(IsPoly.prod fun t h => .pow (add_mem X_mem_powerRing (by simp)) (Width.short_of_ratio _ (r t h))).coeffs j, fun v y lt => ?_⟩
  let b (t) := logs (c t) v + exp (-u) * Weil.infty K v
  let z := D v + u * Weil.infty K v
  have z0 : 0 ≤ z := add_nonneg (p v) (mul_nonneg u0 (Weil.infty_nonneg v))
  have lim := (tendsto_finsetSum S fun t h => (r t h).mul_const (b t)).add_const (κ * z)
  filter_upwards [le, lim.eventually_le_const (lt_of_eq_of_lt (by
    simp only [b, z, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, ← sum_mul]; ring) lt)] with i le h
  refine ⟨(∏ t ∈ S, (X + C (c t)) ^ m t i).coeff (j i), by simp [← coeff_map, Polynomial.map_prod], ?_⟩
  have key := abv_coeff_prod_le (S := S) (c := c) (abv v) (exp_pos (-z)) (m · i) (b := fun t => exp (b t)) (fun t h => by
    have h₁ : abv v (c t) ≤ exp (logs (c t) v) := abv_le_exp.2 fun _ => le_rfl
    have h₂ : -D v ≤ logs (c t) v := neg_le_of_abs_le (l t h v)
    obtain σ | 𝔭 := v
    · left; simp only [z, b, infty_inl, mul_one, neg_add]
      grw [h₁, h₂, exp_add, exp_add, ← add_one_le_exp (exp (-u)), mul_add_one]
    · exact .inr ⟨ultra 𝔭, by simpa [z, b] using h₂, by simpa [b] using h₁⟩) (j i)
  simp only [← exp_nat_mul, ← exp_sum, ← le_div_iff₀ (exp_pos _), ← exp_sub] at key
  refine key.trans (exp_le_exp.2 ?_)
  have N0 : (0 : ℝ) < τ.N i := mod_cast τ.N_pos i
  grw [← h, mul_neg, sub_neg_eq_add, le, add_mul, sum_mul, mul_right_comm κ]
  exact add_le_add (sum_le_sum fun t _ => le_of_eq (by simp [field])) le_rfl

end Grand.Theta
