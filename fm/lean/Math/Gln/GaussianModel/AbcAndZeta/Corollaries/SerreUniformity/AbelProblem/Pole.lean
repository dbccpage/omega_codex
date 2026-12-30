import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.AbelProblem.Series
import Gln.ForMathlib.Modular.Functions.LineUnit
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Matrix Modular Finset Real
open scoped MatrixGroups

namespace SerreUniformityTheory

theorem sum_mul_exp_neg_le {x : ℝ} (hx : 0 < x) (s : Finset ℕ) :
    ∑ d ∈ s, d * exp (-x * d) ≤ 2 / x ^ 2 :=
  calc _ ≤ exp (-x) / (1 - exp (-x)) ^ 2 := by
        simpa only [← exp_nat_mul, mul_comm] using sum_le_hasSum s (fun d _ ↦ by positivity)
          (hasSum_coe_mul_geometric_of_norm_lt_one (r := exp (-x)) (by simpa))
    _ = 2 / (2 * (exp x + exp (-x) - 2)) := by
        rw [Real.exp_neg, ← inv_div, ← inv_div _ 2, _root_.inv_inj]
        field
    _ ≤ _ := by
        gcongr
        linarith [quadratic_le_exp_of_nonneg hx.le, add_one_le_exp (-x)]

noncomputable def lambertTerm (T : ℝ) (a d : ℕ) : ℝ := d * exp (-2 * π * (a * d) / T)

theorem sum_sum_lambertTerm_le {T : ℝ} (hT : 0 < T) {s : Finset ℕ} (pos : ∀ a ∈ s, 0 < a)
    (t : Finset ℕ) : ∑ a ∈ s, ∑ d ∈ t, lambertTerm T a d ≤ T ^ 2 / 2 :=
  calc _ ≤ ∑ a ∈ s, 1 / (a : ℝ) ^ 2 * (T ^ 2 / 2 / π ^ 2) := sum_le_sum fun a ha ↦ by
        convert! sum_mul_exp_neg_le (x := 2 * π * a / T) (by positivity [pos a ha]) t using 1
        · refine sum_congr rfl fun _ _ ↦ ?_
          unfold lambertTerm
          ring_nf
        · field
    _ ≤ _ := by
        grw [← sum_mul, sum_le_hasSum _ (fun _ _ ↦ by positivity) hasSum_zeta_two,
          div_le_self (b := 6) (by positivity) (by norm_num)]
        simp [field]

variable {p n : ℕ} [Fact p.Prime] {ψ : MatMod p}

section Families

variable {T : ℝ} (hT : 0 < T) {ι : Type*} {s : Finset ι} {a d : ι → ℕ}
include hT

theorem sum_lambertTerm_le {κ : Type*} [Fintype κ] (label : ι → κ) (k l : ℕ) [NeZero k] [NeZero l]
    (le : ∀ i ∈ s, k ≤ a i ∧ l ≤ d i) (injOn : Set.InjOn (fun i ↦ (label i, a i / k, d i / l)) s) :
    ∑ i ∈ s, lambertTerm T (a i) (d i) ≤ Fintype.card κ * (T ^ 2 / (k ^ 2 * l)) := by
  classical
  obtain ⟨hk, hl⟩ := And.intro (NeZero.pos k) (NeZero.pos l)
  have term_le (i) (hi : i ∈ s) :
      lambertTerm T (a i) (d i) ≤ 2 * l * lambertTerm (T / (k * l)) (a i / k) (d i / l) := by
    have upper : d i ≤ 2 * l * (d i / l) := by
      nlinarith [Nat.div_pos (le i hi).2 hl, Nat.lt_mul_div_succ (d i) hl]
    have lower : k * (a i / k) * (l * (d i / l)) ≤ a i * d i := by
      grw [Nat.mul_div_le, Nat.mul_div_le]
    grw [lambertTerm, neg_mul, neg_mul, neg_div, ← Nat.cast_mul, ← lower, upper]
    exact le_of_eq (by push_cast [lambertTerm, div_div_eq_mul_div]; ring_nf)
  calc _ ≤ ∑ _ : κ, ∑ A ∈ s.image (a · / k), ∑ D ∈ s.image (d · / l),
          2 * l * lambertTerm (T / (k * l)) A D := by
        simp only [← sum_product']
        exact sum_le_sum_of_injOn _ injOn (by grind) term_le fun _ _ _ ↦ by
          unfold lambertTerm
          positivity
    _ ≤ ∑ _ : κ, 2 * l * ((T / (k * l)) ^ 2 / 2) := by
        simp only [← mul_sum]
        grw [sum_sum_lambertTerm_le (by positivity)
          (forall_mem_image.2 fun i hi ↦ Nat.div_pos (le i hi).1 hk)]
    _ = _ := by simp [field]

variable (ψ) in
def triangularExcess : ℕ := if ψ 1 0 ≠ 0 ∨ ψ 0 0 = 0 ∧ ψ 1 1 ≠ 0 then 1 else p

variable {b : ι → ZMod p} (pos : ∀ i ∈ s, 1 ≤ a i ∧ 1 ≤ d i)
  (distinct : Set.InjOn (fun i ↦ (b i, a i, d i)) s)
include pos distinct

theorem sum_lambertTerm_le_of_orthogonal
    (orthogonal : ∀ i ∈ s, detPairing !![a i, b i; 0, d i] ψ = 0) :
    ∑ i ∈ s, lambertTerm T (a i) (d i) ≤ triangularExcess ψ * T ^ 2 := by
  have linear (i) (hi : i ∈ s) : a i * ψ 1 1 + d i * ψ 0 0 = b i * ψ 1 0 := by
    simpa [detPairing_fin_two, sub_eq_zero] using orthogonal i hi
  unfold triangularExcess
  split_ifs with transversal
  · by_cases lower : ψ 1 0 = 0
    ·
      have dvd (i) (hi : i ∈ s) : p ∣ a i := by grind [ZMod.natCast_eq_zero_iff]
      grw [sum_lambertTerm_le hT b p 1 (by grind [→ Nat.le_of_dvd])
        (by grind [Set.InjOn, Nat.div_left_inj])]
      simp [field, Nat.cast_inv_le_one]
    ·
      simpa using sum_lambertTerm_le hT (fun _ ↦ ()) 1 1 pos (by grind [Set.InjOn])
  ·
    simpa using sum_lambertTerm_le hT b 1 1 pos (by simpa)

theorem sum_lambertTerm_le_of_eq_smul
    (multiple : ∀ i ∈ s, ∃ t : ZMod p, !![(a i : ZMod p), b i; 0, d i] = t • ψ) :
    ∑ i ∈ s, lambertTerm T (a i) (d i) ≤ triangularExcess ψ * (2 * T ^ 2 / p ^ 2 + p) := by
  obtain ⟨t, entries⟩ : ∃ t : ι → ZMod p, ∀ i ∈ s,
      (a i = t i * ψ 0 0 ∧ b i = t i * ψ 0 1) ∧ 0 = t i * ψ 1 0 ∧ d i = t i * ψ 1 1 := by
    choose! t ht using multiple
    exact ⟨t, by simpa [← Matrix.ext_iff] using ht⟩
  have determined : Set.InjOn (fun i ↦ (t i, a i / p, d i / p)) s := by
    have ext {v w : ℕ} (div : v / p = w / p) (mod : (v : ZMod p) = w) : v = w :=
      Nat.ext_div_modEq div ((ZMod.natCast_eq_natCast_iff ..).1 mod)
    exact fun i hi j hj eq ↦ distinct hi hj (by grind)
  have le_of_zero (i) (hi : i ∈ s) (zero : (a i : ZMod p) = 0) : p ≤ a i :=
    Nat.le_of_dvd (pos i hi).1 ((ZMod.natCast_eq_zero_iff ..).1 zero)
  unfold triangularExcess
  split_ifs with transversal
  ·
    have le (i) (hi : i ∈ s) : p ≤ a i ∧ 1 ≤ d i := by grind
    have t_eq (i) (hi : i ∈ s) : t i = d i / ψ 1 1 := by grind
    grw [← le_add_of_nonneg_right (by positivity), ← one_le_two (α := ℝ)]
    simpa using sum_lambertTerm_le hT (fun _ ↦ ()) p 1 le
      fun i hi j hj eq ↦ determined hi hj (by grind)
  have wide : ∑ i ∈ s with p ≤ a i, lambertTerm T (a i) (d i) ≤ p * (T ^ 2 / p ^ 2) := by
    simpa using sum_lambertTerm_le hT t p 1 (s := {i ∈ s | p ≤ a i}) (by grind)
      (by grind [Set.InjOn])
  set s' := {i ∈ s | ¬p ≤ a i}
  have t_eq (i) (hi : i ∈ s') : t i = a i / ψ 0 0 := by grind
  have narrow : Set.InjOn (fun i ↦ (a i, d i / p)) s' := fun i hi j hj eq ↦
    determined (mem_of_mem_filter i hi) (mem_of_mem_filter j hj) (by grind)
  have high : ∑ i ∈ s' with p ≤ d i, lambertTerm T (a i) (d i) ≤ T ^ 2 / p := by
    simpa using sum_lambertTerm_le hT (fun _ ↦ ()) 1 p (s := {i ∈ s' | p ≤ d i}) (by grind)
      (by grind [Set.InjOn])
  have few : #{i ∈ s' | ¬p ≤ d i} ≤ #(range p) :=
    card_le_card_of_injOn a (fun i ↦ by grind) (by grind [Set.InjOn, Nat.div_eq_of_lt])
  have small (i) (hi : i ∈ {i ∈ s' | ¬p ≤ d i}) : lambertTerm T (a i) (d i) ≤ p := by
    grw [lambertTerm, exp_le_one_iff.2 (by simp [neg_div]; positivity), mul_one,
      show d i ≤ p by grind]
  calc _ ≤ p * (T ^ 2 / p ^ 2) + (T ^ 2 / p + p * p) := by
        grw [← sum_filter_add_sum_filter_not s (p ≤ a ·), wide,
          ← sum_filter_add_sum_filter_not s' (p ≤ d ·), high, sum_le_card_nsmul _ _ _ small,
          nsmul_eq_mul, few, card_range]
    _ = _ := by field [NeZero.ne p]

end Families

theorem exists_mul_triangularExcess_le_lineUnitOrder (hψ : ψ ≠ 0) : ∃ v ≠ 0, ∀ g : MatMod p,
    p * triangularExcess (g * ψ) ≤ lineUnitOrder (g *ᵥ v) + 2 * p := by
  obtain ⟨v, hv, transversal⟩ :
      ∃ v ≠ 0, ∀ g : MatMod p, (g *ᵥ v) 1 ≠ 0 → triangularExcess (g * ψ) = 1 := by
    by_cases! first : ψ.col 0 ≠ 0
    · exact ⟨ψ.col 0, first, fun g lower ↦ if_pos (.inl lower)⟩
    have second : ψ.col 1 ≠ 0 := fun second ↦ hψ (ext_col (Fin.forall_fin_two.2 ⟨first, second⟩))
    exact ⟨ψ.col 1, second, fun g lower ↦
      if_pos (.inr ⟨show (g *ᵥ ψ.col 0) 0 = 0 by simp [first], lower⟩)⟩
  refine ⟨v, hv, fun g ↦ ?_⟩
  unfold lineUnitOrder
  split_ifs with lower
  ·
    grw [triangularExcess, ite_le_sup, sup_of_le_right NeZero.one_le]
    linarith [p.cast_nonneg (α := ℤ)]
  · rw [transversal _ lower]
    omega

theorem sum_mul_lambertTerm_le {T B : ℝ} (pos : 0 < T) (le : T ≤ p ^ 2) {ι : Type*} {s : Finset ι}
    {a d : ι → ℕ} (bound : ∑ i ∈ s, lambertTerm (2 * T) (a i) (d i) ≤ B) :
    ∑ i ∈ s, (p ^ 2 + a i * d i) * lambertTerm T (a i) (d i) ≤ p ^ 2 * B := by
  have p_pos := NeZero.pos p
  have factor (i) : (p ^ 2 + a i * d i : ℝ) ≤ p ^ 2 * exp (π * (a i * d i) / T) := by
    grw [← add_one_le_exp, le, ← two_le_pi, ← one_le_two (α := ℝ)]
    exact le_of_eq (by field)
  grw [← bound, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  unfold lambertTerm
  grw [factor, mul_assoc, mul_left_comm (exp _), ← exp_add]
  exact le_of_eq (by ring_nf)

namespace HeckeRelation

variable (F : HeckeRelation n ψ)

theorem sum_mul_graphMultiplicity_le (g : SL(2, ZMod p)) :
    2 * ∑ x ∈ F.diagonals, (p ^ 2 + x.1 * x.2) * ∑ b, x.2 * F.graphMultiplicity g x.1 x.2 b ≤
      p ^ 2 * (F.N * (p * triangularExcess (g.1 * ψ))) := by
  obtain ⟨p_pos, n_pos⟩ := And.intro (NeZero.pos p) F.one_le
  set χ := g.1 * ψ with hχ
  let I := F.diagonals ×ˢ univ (α := ZMod p)
  let X (i : (ℕ × ℕ) × ZMod p) : MatMod p := !![i.1.1, i.2; 0, i.1.2]
  let term (T : ℝ) (i : (ℕ × ℕ) × ZMod p) := (p ^ 2 + i.1.1 * i.1.2) * lambertTerm T i.1.1 i.1.2
  let T : ℝ := p ^ 2 / n ^ 2
  let S₀ := ∑ i ∈ I with detPairing (X i) χ = 0, term (n ^ 2) i
  let S₁ := ∑ i ∈ I with ∃ t : ZMod p, X i = t • χ, term T i
  have weight_eq (Y : MatMod p) (m : ℝ) : isogenyWeight ψ n (g⁻¹.1 * Y) m =
      (if detPairing Y χ = 0 then exp (-2 * π * m / n ^ 2) else 0) +
        n ^ 4 / p * if ∃ t : ZMod p, Y = t • χ then exp (-2 * π * m / T) else 0 := by
    rw [isogenyWeight, hyperplaneLineIndicator, sum_ite_eq_smul F.ne_zero]
    simp only [detPairing_inv_mul, inv_mul_eq_smul_iff, ← hχ]
    simp [decayWeights, T, div_div_eq_mul_div]
  have weights : ∑ i ∈ I, (p ^ 2 + i.1.1 * i.1.2) *
      (i.1.2 * isogenyWeight ψ n (g⁻¹.1 * X i) (i.1.1 * i.1.2 : ℕ)) = S₀ + n ^ 4 / p * S₁ := by
    simp only [weight_eq, S₀, S₁, term, lambertTerm, sum_filter]
    simp [mul_sum, mul_add, sum_add_distrib, mul_left_comm]
  have pos (P) [DecidablePred P] (i) (hi : i ∈ I.filter P) : 1 ≤ i.1.1 ∧ 1 ≤ i.1.2 := by
    grind [mem_diagonals]
  set α := triangularExcess χ
  have orthogonal : S₀ ≤ p ^ 2 * (α * (2 * n ^ 2) ^ 2) := by
    have parameter_le : (n : ℝ) ^ 2 ≤ p ^ 2 := by
      grw [(Nat.le_self_pow four_ne_zero n).trans F.le_p]
    refine sum_mul_lambertTerm_le (by positivity) parameter_le ?_
    exact sum_lambertTerm_le_of_orthogonal (by positivity) (pos _) Prod.swap_injective.injOn
      fun i hi ↦ show detPairing (X i) χ = 0 from (mem_filter.1 hi).2
  have multiple : S₁ ≤ p ^ 2 * (α * (2 * (2 * T) ^ 2 / p ^ 2 + p)) := by
    have parameter_le : T ≤ p ^ 2 := div_le_self (by positivity) (one_le_pow₀ (mod_cast n_pos))
    refine sum_mul_lambertTerm_le (by positivity) parameter_le ?_
    exact sum_lambertTerm_le_of_eq_smul (by positivity) (pos _) Prod.swap_injective.injOn
      fun i hi ↦ show ∃ t : ZMod p, X i = t • χ from (mem_filter.1 hi).2
  rify
  calc _ ≤ 2 * (F.N / 50 * (S₀ + n ^ 4 / p * S₁)) := by
        push_cast [← weights, graphMultiplicity, mul_sum, ← sum_product']
        refine sum_le_sum fun i _ ↦ ?_
        grw [F.c_le, Nat.cast_mul]
        exact le_of_eq (by ring)
    _ ≤ F.N / 25 * (p ^ 2 * (α * (5 * n ^ 4 + 8 * p))) := by
        grw [orthogonal, multiple]
        exact le_of_eq (by unfold T; field)
    _ ≤ F.N / 13 * (p ^ 2 * (α * (5 * p + 8 * p))) := by
        grw [← Nat.cast_pow n, F.le_p, show (13 : ℝ) ≤ 25 by norm_num]
    _ = _ := by ring

theorem cuspOrder_le (g : SL(2, ZMod p)) :
    2 * F.cuspOrder g ≤ F.N * (p * triangularExcess (g.1 * ψ)) := by
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (NeZero.pos p) 2)
  calc p ^ 2 * (2 * F.cuspOrder g)
    _ ≤ 2 * ∑ x ∈ F.diagonals,
        (p ^ 2 + x.1 * x.2) * ∑ b, x.2 * F.graphMultiplicity g x.1 x.2 b := by
      grw [← Nat.le_add_right (p ^ 2), ← mul_sum, mul_left_comm, cuspOrder]
    _ ≤ p ^ 2 * (F.N * (p * triangularExcess (g.1 * ψ))) := F.sum_mul_graphMultiplicity_le g

end HeckeRelation

end SerreUniformityTheory
