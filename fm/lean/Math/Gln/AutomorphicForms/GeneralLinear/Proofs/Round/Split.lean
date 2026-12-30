import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Part05

open NumberField IsDedekindDomain RamanujanSelberg WithZero
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.Round
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Rq GaussianFoundations.Artin

namespace Split₅
variable {k : Type} [Field k] (V : Valuation k (WithZero (Multiplicative ℤ)))

theorem mul {x y : k} {a b c : ℤ} (hx : V x ≤ exp a) (hy : V y ≤ exp b) (h : a + b ≤ c) :
    V (x * y) ≤ exp c := by
  rw [map_mul]
  exact (mul_le_mul' hx hy).trans (by rw [← exp_add]; exact exp_le_exp.2 h)

theorem mono {x : k} {a c : ℤ} (hx : V x ≤ exp a) (h : a ≤ c) : V x ≤ exp c :=
  hx.trans (exp_le_exp.2 h)

theorem of_lt {x : k} (hx : V x < 1) : V x ≤ exp (-1) := by
  by_cases h : V x = 0
  · simp [h]
  · rw [← exp_log h] at hx ⊢
    rw [exp_lt_one_iff] at hx
    exact exp_le_exp.2 (by omega)

theorem newton {γ s : k} (h2 : V 2 = 1) (hγ : V γ = 1) (hs : V (s ^ 2 - γ) < 1) (m : ℕ) :
    ∃ t : k, V t = 1 ∧ V (t ^ 2 - γ) ≤ exp (-((m : ℤ) + 1)) := by
  have unit : ∀ t : k, V (t ^ 2 - γ) < 1 → V t = 1 := fun t ht => by
    have : V (t ^ 2) = 1 := by
      rw [← hγ] at ht ⊢
      exact V.map_eq_of_sub_lt ht
    rw [map_pow] at this
    exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 this
  induction m with
  | zero => exact ⟨s, unit s hs, by simpa using of_lt V hs⟩
  | succ m ih =>
    obtain ⟨t, ht, hm⟩ := ih
    have t0 : t ≠ 0 := fun h => by simp [h] at ht
    have two : (2 : k) ≠ 0 := fun h => by simp [h] at h2
    have e : ((t + γ / t) / 2) ^ 2 - γ = (t ^ 2 - γ) * (t ^ 2 - γ) / (2 * t) ^ 2 := by
      field_simp; ring
    have b : V (((t + γ / t) / 2) ^ 2 - γ) ≤ exp (-(((m + 1 : ℕ) : ℤ) + 1)) := by
      rw [e, map_div₀, map_pow, V.map_mul 2, h2, ht, one_mul, one_pow, div_one]
      exact mul V hm hm (by omega)
    exact ⟨_, unit _ (b.trans_lt (exp_lt_one_iff.2 (by omega))), b⟩

theorem sq {x x₀ : k} {a m : ℤ} (h : -m ≤ a) (h0 : V x₀ ≤ exp a) (hx : V (x - x₀) ≤ exp (-m)) :
    V (x ^ 2 - x₀ ^ 2) ≤ exp (a - m) := by
  rw [show x ^ 2 - x₀ ^ 2 = (x - x₀) * (x - x₀ + x₀ + x₀) by ring]
  exact mul V hx (V.map_add_le (V.map_add_le (mono V hx h) h0) h0) (by omega)

theorem close {γ x y x₀ y₀ : k} {a m : ℤ} (h : -m ≤ a) (hγ : V γ ≤ 1) (hx0 : V x₀ ≤ exp a)
    (hy0 : V y₀ ≤ exp a) (hx : V (x - x₀) ≤ exp (-m)) (hy : V (y - y₀) ≤ exp (-m)) :
    V (x ^ 2 - γ * y ^ 2 - (x₀ ^ 2 - γ * y₀ ^ 2)) ≤ exp (a - m) := by
  rw [show x ^ 2 - γ * y ^ 2 - (x₀ ^ 2 - γ * y₀ ^ 2) = (x ^ 2 - x₀ ^ 2) - γ * (y ^ 2 - y₀ ^ 2) by ring]
  exact V.map_sub_le (sq V h hx0 hx) (mul V (a := 0) hγ (sq V h hy0 hy) (by omega))

theorem quot {ξ N : k} {a n : ℤ} (hn : 0 < n) (hξ : V ξ = exp a) (h : V (N - ξ) ≤ exp (a - n)) :
    N ≠ 0 ∧ V (ξ / N - 1) ≤ exp (-n) := by
  have hN : V N = exp a := by
    rw [← hξ]
    exact V.map_eq_of_sub_lt (h.trans_lt (by rw [hξ]; exact exp_lt_exp.2 (by omega)))
  have N0 : N ≠ 0 := fun h => by rw [h, map_zero] at hN; exact exp_ne_zero hN.symm
  refine ⟨N0, ?_⟩
  rw [show ξ / N - 1 = (N - ξ) * (-N⁻¹) by field_simp; ring]
  exact mul V (b := -a) h (by rw [V.map_neg, map_inv₀, hN, exp_neg]) (by omega)

theorem even [NumberField k] (γ : 𝓞 k) (v : Pl k) (h : ¬ ∃ x : 𝓞 k, x ^ 2 - γ ∈ v.asIdeal) (x y : k) :
    ∃ c, v.valuation k (x ^ 2 - γ * y ^ 2) = c ^ 2 := by
  have hγ : v.valuation k (γ : k) ≤ 1 := v.valuation_le_one γ
  rcases lt_or_ge (v.valuation k y) (v.valuation k x) with hl | hl
  · refine ⟨v.valuation k x, ?_⟩
    rw [← map_pow]
    apply Valuation.map_sub_eq_of_lt_left
    rw [map_mul, map_pow, map_pow]
    exact (mul_le_of_le_one_left' hγ).trans_lt (pow_lt_pow_left₀ hl zero_le two_ne_zero)
  by_cases y0 : y = 0
  · exact ⟨v.valuation k x, by simp [y0]⟩
  have hz : v.valuation k (x / y) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hl zero_le
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz 1
  have h1 : v.valuation k ((a : k) ^ 2 - γ) = 1 := by
    have := (v.valuation_eq_one_iff_notMem (K := k)).2 fun hh => h ⟨a, hh⟩
    rwa [map_sub, map_pow] at this
  have h2 : v.valuation k ((x / y) ^ 2 - γ) = 1 := by
    rw [← h1]
    apply Valuation.map_eq_of_sub_lt
    rw [h1, sub_sub_sub_cancel_right, Valuation.map_sub_swap]
    exact (sq _ (a := 0) (m := 1) (by omega) hz (of_lt _ ha)).trans_lt (exp_lt_one_iff.2 (by omega))
  refine ⟨v.valuation k y, ?_⟩
  rw [show x ^ 2 - (γ : k) * y ^ 2 = ((x / y) ^ 2 - γ) * y ^ 2 by field_simp, map_mul, h2, one_mul, map_pow]

end Split₅
open Split₅

theorem l_norm : L_norm := by
  intro k _ _ γ x y
  refine finprod_eq_one_of_forall_eq_one fun v => ?_
  unfold sg od
  split_ifs with h
  · exact one_zpow _
  · obtain ⟨c, hc⟩ := even γ v h x y
    rw [hc, log_pow]
    exact Even.neg_one_zpow ⟨-log c, by simp; ring⟩

theorem l_split (hw : RoundDef2) (hm : L_mul) : L_split := by
  rintro k _ _ γ s S v h2γ hs ⟨n, hn⟩
  refine ⟨n + 1, fun ξ ξ0 hpos hξ => ?_⟩
  have h2 : v.valuation k 2 = 1 := by
    have := (v.valuation_eq_one_iff_notMem (K := k) (r := 2)).2 fun h => h2γ (Ideal.mul_mem_right _ _ h)
    rwa [map_ofNat] at this
  have hγ : v.valuation k (γ : k) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := k)).2 fun h => h2γ (Ideal.mul_mem_left _ _ h)
  have hs' : v.valuation k ((s : k) ^ 2 - γ) < 1 := by
    have : v.valuation k (algebraMap (𝓞 k) k (s ^ 2 - γ)) < 1 := (v.valuation_lt_one_iff_mem _).2 hs
    rwa [map_sub, map_pow] at this
  obtain ⟨a, ha⟩ : ∃ a : ℤ, v.valuation k ξ = exp a :=
    ⟨_, (exp_log ((Valuation.ne_zero_iff _).2 ξ0)).symm⟩
  obtain ⟨m, hmn⟩ : ∃ m : ℕ, m = n + 3 * a.natAbs := ⟨_, rfl⟩
  obtain ⟨t, ht, htγ⟩ := newton _ h2 hγ hs' m
  have t0 : t ≠ 0 := fun h => by simp [h] at ht
  obtain ⟨y, -, hy, -⟩ := hw k (insert v S) (fun w => if w = v then (ξ - 1) / (2 * t) else 0) (m + 1) 0
  obtain ⟨x, -, hx, hB⟩ := hw k (insert v S) (fun w => if w = v then (ξ + 1) / 2 else 1) (m + 1)
    (1 + ∑ φ : k →+* ℝ, |φ (γ * y ^ 2)|)
  have key : ∀ w ∈ insert v S, x ^ 2 - γ * y ^ 2 ≠ 0 ∧
      w.valuation k (ξ / (x ^ 2 - γ * y ^ 2) - 1) ≤ exp (-((n : ℤ) + 1)) := by
    intro w hwS
    have hx := hx w hwS
    have hy := hy w hwS
    by_cases hv : w = v
    · subst hv
      simp only [ite_true] at hx hy
      have b1 : w.valuation k ξ ≤ exp (a.natAbs : ℤ) := mono _ ha.le (by omega)
      have b2 : w.valuation k 1 ≤ exp (a.natAbs : ℤ) := mono _ (a := 0) (by simp) (by omega)
      have bx : w.valuation k ((ξ + 1) / 2) ≤ exp (a.natAbs : ℤ) := by
        rw [map_div₀, h2, div_one]; exact Valuation.map_add_le _ b1 b2
      have by' : w.valuation k ((ξ - 1) / (2 * t)) ≤ exp (a.natAbs : ℤ) := by
        rw [map_div₀, map_mul, h2, ht, one_mul, div_one]; exact Valuation.map_sub_le _ b1 b2
      refine quot _ (by omega) ha ?_
      rw [show x ^ 2 - γ * y ^ 2 - ξ = x ^ 2 - γ * y ^ 2 - (((ξ + 1) / 2) ^ 2 - γ * ((ξ - 1) / (2 * t)) ^ 2)
        + (t ^ 2 - γ) * ((ξ - 1) / (2 * t) * ((ξ - 1) / (2 * t))) by field_simp; ring]
      exact Valuation.map_add_le _ (mono _ (close _ (by omega) hγ.le bx by' hx hy) (by omega))
        (mul _ htγ (mul _ by' by' le_rfl) (by omega))
    · simp only [hv, ite_false] at hx hy
      have h1 := hξ w (Finset.mem_erase.2 ⟨hv, (Finset.mem_insert.1 hwS).resolve_left hv⟩)
      have hu : w.valuation k ξ = exp 0 :=
        (Valuation.map_eq_of_sub_lt _ (by
          rw [map_one]; exact h1.trans_lt (exp_lt_one_iff.2 (by omega)))).trans (map_one _)
      refine quot _ (by omega) hu ?_
      rw [show x ^ 2 - γ * y ^ 2 - ξ = x ^ 2 - γ * y ^ 2 - (1 ^ 2 - γ * 0 ^ 2) - (ξ - 1) by ring]
      exact Valuation.map_sub_le _ (mono _ (close _ (a := 0) (by omega) (w.valuation_le_one γ) (by simp)
        (by simp) hx hy) (by omega)) (mono _ h1 (by omega))
  have N0 := (key v (Finset.mem_insert_self _ _)).1
  have Np : ∀ φ : k →+* ℝ, 0 < φ (x ^ 2 - γ * y ^ 2) := fun φ => by
    have h1 := hB φ
    have h3 : |φ (γ * y ^ 2)| ≤ ∑ φ : k →+* ℝ, |φ (γ * y ^ 2)| :=
      Finset.single_le_sum (f := fun φ : k →+* ℝ => |φ (γ * y ^ 2)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ φ)
    have h4 := le_abs_self (φ (γ * y ^ 2))
    have h5 := abs_nonneg (φ (γ * y ^ 2))
    rw [map_sub, map_pow]
    nlinarith
  rw [← div_mul_cancel₀ ξ N0, hm k γ _ _ (div_ne_zero ξ0 N0) N0, l_norm, mul_one]
  exact hn _ (div_ne_zero ξ0 N0) (fun φ => by rw [map_div₀]; exact div_pos (hpos φ) (Np φ))
    fun w hwS => mono _ (key w (Finset.mem_insert_of_mem hwS)).2 (by omega)

end GeneralLinearForms.Proofs₂.Round
