import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.LocalLogarithms

open Complex Filter Topology RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductExponential
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

variable {k : Type} [Field k] [NumberField k]

def E (v : Pl k) (j : ℕ) (s : ℂ) : ℂ := Complex.exp (-((j : ℂ) * (Real.log (q v) : ℂ)) * s)

def T (S : Finset (Pl k)) (γ : Sys k) (p : PlaceExponentPair k) (s : ℂ) : ℂ :=
  if p.1 ∈ S then 0 else ps 1 γ p * E p.1 p.2 s / ((p.2 : ℕ) : ℂ)

def U (n : ℕ) (σ : ℝ) (p : PlaceExponentPair k) : ℝ := 2 * n * q p.1 ^ (1 - σ) * (1 / 2) ^ (p.2 : ℕ)

def B (n : ℕ) (p : PlaceExponentPair k) : ℝ := 8 * n * q p.1 ^ (-(5 / 4) : ℝ) * (1 / 2) ^ (p.2 : ℕ)

theorem ps_bound (hq : ∀ v : Pl k, 2 ≤ q v) {S : Finset (Pl k)} {n : ℕ} {γ : Sys k} (hγ : Small S n γ)
    {v : Pl k} (hv : v ∉ S) (j : ℕ+) : ‖ps 1 γ (v, j)‖ ≤ n * q v ^ (j : ℕ) := by
  obtain ⟨hc, hz⟩ := hγ v hv
  unfold ps
  simp only [one_mul]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_le_card_nsmul _ (q v ^ (j : ℕ)) ?_).trans ?_
  · intro x hx
    obtain ⟨z, hz', rfl⟩ := Multiset.mem_map.1 hx
    simp only [Function.comp, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz z hz') _
  · rw [Multiset.card_map, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg (by linarith [hq v]) _)

theorem E_eq (hq : ∀ v : Pl k, 2 ≤ q v) (v : Pl k) (j : ℕ) (s : ℂ) : E v j s = qs v s ^ j := by
  rw [E, qs, cpow_neg_pow_eq_exp (by linarith [hq v])]

theorem E_eq' (hq : ∀ v : Pl k, 2 ≤ q v) (p : PlaceExponentPair k) (s : ℂ) : (Qp p : ℂ) ^ (-s) = E p.1 p.2 s := by
  rw [Qp, qpow' (by linarith [hq p.1])]; rfl

theorem norm_E (hq : ∀ v : Pl k, 2 ≤ q v) (v : Pl k) (j : ℕ) (s : ℂ) :
    ‖E v j s‖ = (q v ^ (-s.re)) ^ j := by
  rw [E_eq hq, norm_pow, qs, norm_ofReal_cpow_neg (by linarith [hq v])]

theorem core (hq : ∀ v : Pl k, 2 ≤ q v) {S : Finset (Pl k)} {n : ℕ} {γ : Sys k} (hγ : Small S n γ)
    {v : Pl k} (hv : v ∉ S) (j : ℕ+) {σ : ℝ} (hσ : 2 ≤ σ) {s : ℂ} (hs : σ ≤ s.re) :
    ‖ps 1 γ (v, j)‖ * ‖E v j s‖ ≤ 2 * n * q v ^ (1 - σ) * (1 / 2) ^ (j : ℕ) := by
  have hq0 : 0 < q v := by linarith [hq v]
  have hr0 : 0 ≤ q v ^ (1 - σ) := Real.rpow_nonneg hq0.le _
  have hr1 : q v ^ (1 - σ) ≤ 1 / 2 := by
    calc q v ^ (1 - σ) ≤ q v ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hq v]) (by linarith)
      _ = 1 / q v := by rw [Real.rpow_neg_one]; ring
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (hq v)
  have hs0 : 0 ≤ q v ^ (-s.re) := Real.rpow_nonneg hq0.le _
  have h1 : q v ^ (j : ℕ) * (q v ^ (-s.re)) ^ (j : ℕ) ≤ (q v ^ (1 - σ)) ^ (j : ℕ) := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg hq0.le hs0)
    calc q v * q v ^ (-s.re) = q v ^ (1 - s.re) := by
          rw [Real.rpow_sub hq0, Real.rpow_one, Real.rpow_neg hq0.le]; ring
      _ ≤ q v ^ (1 - σ) := Real.rpow_le_rpow_of_exponent_le (by linarith [hq v]) (by linarith)
  rw [norm_E hq]
  calc ‖ps 1 γ (v, j)‖ * (q v ^ (-s.re)) ^ (j : ℕ) ≤ n * q v ^ (j : ℕ) * (q v ^ (-s.re)) ^ (j : ℕ) :=
        mul_le_mul_of_nonneg_right (ps_bound hq hγ hv j) (pow_nonneg hs0 _)
    _ ≤ n * (q v ^ (1 - σ)) ^ (j : ℕ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    _ ≤ n * (2 * q v ^ (1 - σ) * (1 / 2) ^ (j : ℕ)) :=
        mul_le_mul_of_nonneg_left (geo hr0 hr1 j) (Nat.cast_nonneg n)
    _ = _ := by ring

theorem U_nonneg (hq : ∀ v : Pl k, 2 ≤ q v) (n : ℕ) (σ : ℝ) (p : PlaceExponentPair k) : 0 ≤ U n σ p := by
  unfold U
  exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hq p.1]) _)) (by positivity)

theorem B_nonneg (hq : ∀ v : Pl k, 2 ≤ q v) (n : ℕ) (p : PlaceExponentPair k) : 0 ≤ B n p := by
  unfold B
  exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hq p.1]) _)) (by positivity)

theorem T_bound (hq : ∀ v : Pl k, 2 ≤ q v) {S : Finset (Pl k)} {n : ℕ} {γ : Sys k} (hγ : Small S n γ)
    (p : PlaceExponentPair k) {σ : ℝ} (hσ : 2 ≤ σ) {s : ℂ} (hs : σ ≤ s.re) : ‖T S γ p s‖ ≤ U n σ p := by
  obtain ⟨v, j⟩ := p
  have hU := U_nonneg hq n σ (v, j)
  unfold T; split_ifs with hv
  · simpa using hU
  · rw [norm_div, norm_mul]
    have hj : (1 : ℝ) ≤ ‖((j : ℕ) : ℂ)‖ := by rw [Complex.norm_natCast]; exact_mod_cast j.pos
    calc ‖ps 1 γ (v, j)‖ * ‖E v j s‖ / ‖((j : ℕ) : ℂ)‖ ≤ ‖ps 1 γ (v, j)‖ * ‖E v j s‖ :=
          div_le_self (by positivity) hj
      _ ≤ U n σ (v, j) := core hq hγ hv j hσ hs

end GeneralLinearForms.Proofs₂.EulerProductExponential
