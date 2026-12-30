import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.WeakIdentity

open Finset

noncomputable section
namespace GeneralLinearForms.Proofs₂.LeftTriangularIntegral

def gq (n : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ := if i + 1 < n then 1 + u i / u (i + 1) else 1

lemma one_le_gq (n : ℕ) (u : ℕ → ℝ) (hu : ∀ k, 0 < u k) (i : ℕ) : 1 ≤ gq n u i := by
  unfold gq; split_ifs
  · have := div_pos (hu i) (hu (i + 1)); linarith
  · exact le_rfl

lemma chainQ (n : ℕ) (u : ℕ → ℝ) (hu : ∀ k, 0 < u k) : ∀ k j, j + k + 1 = n → 1 ≤ ∏ i ∈ Ico j n, gq n u i ∧ u j / u (n - 1) ≤ ∏ i ∈ Ico j n, gq n u i := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hjn : j < n := by omega
    have e : ∏ i ∈ Ico j n, gq n u i = 1 := by
      rw [Finset.prod_eq_prod_Ico_succ_bot hjn, show j + 1 = n by omega, Finset.Ico_self, Finset.prod_empty, mul_one]
      unfold gq; rw [if_neg (by omega)]
    rw [e, show n - 1 = j by omega, div_self (hu j).ne']
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    intro j hj
    have hjn : j < n := by omega
    obtain ⟨q1, q2⟩ := ih (j + 1) (by omega)
    rw [Finset.prod_eq_prod_Ico_succ_bot hjn]
    set Q := ∏ i ∈ Ico (j + 1) n, gq n u i
    have hg : gq n u j = 1 + u j / u (j + 1) := by unfold gq; rw [if_pos (by omega)]
    have ha : 0 < u j / u (j + 1) := div_pos (hu j) (hu (j + 1))
    rw [hg]
    constructor
    · nlinarith
    · have : u j / u (n - 1) = u j / u (j + 1) * (u (j + 1) / u (n - 1)) := by
        field_simp [(hu (j + 1)).ne', (hu (n - 1)).ne']
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left q2 ha.le]

lemma chain1 (n r : ℕ) (hr : r < n) (u : ℕ → ℝ) (hu : ∀ k, 0 < u k) (h1 : ∀ k, r ≤ k → u k = 1) (j : ℕ) (hj : j < r) :
    1 + u j ≤ ∏ i ∈ range n, gq n u i := by
  have hjn : j < n := by omega
  obtain ⟨q1, q2⟩ := chainQ n u hu (n - j - 2) (j + 1) (by omega)
  rw [← Finset.prod_range_mul_prod_Ico _ hjn.le, Finset.prod_eq_prod_Ico_succ_bot hjn]
  set Q := ∏ i ∈ Ico (j + 1) n, gq n u i
  have hP : 1 ≤ ∏ i ∈ range j, gq n u i := by
    simpa using Finset.prod_le_prod₀ (s := range j) (f := fun _ => (1 : ℝ)) (g := gq n u) (fun _ _ => zero_le_one) (fun i _ => one_le_gq n u hu i)
  have hg : gq n u j = 1 + u j / u (j + 1) := by unfold gq; rw [if_pos (by omega)]
  have ha : 0 < u j / u (j + 1) := div_pos (hu j) (hu (j + 1))
  have e : u j = u j / u (j + 1) * (u (j + 1) / u (n - 1)) := by
    rw [h1 (n - 1) (by omega)]; field_simp [(hu (j + 1)).ne']
  have h2 : 1 + u j ≤ gq n u j * Q := by
    rw [hg]; nlinarith [mul_le_mul_of_nonneg_left q2 ha.le]
  have h3 : 0 ≤ gq n u j * Q := by linarith [hu j]
  nlinarith

lemma max_inv_le_one_add_sq_mul_inv (x : ℝ) (hx : 0 < x) : max x x⁻¹ ≤ (1 + x) ^ 2 * x⁻¹ := by
  have hi : 0 < x⁻¹ := inv_pos.mpr hx
  have e : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  apply max_le
  · have : x = x ^ 2 * x⁻¹ := by field_simp
    nlinarith [mul_pos hx hi]
  · nlinarith [mul_pos hx hi]

lemma torus (n r c Nt : ℕ) (hr : r < n) (u : ℕ → ℝ) (hu : ∀ k, 0 < u k) (h1 : ∀ k, r ≤ k → u k = 1) (w Bc : ℝ) (hw : 0 ≤ w)
    (h : w * ∏ i : Fin n, (if i.val + 1 < n then (1 + u i.val / u (i.val + 1)) ^ (r * (2 * c + Nt)) else 1) ≤ Bc * (∏ j : Fin n, max (u j.val) (u j.val)⁻¹) ^ c) :
    w ≤ Bc * ∏ i : Fin r, ((u i.val) ^ c)⁻¹ * ((1 + u i.val) ^ Nt)⁻¹ := by
  set G := ∏ i ∈ range n, gq n u i with hG
  have eG : ∏ i : Fin n, (if i.val + 1 < n then (1 + u i.val / u (i.val + 1)) ^ (r * (2 * c + Nt)) else 1) = G ^ (r * (2 * c + Nt)) := by
    rw [hG, ← Fin.prod_univ_eq_prod_range, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold gq; split_ifs <;> simp
  have eH : ∏ j : Fin n, max (u j.val) (u j.val)⁻¹ = ∏ i : Fin r, max (u i.val) (u i.val)⁻¹ := by
    rw [Fin.prod_univ_eq_prod_range (fun k => max (u k) (u k)⁻¹) n, Fin.prod_univ_eq_prod_range (fun k => max (u k) (u k)⁻¹) r, ← Finset.prod_range_mul_prod_Ico _ hr.le]
    rw [Finset.prod_eq_one (s := Ico r n), mul_one]
    intro k hk
    rw [h1 k (Finset.mem_Ico.mp hk).1]; simp
  rw [eG, eH] at h
  set H := ∏ i : Fin r, max (u i.val) (u i.val)⁻¹ with hH
  have hHpos : 0 < H := Finset.prod_pos fun i _ => lt_max_of_lt_left (hu _)
  have hP : ∏ i : Fin r, (1 + u i.val) ≤ G ^ r := by
    have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin r))) (f := fun i => 1 + u i.val) (g := fun _ => G) (fun i _ => by have := hu i.val; linarith)
      (fun i _ => chain1 n r hr u hu h1 i.val i.isLt)
    simpa using this
  have hP0 : 0 < ∏ i : Fin r, (1 + u i.val) := Finset.prod_pos fun i _ => by have := hu i.val; linarith
  set P := ∏ i : Fin r, (1 + u i.val) with hPd
  set U := ∏ i : Fin r, u i.val with hU
  have hU0 : 0 < U := Finset.prod_pos fun i _ => hu _
  have hB : 0 ≤ Bc := by
    by_contra hn
    have : Bc * H ^ c < 0 := mul_neg_of_neg_of_pos (not_le.mp hn) (pow_pos hHpos c)
    have h0 : 0 ≤ w * G ^ (r * (2 * c + Nt)) := mul_nonneg hw (pow_nonneg (le_trans hP0.le (le_trans hP (le_refl _)) |> fun _ => by
      have : (1 : ℝ) ≤ G := by
        simpa using Finset.prod_le_prod₀ (s := range n) (f := fun _ => (1 : ℝ)) (g := gq n u) (fun _ _ => zero_le_one) (fun i _ => one_le_gq n u hu i)
      linarith) _)
    linarith
  have hHle : H ≤ P ^ 2 * U⁻¹ := by
    rw [hH, hPd, hU, ← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => (lt_max_of_lt_left (hu _)).le) (fun i _ => max_inv_le_one_add_sq_mul_inv _ (hu _))
  have k1 : w * P ^ (2 * c + Nt) ≤ Bc * (P ^ 2 * U⁻¹) ^ c := by
    calc w * P ^ (2 * c + Nt) ≤ w * G ^ (r * (2 * c + Nt)) := by
          rw [pow_mul]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0.le hP _) hw
      _ ≤ Bc * H ^ c := h
      _ ≤ Bc * (P ^ 2 * U⁻¹) ^ c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHpos.le hHle _) hB
  have e2 : ∏ i : Fin r, ((u i.val) ^ c)⁻¹ * ((1 + u i.val) ^ Nt)⁻¹ = (U ^ c)⁻¹ * (P ^ Nt)⁻¹ := by
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_inv_distrib, Finset.prod_pow, Finset.prod_pow]
  rw [e2]
  have hPc : 0 < P ^ (2 * c + Nt) := pow_pos hP0 _
  have : w ≤ Bc * (P ^ 2 * U⁻¹) ^ c / P ^ (2 * c + Nt) := (le_div_iff₀ hPc).mpr k1
  refine this.trans (le_of_eq ?_)
  rw [mul_pow, inv_pow, ← pow_mul, pow_add]
  field_simp

end GeneralLinearForms.Proofs₂.LeftTriangularIntegral
