import Mathlib

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CharacterProPProjection

open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem nat_norm (n : ℕ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends, map_natCast]

theorem norm_p_lt : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [nat_norm]; exact Padic.norm_p_lt_one

theorem norm_coprime {m : ℕ} (h : Nat.Coprime m p) : ‖(m : PadicAlgCl p)‖ = 1 := by
  rw [nat_norm, Padic.norm_natCast_eq_one_iff]; exact h.symm

theorem padicAlgCl_norm_add_lt_one {x y : PadicAlgCl p} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max x y) (max_lt hx hy)

theorem padicAlgCl_norm_add_le_one {x y : PadicAlgCl p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  le_trans (IsUltrametricDist.norm_add_le_max x y) (max_le hx hy)

theorem norm_le_of_near {y ζ : PadicAlgCl p} (hζ : ‖ζ‖ = 1) (h : ‖y - ζ‖ < 1) : ‖y‖ ≤ 1 := by
  have := padicAlgCl_norm_add_le_one h.le hζ.le
  simpa using this

theorem norm_eq_of_near {y ζ : PadicAlgCl p} (hζ : ‖ζ‖ = 1) (h : ‖y - ζ‖ < 1) : ‖y‖ = 1 := by
  refine le_antisymm (norm_le_of_near hζ h) ?_
  by_contra hlt
  push Not at hlt
  have h2 : ‖ζ - y‖ < 1 := by rwa [norm_sub_rev]
  have := padicAlgCl_norm_add_lt_one h2 hlt
  simp [hζ] at this

theorem norm_root {ζ : PadicAlgCl p} {m : ℕ} (hm : 0 < m) (h : ζ ^ m = 1) : ‖ζ‖ = 1 := by
  have : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 this

theorem pow_near {z : PadicAlgCl p} (h1 : ‖z - 1‖ < 1) : ∀ k : ℕ, ‖z ^ k - 1‖ < 1 := by
  have hz : ‖z‖ ≤ 1 := norm_le_of_near norm_one h1
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have e : z ^ (k + 1) - 1 = z * (z ^ k - 1) + (z - 1) := by ring
    rw [e]
    refine padicAlgCl_norm_add_lt_one ?_ h1
    rw [norm_mul]
    calc ‖z‖ * ‖z ^ k - 1‖ ≤ 1 * ‖z ^ k - 1‖ := by gcongr
      _ < 1 := by simpa using ih

theorem uniq {z : PadicAlgCl p} {m : ℕ} (hm : Nat.Coprime m p) (hz : z ^ m = 1) (h1 : ‖z - 1‖ < 1) :
    z = 1 := by
  have hS : ∀ n : ℕ, ‖(∑ i ∈ Finset.range n, z ^ i) - (n : PadicAlgCl p)‖ < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : (∑ i ∈ Finset.range (n + 1), z ^ i) - ((n + 1 : ℕ) : PadicAlgCl p) =
          ((∑ i ∈ Finset.range n, z ^ i) - (n : PadicAlgCl p)) + (z ^ n - 1) := by
        rw [Finset.sum_range_succ]; push_cast; ring
      rw [e]; exact padicAlgCl_norm_add_lt_one ih (pow_near h1 n)
  have hg := geom_sum_mul z m
  rw [hz, sub_self] at hg
  have hne : (∑ i ∈ Finset.range m, z ^ i) ≠ 0 := by
    intro h0
    have := hS m
    rw [h0, zero_sub, norm_neg, norm_coprime hm] at this
    exact lt_irrefl _ this
  have := (mul_eq_zero.1 hg).resolve_left hne
  exact sub_eq_zero.1 this

theorem frob {y : PadicAlgCl p} (hy : ‖y‖ ≤ 1) (e : ℕ) (h : ‖y ^ p ^ e - 1‖ < 1) : ‖y - 1‖ < 1 := by
  have hp : p.Prime := Fact.out
  set t := y - 1 with ht
  have ht1 : ‖t‖ ≤ 1 := by
    have := padicAlgCl_norm_add_le_one hy (by simp : ‖(-1 : PadicAlgCl p)‖ ≤ 1)
    rw [ht, sub_eq_add_neg]; exact this
  have hyt : y = t + 1 := by rw [ht]; ring
  have E := add_pow_prime_pow_eq' hp t 1 e
  set S := ∑ k ∈ Finset.Ioo 0 (p ^ e), t ^ k * (1 : PadicAlgCl p) ^ (p ^ e - k) * ((((p ^ e).choose k / p : ℕ)) : PadicAlgCl p)
    with hSdef
  have hS : ‖S‖ ≤ 1 := by
    rw [hSdef]
    refine Finset.sum_induction _ (fun x : PadicAlgCl p => ‖x‖ ≤ 1) (fun a b ha hb => padicAlgCl_norm_add_le_one ha hb) (by simp) ?_
    intro k _
    rw [norm_mul, norm_mul, norm_pow, one_pow, norm_one, mul_one]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ht1) (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one _ _)
  have hpS : ‖(p : PadicAlgCl p) * S‖ < 1 := by
    rw [norm_mul]
    calc ‖(p : PadicAlgCl p)‖ * ‖S‖ ≤ ‖(p : PadicAlgCl p)‖ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact norm_p_lt
  have key : t ^ p ^ e = (y ^ p ^ e - 1) + -((p : PadicAlgCl p) * S) := by
    rw [hyt, E]; ring
  have hlt : ‖t ^ p ^ e‖ < 1 := by
    rw [key]; exact padicAlgCl_norm_add_lt_one h (by rwa [norm_neg])
  rw [norm_pow] at hlt
  have hpe : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hpe).1 hlt

theorem exists_near {y : PadicAlgCl p} {m : ℕ} (hm : 0 < m) (h : ‖y ^ m - 1‖ < 1) :
    ∃ ζ : PadicAlgCl p, ζ ^ m = 1 ∧ ‖y - ζ‖ < 1 := by
  set P : (PadicAlgCl p)[X] := X ^ m - C 1 with hP
  have hmon : P.Monic := monic_X_pow_sub_C 1 hm.ne'
  have hcard : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  have hev : y ^ m - 1 = (P.roots.map fun a => y - a).prod := by
    have := congrArg (eval y) hprod
    rw [eval_multiset_prod, Multiset.map_map] at this
    simp only [Function.comp_def, eval_sub, eval_X, eval_C] at this
    rw [this, hP]; simp
  by_contra hno
  push Not at hno
  have hall : ∀ a ∈ P.roots, 1 ≤ ‖y - a‖ := by
    intro a ha
    have hr : a ^ m = 1 := by
      have h0 := (mem_roots hmon.ne_zero).1 ha
      rw [IsRoot, hP] at h0
      simpa [sub_eq_zero] using h0
    exact hno a hr
  have key : ∀ s : Multiset (PadicAlgCl p), (∀ a ∈ s, 1 ≤ ‖y - a‖) →
      1 ≤ ‖(s.map fun a => y - a).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact one_le_mul_of_one_le_of_one_le (hs a (Multiset.mem_cons_self a s))
        (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
  have := key _ hall
  rw [← hev] at this
  exact absurd h (not_lt.2 this)

def nr (m : ℕ) (y : PadicAlgCl p) : PadicAlgCl p :=
  Classical.epsilon fun ζ : PadicAlgCl p => ζ ^ m = 1 ∧ ‖y - ζ‖ < 1

theorem nr_spec {m : ℕ} {y ζ : PadicAlgCl p} (hζ : ζ ^ m = 1) (h : ‖y - ζ‖ < 1) :
    nr m y ^ m = 1 ∧ ‖y - nr m y‖ < 1 :=
  Classical.epsilon_spec (p := fun ζ : PadicAlgCl p => ζ ^ m = 1 ∧ ‖y - ζ‖ < 1) ⟨ζ, hζ, h⟩

theorem near_eq {m : ℕ} (hm : Nat.Coprime m p) {y ζ ξ : PadicAlgCl p} (hζ : ζ ^ m = 1)
    (hζ' : ‖y - ζ‖ < 1) (hξ : ξ ^ m = 1) (hξ' : ‖y - ξ‖ < 1) : ζ = ξ := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    subst h0; exact (Fact.out : p.Prime).one_lt.ne' ((Nat.coprime_zero_left p).1 hm)
  have nξ := norm_root hm0 hξ
  have hξ0 : ξ ≠ 0 := by intro h0; rw [h0, norm_zero] at nξ; exact zero_ne_one nξ
  have hz : (ζ / ξ) ^ m = 1 := by rw [div_pow, hζ, hξ, div_one]
  have hd : ‖ζ - ξ‖ < 1 := by
    have e : ζ - ξ = (y - ξ) + -(y - ζ) := by ring
    rw [e]; exact padicAlgCl_norm_add_lt_one hξ' (by rwa [norm_neg])
  have h1 : ‖ζ / ξ - 1‖ < 1 := by
    have e : ζ / ξ - 1 = (ζ - ξ) / ξ := by field_simp
    rw [e, norm_div, nξ, div_one]; exact hd
  have := uniq hm hz h1
  exact (div_eq_one_iff_eq hξ0).1 this

theorem nr_eq {m : ℕ} (hm : Nat.Coprime m p) {y ζ : PadicAlgCl p} (hζ : ζ ^ m = 1) (h : ‖y - ζ‖ < 1) :
    nr m y = ζ :=
  near_eq hm (nr_spec hζ h).1 (nr_spec hζ h).2 hζ h

theorem nr_mul {m : ℕ} (hm : Nat.Coprime m p) {y z ζ ξ : PadicAlgCl p} (hm0 : 0 < m) (hζ : ζ ^ m = 1)
    (hζ' : ‖y - ζ‖ < 1) (hξ : ξ ^ m = 1) (hξ' : ‖z - ξ‖ < 1) : nr m (y * z) = nr m y * nr m z := by
  rw [nr_eq hm hζ hζ', nr_eq hm hξ hξ']
  refine nr_eq hm (by rw [mul_pow, hζ, hξ, one_mul]) ?_
  have ny : ‖y‖ ≤ 1 := norm_le_of_near (norm_root hm0 hζ) hζ'
  have e : y * z - ζ * ξ = y * (z - ξ) + ξ * (y - ζ) := by ring
  rw [e]
  refine padicAlgCl_norm_add_lt_one ?_ ?_
  · rw [norm_mul]
    calc ‖y‖ * ‖z - ξ‖ ≤ 1 * ‖z - ξ‖ := by gcongr
      _ < 1 := by simpa using hξ'
  · rw [norm_mul, norm_root hm0 hξ, one_mul]; exact hζ'

theorem nr_inv {m : ℕ} (hm : Nat.Coprime m p) {y ζ : PadicAlgCl p} (hm0 : 0 < m) (hζ : ζ ^ m = 1)
    (hζ' : ‖y - ζ‖ < 1) : nr m y⁻¹ = (nr m y)⁻¹ := by
  rw [nr_eq hm hζ hζ']
  have nζ := norm_root hm0 hζ
  have ny := norm_eq_of_near nζ hζ'
  have hy0 : y ≠ 0 := by intro h0; rw [h0, norm_zero] at ny; exact zero_ne_one ny
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at nζ; exact zero_ne_one nζ
  refine nr_eq hm (by rw [inv_pow, hζ, inv_one]) ?_
  have e : y⁻¹ - ζ⁻¹ = (ζ - y) / (y * ζ) := by field_simp
  rw [e, norm_div, norm_mul, ny, nζ, mul_one, div_one, norm_sub_rev]; exact hζ'

theorem nr_one {m : ℕ} (hm : Nat.Coprime m p) {y : PadicAlgCl p} (h : ‖y - 1‖ < 1) : nr m y = 1 :=
  nr_eq hm (one_pow m) h

theorem norm_nr {m : ℕ} (hm0 : 0 < m) {y ζ : PadicAlgCl p} (hζ : ζ ^ m = 1) (h : ‖y - ζ‖ < 1) :
    ‖nr m y‖ = 1 :=
  norm_root hm0 (nr_spec hζ h).1

end ArtinGaloisProofs.CharacterProPProjection
