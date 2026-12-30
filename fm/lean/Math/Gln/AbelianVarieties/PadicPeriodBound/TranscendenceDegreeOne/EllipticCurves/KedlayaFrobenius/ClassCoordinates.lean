import Gln.AbelianVarieties.MumfordTate.TateForms.EllipticCurves.Frobenius.KedlayaMatrix
import Gln.AbelianVarieties.MumfordTate.TateForms.EllipticCurves.Frobenius.LegendreStatements

open Polynomial Filter
noncomputable section
namespace MumfordTateTateForms.LG.Ke
variable {p : ℕ} [hp : Fact p.Prime]
abbrev KedlayaClassFunctional (p : ℕ) [Fact p.Prime] := ℕ → ℤ_[p][X] → ℚ_[p]

structure IsFn (G : ℤ_[p][X]) (ρ : KedlayaClassFunctional p) : Prop where
  add : ∀ n R S, ρ n (R + S) = ρ n R + ρ n S
  smul : ∀ n (c : ℤ_[p]) R, ρ n (C c * R) = c * ρ n R
  up : ∀ n R, ρ (n + 1) (G * R) = ρ n R
  ex : ∀ n S, 2 * ρ n (derivative S) = (2 * n + 1) * ρ (n + 1) (S * derivative G)
def Bd (ρ : KedlayaClassFunctional p) : Prop := ∃ M : ℝ, 0 ≤ M ∧ ∀ n R (D : ℕ), n ≤ D → R.natDegree ≤ D → ‖ρ n R‖ ≤ M * (D + 1) ^ 2
structure Cub (Q : ℤ_[p][X]) : Prop where
  two : p ≠ 2
  mon : Q.Monic
  deg : Q.natDegree = 3
  cop : IsCoprime Q (derivative Q)

variable {G Q E : ℤ_[p][X]} {ρ : KedlayaClassFunctional p}
namespace IsFn
variable (h : IsFn G ρ)
include h
theorem nat (n c : ℕ) (R) : ρ n (c * R) = c * ρ n R := by simpa using h.smul n c R
theorem neg (n R) : ρ n (-R) = -ρ n R := by simpa using h.smul n (-1) R
theorem sub (n R S) : ρ n (R - S) = ρ n R - ρ n S := by rw [sub_eq_add_neg, h.add, h.neg, sub_eq_add_neg]
theorem apply_add_pow_mul (n k R) : ρ (n + k) (G ^ k * R) = ρ n R := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, pow_succ', mul_assoc, h.up, ih]
theorem sum {I : Type} (n) (s : Finset I) (R : I → ℤ_[p][X]) : ρ n (∑ i ∈ s, R i) = ∑ i ∈ s, ρ n (R i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.smul n 0 0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add, ih]
theorem ex' (n S) : 2 * ρ n (derivative S * G) = (2 * n - 1) * ρ n (S * derivative G) := by
  have := h.ex n (S * G)
  rw [derivative_mul, h.add, show S * G * derivative G = G * (S * derivative G) by ring, h.up] at this
  linear_combination this
theorem int {n : ℕ} {c t₀ t₁ : ℤ_[p]} {R S : ℤ_[p][X]} (e : C c * R = (C t₀ + C t₁ * X) * G ^ n +
    2 * derivative S * G - (2 * (n : ℤ_[p][X]) - 1) * S * derivative G) : c * ρ n R = t₀ * ρ 0 1 + t₁ * ρ 0 X := by
  have e' : C c * R = G ^ n * (C t₀ * 1 + C t₁ * X) + ((2 : ℕ) : ℤ_[p][X]) * (derivative S * G) - ((2 * n : ℕ) : ℤ_[p][X]) * (S * derivative G) +
      S * derivative G := by rw [e]; push_cast; ring
  have u := h.apply_add_pow_mul 0 n (C t₀ * 1 + C t₁ * X)
  rw [zero_add] at u
  rw [← h.smul, e', h.add, h.sub, h.add, u, h.add, h.smul, h.smul, h.nat, h.nat]
  push_cast; linear_combination h.ex' n S
end IsFn

theorem Cub.int (h : Cub Q) (n m e e' : ℕ) (he : 2 * n ≤ p ^ (e + 1)) (he' : 2 * m + 1 < p ^ (e' + 1))
    (R : ℤ_[p][X]) (hR : R.natDegree ≤ 3 * n + (m + 1)) : ∃ (S : ℤ_[p][X]) (t₀ t₁ : ℤ_[p]),
    C ((p : ℤ_[p]) ^ e' * (p : ℤ_[p]) ^ e) * R = (C t₀ + C t₁ * X) * Q ^ n +
      2 * derivative S * Q - (2 * (n : ℤ_[p][X]) - 1) * S * derivative Q := by
  obtain ⟨S₁, R₁, -, hR₁, h1⟩ := KE.red_zero h.mon h.deg h.cop n m ((p : ℤ_[p]) ^ e)
    (fun j hj => by
      have := KE.kedlaya_natCast_dvd_padicInt_pow (p := p) e (2 * j + 1) (by omega) (by omega); push_cast at this; exact this) R hR
  have h2u : IsUnit (2 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_def]
    have := KE.kedlaya_padic_norm_two_eq_one h.two; push_cast; exact this
  obtain ⟨S₂, t₀, t₁, -, h2⟩ := KE.red_inf h2u h.mon h.deg m ((p : ℤ_[p]) ^ e')
    (fun j hj => by
      have := KE.kedlaya_natCast_dvd_padicInt_pow (p := p) e' (2 * j + 1) (by omega) (by omega); push_cast at this; exact this) R₁ hR₁
  exact ⟨_, t₀, t₁, KE.kedlaya_reduction_combination _ _ _ _ _ _ _ _ _ n h1 h2⟩

theorem p_ne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
theorem p_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos

theorem IsFn.le (h : IsFn Q ρ) (c : Cub Q) (n m e e' : ℕ) (he : 2 * n ≤ p ^ (e + 1)) (he' : 2 * m + 1 < p ^ (e' + 1))
    (R : ℤ_[p][X]) (hR : R.natDegree ≤ 3 * n + (m + 1)) : ‖ρ n R‖ ≤ max ‖ρ 0 1‖ ‖ρ 0 X‖ * (p ^ e' * p ^ e) := by
  obtain ⟨S, t₀, t₁, k⟩ := c.int n m e e' he he' R hR
  have := congrArg norm (h.int k)
  push_cast at this
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Padic.norm_p, inv_pow, inv_pow, ← mul_inv] at this
  have q := p_pos (p := p)
  rw [mul_comm, ← inv_mul_le_iff₀ (by positivity), this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_) <;> rw [norm_mul] <;>
    exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)

theorem IsFn.le' (h : IsFn Q ρ) (c : Cub Q) (n R) (D : ℕ) (hn : n ≤ D) (hR : R.natDegree ≤ D) :
    ‖ρ n R‖ ≤ max ‖ρ 0 1‖ ‖ρ 0 X‖ * 4 * (D + 1) ^ 2 := by
  have a := Nat.lt_pow_succ_log_self hp.out.one_lt (2 * D + 1)
  have b : ((p : ℝ)) ^ Nat.log p (2 * D + 1) ≤ 2 * (D + 1) := by
    exact_mod_cast (Nat.pow_log_le_self p (x := 2 * D + 1) (by omega)).trans (by omega)
  refine (h.le c n D (Nat.log p (2 * D + 1)) _ (le_trans (by omega) a.le) a R (by omega)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_self_le_mul_self (by positivity) b).trans_eq (by ring)) (by positivity)
theorem IsFn.bd (h : IsFn Q ρ) (c : Cub Q) : Bd ρ := ⟨_, by positivity, h.le' c⟩

abbrev up (R : ℤ_[p][X]) : ℚ_[p][X] := R.map PadicInt.Coe.ringHom
open GP in
theorem Cub.uniq (c : Cub Q) {n R t u} (h : Reduces (up Q) n R t) (h' : Reduces (up Q) n R u) : t = u := by
  obtain ⟨S, h⟩ := h
  obtain ⟨U, h'⟩ := h'
  have := KE.red_uniq (Q := up Q) (c.mon.map PadicInt.Coe.ringHom) ((c.mon.natDegree_map _).trans c.deg)
    (by rw [derivative_map]; exact c.cop.map (mapRingHom PadicInt.Coe.ringHom)) n (t 0 - u 0) (t 1 - u 1) (S - U)
    (by rw [C_sub, C_sub, derivative_sub]; linear_combination h' - h)
  ext i; fin_cases i
  exacts [sub_eq_zero.1 this.1, sub_eq_zero.1 this.2.1]
open GP in
theorem red_smul {Q R : ℚ_[p][X]} {n t} (c : ℚ_[p]) (h : Reduces Q n R t) : Reduces Q n (C c * R) (c • t) := by
  obtain ⟨S, h⟩ := h
  exact ⟨C c * S, by simp only [Pi.smul_apply, smul_eq_mul, C_mul, derivative_C_mul]; linear_combination C c * h⟩
open GP in
theorem Cub.ex (c : Cub Q) (n R) : ∃ t, Reduces (up Q) n (up R) t := by
  have l := fun k => Nat.lt_pow_self (n := k) hp.out.one_lt
  obtain ⟨S, t₀, t₁, k⟩ := c.int n R.natDegree (2 * n) (2 * R.natDegree) (by have := l (2 * n + 1); omega) (l _) R (by omega)
  generalize hc : (p : ℤ_[p]) ^ (2 * R.natDegree) * (p : ℤ_[p]) ^ (2 * n) = a at k
  have a0 : (a : ℚ_[p]) ≠ 0 := by rw [← hc]; simp [hp.out.ne_zero]
  have : Reduces (up Q) n (C (a : ℚ_[p]) * up R) ![t₀, t₁] := ⟨2 * up S, by
    have := congrArg up k
    simp only [up, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_C, map_X,
      ← derivative_map, Polynomial.map_ofNat, Polynomial.map_natCast, Polynomial.map_one] at this
    have e := KE.kedlaya_C_sub_half_mul_two (F := ℚ_[p]) two_ne_zero n
    simp only [derivative_mul, derivative_ofNat]
    exact this.trans (by rw [← e]; simp only [up]; change _ = (C (PadicInt.Coe.ringHom t₀) + C (PadicInt.Coe.ringHom t₁) * X) * _ + _ - _; ring)⟩
  have := red_smul (a : ℚ_[p])⁻¹ this
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ a0, C_1, one_mul] at this
  exact ⟨_, this⟩
def red (Q : ℤ_[p][X]) (j : Fin 2) : KedlayaClassFunctional p := fun n R => Classical.epsilon (GP.Reduces (up Q) n (up R)) j
theorem Cub.spec (c : Cub Q) (n R) : GP.Reduces (up Q) n (up R) fun j => red Q j n R := Classical.epsilon_spec (c.ex n R)
theorem Cub.fn (c : Cub Q) (j) : IsFn Q (red Q j) where
  add n R S := by
    obtain ⟨U, h⟩ := c.spec n R
    obtain ⟨V, h'⟩ := c.spec n S
    exact congrFun (c.uniq (c.spec n (R + S)) (u := fun j => red Q j n R + red Q j n S) ⟨U + V, by
      simp only [up, Polynomial.map_add, C_add, derivative_add] at *; linear_combination h + h'⟩) j
  smul n a R := congrFun (c.uniq (c.spec n (C a * R)) (by rw [up, up, Polynomial.map_mul, map_C]; exact red_smul (a : ℚ_[p]) (c.spec n R))) j
  up n R := by
    obtain ⟨U, h⟩ := c.spec n R
    exact congrFun (c.uniq (c.spec (n + 1) (Q * R)) (u := fun j => red Q j n R) ⟨U * up Q, by
      simp only [up, Polynomial.map_mul, C_add, C_sub, C_1, derivative_mul, Nat.cast_succ] at *
      linear_combination Q.map PadicInt.Coe.ringHom * h⟩) j
  ex n S := by
    obtain ⟨U, h⟩ := c.spec n (derivative S)
    have := congrFun (c.uniq (red_smul ((n : ℚ_[p]) + 1 - 1 / 2) (c.spec (n + 1) (S * derivative Q)))
      (u := fun j => red Q j n (derivative S)) ⟨U * up Q - up S, by
      simp only [up, Polynomial.map_mul, C_add, C_sub, C_1, derivative_mul, derivative_sub, Nat.cast_succ, derivative_map] at *
      linear_combination Q.map PadicInt.Coe.ringHom * h⟩) j
    simp only [Pi.smul_apply, smul_eq_mul] at this
    linear_combination -2 * this
theorem Cub.base (c : Cub Q) (a j : Fin 2) : red Q j 0 (X ^ a.1) = if a = j then 1 else 0 :=
  congrFun (c.uniq (c.spec 0 _) (u := fun j => if a = j then 1 else 0) ⟨0, by fin_cases a <;> simp [up]⟩) j
theorem IsFn.eq (h : IsFn Q ρ) (c : Cub Q) (n R) : ρ n R = ∑ j : Fin 2, red Q j n R * ρ 0 (X ^ j.1) := by
  have l := fun k => Nat.lt_pow_self (n := k) hp.out.one_lt
  obtain ⟨S, t₀, t₁, k⟩ := c.int n R.natDegree (2 * n) (2 * R.natDegree) (by have := l (2 * n + 1); omega) (l _) R (by omega)
  generalize hc : (p : ℤ_[p]) ^ (2 * R.natDegree) * (p : ℤ_[p]) ^ (2 * n) = a at k
  have a0 : (a : ℚ_[p]) ≠ 0 := by rw [← hc]; simp [hp.out.ne_zero]
  have e0 := (c.fn 0).int k
  have e1 := (c.fn 1).int k
  have b := c.base
  simp only [Fin.forall_fin_two] at b
  simp at b
  simp only [b] at e0 e1
  refine mul_left_cancel₀ a0 ?_
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  linear_combination h.int k - ρ 0 1 * e0 - ρ 0 X * e1

end MumfordTateTateForms.LG.Ke
