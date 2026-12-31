import Gln.AbelianVarieties.MumfordTate.TateForms.EllipticCurves.Frobenius.KedlayaMatrix
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.KedlayaFrobenius.BinomialSeries
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius

open Polynomial Filter
noncomputable section
namespace MumfordTateTateForms.LG.Sd.K
variable {p : ℕ} [hp : Fact p.Prime]
def O (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' a b := (norm_mul_le _ _).trans (mul_le_one₀ a (norm_nonneg _) b)
  one_mem' := norm_one.le
  add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  zero_mem' := by simp
  neg_mem' a := by simpa using a
theorem O.le (x : O p) : ‖(x : ℂ_[p])‖ ≤ 1 := x.2
theorem nq (x : ℚ_[p]) : ‖algebraMap ℚ_[p] ℂ_[p] x‖ = ‖x‖ := norm_algebraMap' _ x
def ι : ℤ_[p] →+* O p := ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict _ fun x => (nq (x : ℚ_[p])).trans_le x.2
theorem norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), nq, Padic.norm_p]
def hf (p : ℕ) [Fact p.Prime] : ℤ_[p] := Ring.inverse 2
theorem two_unit (h : p ≠ 2) : IsUnit (2 : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_def]
  have := KE.kedlaya_padic_norm_two_eq_one h; push_cast; exact this
theorem hf_eq (h : p ≠ 2) : 2 * hf p = 1 := Ring.mul_inverse_cancel _ (two_unit h)
def bo (n k : ℕ) : O p := ι (Ke.bz (hf p) n k)
open Classical in
def toO (x : ℂ_[p]) : O p := if h : ‖x‖ ≤ 1 then ⟨x, h⟩ else 0
theorem toO_eq {x : ℂ_[p]} (h : ‖x‖ ≤ 1) : (toO x : ℂ_[p]) = x := by rw [toO, dif_pos h]
def LegendreCubic₂ (y : ℂ_[p]) : (O p)[X] := X * (X - 1) * (X - C (toO y))
def HasSmallCoefficients (E : (O p)[X]) : Prop := ∃ ϖ : O p, ‖(ϖ : ℂ_[p])‖ < 1 ∧ C ϖ ∣ E
def Reduces (Q : ℂ_[p][X]) (n : ℕ) (R : ℂ_[p][X]) (t : Fin 2 → ℂ_[p]) : Prop := ∃ S : ℂ_[p][X],
  R = (C (t 0) + C (t 1) * X) * Q ^ n + derivative S * Q - C ((n : ℂ_[p]) - 1 / 2) * S * derivative Q
abbrev FunctionalSequence (p : ℕ) [Fact p.Prime] := ℕ → (O p)[X] → ℂ_[p]

structure IsFn (G : (O p)[X]) (ρ : FunctionalSequence p) : Prop where
  add : ∀ n R S, ρ n (R + S) = ρ n R + ρ n S
  smul : ∀ n (c : O p) R, ρ n (C c * R) = c * ρ n R
  up : ∀ n R, ρ (n + 1) (G * R) = ρ n R
  ex : ∀ n S, 2 * ρ n (derivative S) = (2 * n + 1) * ρ (n + 1) (S * derivative G)
def Bd (ρ : FunctionalSequence p) : Prop := ∃ M : ℝ, 0 ≤ M ∧ ∀ n R (D : ℕ), n ≤ D → R.natDegree ≤ D → ‖ρ n R‖ ≤ M * (D + 1) ^ 2
structure Cub (Q : (O p)[X]) : Prop where
  two : p ≠ 2
  mon : Q.Monic
  deg : Q.natDegree = 3
  cop : IsCoprime Q (derivative Q)

variable {G Q E : (O p)[X]} {ρ : FunctionalSequence p}
namespace IsFn
variable (h : IsFn G ρ)
include h
theorem nat (n c : ℕ) (R) : ρ n (c * R) = c * ρ n R := by simpa using h.smul n c R
theorem neg (n R) : ρ n (-R) = -ρ n R := by simpa using h.smul n (-1) R
theorem sub (n R S) : ρ n (R - S) = ρ n R - ρ n S := by rw [sub_eq_add_neg, h.add, h.neg, sub_eq_add_neg]
theorem functional_add_pow_mul (n k R) : ρ (n + k) (G ^ k * R) = ρ n R := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, pow_succ', mul_assoc, h.up, ih]
theorem sum {I : Type} (n) (s : Finset I) (R : I → (O p)[X]) : ρ n (∑ i ∈ s, R i) = ∑ i ∈ s, ρ n (R i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.smul n 0 0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add, ih]
theorem ex' (n S) : 2 * ρ n (derivative S * G) = (2 * n - 1) * ρ n (S * derivative G) := by
  have := h.ex n (S * G)
  rw [derivative_mul, h.add, show S * G * derivative G = G * (S * derivative G) by ring, h.up] at this
  linear_combination this
theorem int {n : ℕ} {c t₀ t₁ : O p} {R S : (O p)[X]} (e : C c * R = (C t₀ + C t₁ * X) * G ^ n +
    2 * derivative S * G - (2 * (n : (O p)[X]) - 1) * S * derivative G) : c * ρ n R = t₀ * ρ 0 1 + t₁ * ρ 0 X := by
  have e' : C c * R = G ^ n * (C t₀ * 1 + C t₁ * X) + ((2 : ℕ) : (O p)[X]) * (derivative S * G) - ((2 * n : ℕ) : (O p)[X]) * (S * derivative G) +
      S * derivative G := by rw [e]; push_cast; ring
  have u := h.functional_add_pow_mul 0 n (C t₀ * 1 + C t₁ * X)
  rw [zero_add] at u
  rw [← h.smul, e', h.add, h.sub, h.add, u, h.add, h.smul, h.smul, h.nat, h.nat]
  push_cast; linear_combination h.ex' n S
end IsFn

theorem Cub.int (h : Cub Q) (n m e e' : ℕ) (he : 2 * n ≤ p ^ (e + 1)) (he' : 2 * m + 1 < p ^ (e' + 1))
    (R : (O p)[X]) (hR : R.natDegree ≤ 3 * n + (m + 1)) : ∃ (S : (O p)[X]) (t₀ t₁ : O p),
    C ((p : O p) ^ e' * (p : O p) ^ e) * R = (C t₀ + C t₁ * X) * Q ^ n +
      2 * derivative S * Q - (2 * (n : (O p)[X]) - 1) * S * derivative Q := by
  obtain ⟨S₁, R₁, -, hR₁, h1⟩ := KE.red_zero h.mon h.deg h.cop n m ((p : O p) ^ e)
    (fun j hj => by
      simpa [map_ofNat] using map_dvd (ι (p := p)) (KE.kedlaya_natCast_dvd_padicInt_pow (p := p) e (2 * j + 1) (by omega) (by omega))) R hR
  have h2u : IsUnit (2 : O p) := by simpa only [map_ofNat] using (two_unit h.two).map (ι (p := p))
  obtain ⟨S₂, t₀, t₁, -, h2⟩ := KE.red_inf h2u h.mon h.deg m ((p : O p) ^ e')
    (fun j hj => by
      simpa [map_ofNat] using map_dvd (ι (p := p)) (KE.kedlaya_natCast_dvd_padicInt_pow (p := p) e' (2 * j + 1) (by omega) (by omega))) R₁ hR₁
  exact ⟨_, t₀, t₁, KE.kedlaya_reduction_combination _ _ _ _ _ _ _ _ _ n h1 h2⟩

theorem p_ne : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
theorem p_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos

theorem IsFn.le (h : IsFn Q ρ) (c : Cub Q) (n m e e' : ℕ) (he : 2 * n ≤ p ^ (e + 1)) (he' : 2 * m + 1 < p ^ (e' + 1))
    (R : (O p)[X]) (hR : R.natDegree ≤ 3 * n + (m + 1)) : ‖ρ n R‖ ≤ max ‖ρ 0 1‖ ‖ρ 0 X‖ * (p ^ e' * p ^ e) := by
  obtain ⟨S, t₀, t₁, k⟩ := c.int n m e e' he he' R hR
  have := congrArg norm (h.int k)
  push_cast at this
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_p, inv_pow, inv_pow, ← mul_inv] at this
  have q := p_pos (p := p)
  rw [mul_comm, ← inv_mul_le_iff₀ (by positivity), this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_) <;> rw [norm_mul] <;>
    exact mul_le_of_le_one_left (norm_nonneg _) (O.le _)

theorem IsFn.le' (h : IsFn Q ρ) (c : Cub Q) (n R) (D : ℕ) (hn : n ≤ D) (hR : R.natDegree ≤ D) :
    ‖ρ n R‖ ≤ max ‖ρ 0 1‖ ‖ρ 0 X‖ * 4 * (D + 1) ^ 2 := by
  have a := Nat.lt_pow_succ_log_self hp.out.one_lt (2 * D + 1)
  have b : ((p : ℝ)) ^ Nat.log p (2 * D + 1) ≤ 2 * (D + 1) := by
    exact_mod_cast (Nat.pow_log_le_self p (x := 2 * D + 1) (by omega)).trans (by omega)
  refine (h.le c n D (Nat.log p (2 * D + 1)) _ (le_trans (by omega) a.le) a R (by omega)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_self_le_mul_self (by positivity) b).trans_eq (by ring)) (by positivity)
theorem IsFn.bd (h : IsFn Q ρ) (c : Cub Q) : Bd ρ := ⟨_, by positivity, h.le' c⟩

abbrev up (R : (O p)[X]) : ℂ_[p][X] := R.map (O p).subtype
theorem Cub.uniq (c : Cub Q) {n R t u} (h : Reduces (up Q) n R t) (h' : Reduces (up Q) n R u) : t = u := by
  obtain ⟨S, h⟩ := h
  obtain ⟨U, h'⟩ := h'
  have := KE.red_uniq (Q := up Q) (c.mon.map (O p).subtype) ((c.mon.natDegree_map _).trans c.deg)
    (by rw [derivative_map]; exact c.cop.map (mapRingHom (O p).subtype)) n (t 0 - u 0) (t 1 - u 1) (S - U)
    (by rw [C_sub, C_sub, derivative_sub]; linear_combination h' - h)
  ext i; fin_cases i
  exacts [sub_eq_zero.1 this.1, sub_eq_zero.1 this.2.1]
theorem red_smul {Q R : ℂ_[p][X]} {n t} (c : ℂ_[p]) (h : Reduces Q n R t) : Reduces Q n (C c * R) (c • t) := by
  obtain ⟨S, h⟩ := h
  exact ⟨C c * S, by simp only [Pi.smul_apply, smul_eq_mul, C_mul, derivative_C_mul]; linear_combination C c * h⟩
theorem Cub.ex (c : Cub Q) (n R) : ∃ t, Reduces (up Q) n (up R) t := by
  have l := fun k => Nat.lt_pow_self (n := k) hp.out.one_lt
  obtain ⟨S, t₀, t₁, k⟩ := c.int n R.natDegree (2 * n) (2 * R.natDegree) (by have := l (2 * n + 1); omega) (l _) R (by omega)
  generalize hc : (p : O p) ^ (2 * R.natDegree) * (p : O p) ^ (2 * n) = a at k
  have a0 : (a : ℂ_[p]) ≠ 0 := by rw [← hc]; simp [hp.out.ne_zero]
  have : Reduces (up Q) n (C (a : ℂ_[p]) * up R) ![t₀, t₁] := ⟨2 * up S, by
    have := congrArg up k
    simp only [up, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_C, map_X,
      ← derivative_map, Polynomial.map_ofNat, Polynomial.map_natCast, Polynomial.map_one] at this
    have e := KE.kedlaya_C_sub_half_mul_two (F := ℂ_[p]) two_ne_zero n
    simp only [derivative_mul, derivative_ofNat]
    exact this.trans (by rw [← e]; simp only [up]; change _ = (C ((O p).subtype t₀) + C ((O p).subtype t₁) * X) * _ + _ - _; ring)⟩
  have := red_smul (a : ℂ_[p])⁻¹ this
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ a0, C_1, one_mul] at this
  exact ⟨_, this⟩
def red (Q : (O p)[X]) (j : Fin 2) : FunctionalSequence p := fun n R => Classical.epsilon (Reduces (up Q) n (up R)) j
theorem Cub.spec (c : Cub Q) (n R) : Reduces (up Q) n (up R) fun j => red Q j n R := Classical.epsilon_spec (c.ex n R)
theorem Cub.fn (c : Cub Q) (j) : IsFn Q (red Q j) where
  add n R S := by
    obtain ⟨U, h⟩ := c.spec n R
    obtain ⟨V, h'⟩ := c.spec n S
    exact congrFun (c.uniq (c.spec n (R + S)) (u := fun j => red Q j n R + red Q j n S) ⟨U + V, by
      simp only [up, Polynomial.map_add, C_add, derivative_add] at *; linear_combination h + h'⟩) j
  smul n a R := congrFun (c.uniq (c.spec n (C a * R)) (by rw [up, up, Polynomial.map_mul, map_C]; exact red_smul (a : ℂ_[p]) (c.spec n R))) j
  up n R := by
    obtain ⟨U, h⟩ := c.spec n R
    exact congrFun (c.uniq (c.spec (n + 1) (Q * R)) (u := fun j => red Q j n R) ⟨U * up Q, by
      simp only [up, Polynomial.map_mul, C_add, C_sub, C_1, derivative_mul, Nat.cast_succ] at *
      linear_combination Q.map (O p).subtype * h⟩) j
  ex n S := by
    obtain ⟨U, h⟩ := c.spec n (derivative S)
    have := congrFun (c.uniq (red_smul ((n : ℂ_[p]) + 1 - 1 / 2) (c.spec (n + 1) (S * derivative Q)))
      (u := fun j => red Q j n (derivative S)) ⟨U * up Q - up S, by
      simp only [up, Polynomial.map_mul, C_add, C_sub, C_1, derivative_mul, derivative_sub, Nat.cast_succ, derivative_map] at *
      linear_combination Q.map (O p).subtype * h⟩) j
    simp only [Pi.smul_apply, smul_eq_mul] at this
    linear_combination -2 * this
theorem Cub.base (c : Cub Q) (a j : Fin 2) : red Q j 0 (X ^ a.1) = if a = j then 1 else 0 :=
  congrFun (c.uniq (c.spec 0 _) (u := fun j => if a = j then 1 else 0) ⟨0, by fin_cases a <;> simp [up]⟩) j
theorem IsFn.eq (h : IsFn Q ρ) (c : Cub Q) (n R) : ρ n R = ∑ j : Fin 2, red Q j n R * ρ 0 (X ^ j.1) := by
  have l := fun k => Nat.lt_pow_self (n := k) hp.out.one_lt
  obtain ⟨S, t₀, t₁, k⟩ := c.int n R.natDegree (2 * n) (2 * R.natDegree) (by have := l (2 * n + 1); omega) (l _) R (by omega)
  generalize hc : (p : O p) ^ (2 * R.natDegree) * (p : O p) ^ (2 * n) = a at k
  have a0 : (a : ℂ_[p]) ≠ 0 := by rw [← hc]; simp [hp.out.ne_zero]
  have e0 := (c.fn 0).int k
  have e1 := (c.fn 1).int k
  have b := c.base
  simp only [Fin.forall_fin_two] at b
  simp at b
  simp only [b] at e0 e1
  refine mul_left_cancel₀ a0 ?_
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  linear_combination h.int k - ρ 0 1 * e0 - ρ 0 X * e1

def sh (E : (O p)[X]) (ρ : FunctionalSequence p) : FunctionalSequence p := fun n R => ∑' k, (bo n k : O p) * ρ (n + k) (R * E ^ k)
def pw (m : ℕ) (ρ : FunctionalSequence p) : FunctionalSequence p := fun n => ρ ((2 * m + 1) * n + m)
def pull (m : ℕ) (Q Q' u : (O p)[X]) (ρ : FunctionalSequence p) : FunctionalSequence p := fun n R => sh (Q'.comp u - Q ^ (2 * m + 1)) (pw m ρ) n (derivative u * R.comp u)
def sg (a b : Fin 2) : ℂ_[p] := if a = b then 1 else -1
def PullbackMatrix₂ (m : ℕ) (u : (O p)[X]) (y y' : ℂ_[p]) : M2 ℂ_[p] := fun a b : Fin 2 => sg a b * pull m (LegendreCubic₂ y) (LegendreCubic₂ y') u (red (LegendreCubic₂ y) b) 0 (X ^ a.1)
def CubicTransportElement : TransportType := fun p _ => PullbackMatrix₂ (p / 2) (X ^ p)
def ShiftMatrix₂ (y x : ℂ_[p]) : M2 ℂ_[p] := fun a b : Fin 2 => sg a b * sh (LegendreCubic₂ x - LegendreCubic₂ y) (red (LegendreCubic₂ y) b) 0 (X ^ a.1)
theorem O.unit {x : O p} (h : ‖(x : ℂ_[p])‖ = 1) : IsUnit x :=
  .of_mul_eq_one ⟨(x : ℂ_[p])⁻¹, by change ‖_‖ ≤ 1; rw [norm_inv, h, inv_one]⟩
    (Subtype.ext (mul_inv_cancel₀ (by rw [← norm_ne_zero_iff, h]; exact one_ne_zero)))
theorem cubic_condition_legendre_cubic (h2 : p ≠ 2) {y : ℂ_[p]} (g : Gd y) : Cub (LegendreCubic₂ y) := by
  have e : LegendreCubic₂ y = (X - C 0) * (X - C 1) * (X - C (toO y)) := by simp [LegendreCubic₂]
  have a : IsUnit (toO y) := O.unit (by rw [toO_eq g.1.le, g.1])
  have b : IsUnit (1 - toO y) := O.unit (by push_cast; rw [toO_eq g.1.le, norm_sub_rev, g.2])
  rw [e]
  exact ⟨h2, ((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_sub_C _), by compute_degree!,
    (separable_X_sub_C.mul separable_X_sub_C (isCoprime_X_sub_C_of_isUnit_sub (by simp))).mul separable_X_sub_C
      (.mul_left (isCoprime_X_sub_C_of_isUnit_sub (by simpa using a)) (isCoprime_X_sub_C_of_isUnit_sub b))⟩

end MumfordTateTateForms.LG.Sd.K
