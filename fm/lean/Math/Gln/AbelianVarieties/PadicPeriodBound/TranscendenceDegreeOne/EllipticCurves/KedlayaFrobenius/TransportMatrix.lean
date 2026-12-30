import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.KedlayaFrobenius.FrobeniusCommutesWithShift

open Polynomial Filter Finset Topology
noncomputable section
namespace MumfordTateTateForms.LG.Ke
variable {p : ℕ} [hp : Fact p.Prime] {G Q E : ℤ_[p][X]} {ρ : KedlayaClassFunctional p} {h : ℤ_[p]}

def Tm (h : ℤ_[p]) (Q : ℤ_[p][X]) : GP.M2 ℚ_[p] := .of fun a b => fr h Q (red Q b) 0 (X ^ a.1)
def KedlayaTransportMatrix (h : ℤ_[p]) (Q E : ℤ_[p][X]) : GP.M2 ℚ_[p] := .of fun a b => sh h E (red Q b) 0 (X ^ a.1)
theorem sh_lin {r : Fin 2 → KedlayaClassFunctional p} (f : ∀ j, IsFn G (r j)) (b : ∀ j, Bd (r j)) (hE : (p : ℤ_[p][X]) ∣ E) {c : Fin 2 → ℚ_[p]}
    (e : ∀ n R, ρ n R = ∑ j, r j n R * c j) (n R) : sh h E ρ n R = ∑ j, sh h E (r j) n R * c j := by
  simp only [sh, e, mul_sum, ← mul_assoc, ← tsum_mul_right]
  exact Summable.tsum_finsetSum fun j _ => ((f j).summable_padic_series_terms (b j) hE _ _ _).mul_right _
theorem flat (c : Cub Q) (c' : Cub (Q + E)) (hE : (p : ℤ_[p][X]) ∣ E) (hh : 2 * h = 1) :
    Tm h (Q + E) * KedlayaTransportMatrix h Q E = KedlayaTransportMatrix h Q E * Tm h Q := by
  ext a b
  have f := c.fn b
  have := fr_sh f (f.bd c) c.mon hE c.two hh (X ^ a.1)
  rw [sh_lin c.fn (fun j => (c.fn j).bd c) hE ((f.fr (f.bd c) c.two hh).eq c), fr,
    sh_lin (ρ := pw (sh h E (red Q b))) (fun j => (c'.fn j).pw c.two) (fun j => ((c'.fn j).bd c').pw) (frob_dvd _)
      (fun n R => (f.sh (f.bd c) hE hh).eq c' _ R)] at this
  exact this
theorem binomial_cast_eq_choose_neg_half (hh : 2 * h = 1) (k) : ((bz h 0 k : ℤ_[p]) : ℚ_[p]) = (Ring.choose (-1 / 2 : ℚ) k : ℚ) := by
  have hq : 2 * (h : ℚ_[p]) = 1 := by exact_mod_cast congrArg ((↑) : _ → ℚ_[p]) hh
  refine (Ring.map_choose PadicInt.Coe.ringHom _ k).trans (.trans ?_ (Ring.map_choose (Rat.castHom ℚ_[p]) _ k).symm)
  congr 1; rw [Nat.cast_zero, neg_zero, zero_sub, map_neg]; simp only [eq_ratCast]; push_cast
  change -(h : ℚ_[p]) = _; linear_combination (-1 / 2) * hq
def tm (h : ℤ_[p]) (Q : ℤ_[p][X]) (k : ℕ) (a b : Fin 2) : ℚ_[p] :=
  (bz h 0 k : ℤ_[p]) * red Q b (p * k + p / 2) ((p : ℤ_[p][X]) * X ^ (p * a.1 + (p - 1)) * (expand _ p Q - Q ^ p) ^ k)
theorem hasSum_transportTerm (c : Cub Q) (a b) : HasSum (fun k => tm h Q k a b) (Tm h Q a b) :=
  hs_congr (((c.fn b).pw c.two).summable_padic_series_terms ((c.fn b).bd c).pw (frob_dvd Q) (bz h 0) 0 _).hasSum fun k => by
    rw [tm, pw, zero_add, map_pow, expand_X, pow_add, pow_mul]; congr 2; ring
theorem isFrob_iff (c : Cub Q) (hh : 2 * h = 1) (T) : GP.IsFrob (up Q) T ↔ T = Tm h Q := by
  have r : ∀ k (a : Fin 2), GP.Reduces (up Q) (p * k + p / 2) (C ((p * Ring.choose (-1 / 2 : ℚ) k : ℚ) : ℚ_[p]) * X ^ (p * a.1 + (p - 1)) *
      (expand ℚ_[p] p (up Q) - up Q ^ p) ^ k) (tm h Q k a) := fun k a => by
    convert red_smul ((bz h 0 k : ℤ_[p]) : ℚ_[p]) (c.spec (p * k + p / 2)
      ((p : ℤ_[p][X]) * X ^ (p * a.1 + (p - 1)) * (expand _ p Q - Q ^ p) ^ k)) using 1
    · rw [binomial_cast_eq_choose_neg_half hh]; simp [up, map_expand]; ring
    · rfl
  refine ⟨fun ⟨t, ht, s⟩ => ?_, fun e => ⟨tm h Q, r, e ▸ hasSum_transportTerm c⟩⟩
  ext a b
  exact (s a b).unique (hs_congr (hasSum_transportTerm c a b) fun k => congrFun (c.uniq (ht k a) (r k a)) b)
theorem norm_transportTerm_le (c : Cub Q) (k) (a b : Fin 2) (hk : a.1 ≤ k) : ‖tm h Q k a b‖ ≤ (p : ℝ)⁻¹ := by
  have o := odd_p c.two
  have p2 := hp.out.two_le
  obtain ⟨F, hF⟩ := frob_dvd Q
  have d : F.natDegree ≤ 3 * p - 1 := by
    have := natDegree_C_mul (p := F) (a := (p : ℤ_[p])) (by simp [hp.out.ne_zero])
    rw [← this, map_natCast, ← hF]
    have m1 := c.mon.expand hp.out.pos
    have m2 := c.mon.pow p
    have d1 : (expand _ p Q).natDegree = 3 * p := by rw [natDegree_expand, c.deg]
    have d2 : (Q ^ p).natDegree = 3 * p := by rw [c.mon.natDegree_pow, c.deg, mul_comm]
    refine natDegree_le_pred ((natDegree_sub_le _ _).trans (by omega)) ?_
    rw [coeff_sub, ← d2, m2.coeff_natDegree, d2, ← d1, m1.coeff_natDegree, sub_self]
  have e : (p : ℤ_[p][X]) * X ^ (p * a.1 + (p - 1)) * ((p : ℤ_[p][X]) * F) ^ k = C ((p : ℤ_[p]) ^ (k + 1)) * (X ^ (p * a.1 + (p - 1)) * F ^ k) := by
    rw [C_pow, map_natCast]; ring
  have l := (c.fn b).le c (p * k + p / 2) (p / 2 - 1) k 0 (KE.kedlaya_two_mul_pole_order_le_pow_succ (by omega) k) (by rw [zero_add, pow_one]; omega)
    (X ^ (p * a.1 + (p - 1)) * F ^ k) (natDegree_mul_le.trans ((add_le_add (natDegree_X_pow_le _) (natDegree_pow_le_of_le k d)).trans (by
      have : k * (3 * p - 1) + k = 3 * (p * k) := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]; ring
      fin_cases a <;> simp at hk ⊢ <;> omega)))
  have m : max ‖red Q b 0 1‖ ‖red Q b 0 X‖ = 1 := by
    have h0 := c.base 0 b
    have h1 := c.base 1 b
    fin_cases b <;> simp at h0 h1 <;> simp [h0, h1]
  have q := p_pos (p := p)
  rw [tm, hF, e, (c.fn b).smul, norm_mul, norm_mul]; push_cast; rw [norm_pow, Padic.norm_p]
  refine (mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)).trans
    ((mul_le_mul_of_nonneg_left l (by positivity)).trans_eq ?_)
  rw [m, inv_pow]; field_simp; ring

theorem IsFn.par (f : IsFn (X ^ 3 - X) ρ) : IsFn (X ^ 3 - X) fun n R => (-1) ^ n * ρ n (R.comp (-X)) where
  add n R S := by rw [add_comp, f.add, mul_add]
  smul n c R := by rw [mul_comp, C_comp, f.smul]; ring
  up n R := by
    rw [show comp ((X ^ 3 - X) * R) (-X) = -((X ^ 3 - X) * R.comp (-X)) by simp; ring, f.neg, f.up]; ring
  ex n S := by
    have := f.ex n (S.comp (-X))
    rw [derivative_comp, derivative_neg, derivative_X, neg_mul, one_mul, f.neg] at this
    rw [show comp (S * derivative (X ^ 3 - X)) (-X) = S.comp (-X) * derivative (X ^ 3 - X) by simp [derivative_X_pow]]
    linear_combination (-1) ^ (n + 1) * this
theorem transportMatrix_off_diagonal (c : Cub (p := p) (X ^ 3 - X)) (h4 : p % 4 = 1) (k) {a b : Fin 2} (ab : a ≠ b) : tm h (X ^ 3 - X) k a b = 0 := by
  have o : Odd p := Nat.odd_iff.2 (by omega)
  have e1 : Even (p - 1) := Nat.even_iff.2 (by omega)
  have e2 : Even (p / 2) := Nat.even_iff.2 (by omega)
  rw [tm]
  generalize hR : (p : ℤ_[p][X]) * _ * _ = R
  have e : R.comp (-X) = C ((-1) ^ (a.1 + k)) * R := by
    have : (expand _ p (X ^ 3 - X) - (X ^ 3 - X) ^ p : ℤ_[p][X]).comp (-X) = -(expand _ p (X ^ 3 - X) - (X ^ 3 - X) ^ p) := by
      simp only [map_sub, map_pow, expand_X, sub_comp, pow_comp, X_comp, o.neg_pow]
      rw [show ((-X) ^ 3 - -X : ℤ_[p][X]) = -(X ^ 3 - X) by ring, o.neg_pow]; ring
    rw [← hR, mul_comp, mul_comp, pow_comp, pow_comp, this, X_comp, natCast_comp, pow_add, pow_add X, pow_mul, pow_mul, o.neg_pow,
      e1.neg_pow, neg_pow (X ^ p : ℤ_[p][X]), neg_pow (_ : ℤ_[p][X]) k, C_pow, C_neg, C_1]; ring
  have := (c.fn b).par.eq c (p * k + p / 2) R
  have h0 := c.base 0 b
  have h1 := c.base 1 b
  simp only [e, (c.fn b).smul, Fin.sum_univ_two, pow_add, pow_mul, o.neg_one_pow, e2.neg_one_pow] at this
  have s : ((-1 : ℚ_[p]) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  refine mul_eq_zero_of_right _ ?_
  generalize p * k + p / 2 = n at *
  fin_cases a <;> fin_cases b <;> simp at ab h0 h1 <;> simp [(c.fn _).neg, h0, h1, ← mul_assoc, s] at this ⊢ <;>
    first | exact this | linear_combination (1 / 2) * this | linear_combination (-1 / 2) * this

theorem IsFn.r1 (f : IsFn (X ^ 3 - X) ρ) (b n : ℕ) : (2 * b - 6 * n + 5) * ρ n (X ^ (b + 3)) = (2 * b - 2 * n + 3) * ρ n (X ^ (b + 1)) := by
  have := f.ex' n (X ^ (b + 1))
  rw [show derivative (X ^ (b + 1)) * (X ^ 3 - X : ℤ_[p][X]) = ((b + 1 : ℕ) : ℤ_[p][X]) * (X ^ (b + 3) - X ^ (b + 1)) by
      rw [derivative_X_pow, map_natCast, Nat.add_sub_cancel]; ring,
    show X ^ (b + 1) * derivative (X ^ 3 - X : ℤ_[p][X]) = ((3 : ℕ) : ℤ_[p][X]) * X ^ (b + 3) - X ^ (b + 1) by
      rw [derivative_sub, derivative_X_pow, map_natCast, derivative_X]; ring, f.nat, f.sub, f.sub, f.nat] at this
  push_cast at this; linear_combination this
theorem IsFn.r2 (f : IsFn (X ^ 3 - X) ρ) (a n : ℕ) : (4 * n + 2) * ρ (n + 1) (X ^ (a + 3)) = (2 * a - 2 * n + 1) * ρ n (X ^ a) := by
  have := f.r1 a (n + 1)
  rw [← f.up n, show (X ^ 3 - X : ℤ_[p][X]) * X ^ a = X ^ (a + 3) - X ^ (a + 1) by ring, f.sub]
  push_cast at this; linear_combination -this
theorem unit {m : ℕ} (h : ¬p ∣ m) : ‖(m : ℚ_[p])‖ = 1 := by
  simpa using PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 h)
theorem step {a b : ℕ} {x y : ℚ_[p]} (e : a * x = b * y) (ha : ¬p ∣ a) (hb : ¬p ∣ b) (hy : ‖y‖ = 1) : ‖x‖ = 1 := by
  simpa [unit ha, unit hb, hy] using congrArg norm e
theorem transportTerm_one (c : Cub (p := p) (X ^ 3 - X)) (h4 : p % 4 = 1) : ‖tm (p := p) h (X ^ 3 - X) 0 1 1‖ = 1 := by
  obtain ⟨d, hd⟩ : ∃ d, p = 4 * d + 5 := ⟨p / 4 - 1, by have := hp.out.two_le; omega⟩
  have hq : (p : ℚ_[p]) = 4 * d + 5 := by exact_mod_cast congrArg (Nat.cast : ℕ → ℚ_[p]) hd
  have f := c.fn 1
  have b := c.base 1 1
  rw [tm, binomialTerm_zero, pow_zero, mul_one, f.nat]
  generalize red (p := p) _ 1 = ρ at *
  have A : ∀ j ≤ d, ‖ρ 0 (X ^ (2 * j + 1))‖ = 1 := fun j => by
    induction j with
    | zero => simp at b; simp [b]
    | succ j ih =>
     exact fun hj => step (a := 4 * j + 5) (b := 4 * j + 3) (by have := f.r1 (2 * j) 0; push_cast at *; linear_combination this)
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) (ih (by omega))
  have B : ∀ j ≤ 2 * d + 2, ‖p * ρ j (X ^ (2 * d + 3 + 3 * j))‖ = 1 := fun j => by
    induction j with
    | zero =>
     exact fun _ => step (a := 1) (b := 4 * d + 3) (by have := f.r1 (2 * d) 0; rw [hq]; push_cast at *; linear_combination this)
      hp.out.not_dvd_one (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) (A d le_rfl)
    | succ j ih =>
      intro hj
      have n : ¬p ∣ 2 * (2 * j + 1) := hp.out.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      refine step (b := p + 2 * (2 * j + 1)) ?_ n (by rwa [Nat.dvd_add_right dvd_rfl]) (ih (by omega))
      have := f.r2 (2 * d + 3 + 3 * j) j
      rw [show 2 * d + 3 + 3 * (j + 1) = 2 * d + 3 + 3 * j + 3 by ring]
      push_cast at *; linear_combination p * this - p * ρ j (X ^ (2 * d + 3 + 3 * j)) * hq
  have := B _ le_rfl
  rw [show 2 * d + 3 + 3 * (2 * d + 2) = p * 1 + (p - 1) by omega, show 2 * d + 2 = p * 0 + p / 2 by omega] at this
  simpa using this
theorem transportSum_diag (c : Cub (p := p) (X ^ 3 - X)) (h4 : p % 4 = 1) : ∃ α β, α ≠ β ∧ Tm h (X ^ 3 - X) = !![α, 0; 0, β] := by
  have z : ∀ a b, a ≠ b → Tm h (X ^ 3 - X) a b = 0 := fun a b ab =>
    (hasSum_transportTerm c a b).unique (hs_congr hasSum_zero fun k => transportMatrix_off_diagonal c h4 k ab)
  refine ⟨Tm h (X ^ 3 - X) 0 0, Tm h (X ^ 3 - X) 1 1, fun e => ?_, by
    ext a b; fin_cases a <;> fin_cases b <;> simp [z]⟩
  rw [← (hasSum_transportTerm c _ _).tsum_eq, ← (hasSum_transportTerm c _ _).tsum_eq, (hasSum_transportTerm c 1 1).summable.tsum_eq_zero_add, ← sub_eq_iff_eq_add, sub_eq_add_neg] at e
  have := transportTerm_one (h := h) c h4
  rw [← e] at this
  refine (this.ge.trans ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_tsum_le_of_forall_le
    fun k => norm_transportTerm_le c k 0 0 (Nat.zero_le _)) ((norm_neg _).trans_le (IsUltrametricDist.norm_tsum_le_of_forall_le
    fun k => norm_transportTerm_le c _ 1 1 (by simp)))))).not_gt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))

end MumfordTateTateForms.LG.Ke
