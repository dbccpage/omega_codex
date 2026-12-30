import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.TaylorShifts.DividedPowers

open Finset.HasAntidiagonal
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.N
variable {q n n' g r : ℕ} [Fact q.Prime] {κ : Type} {Y : Amb q n g κ} {Y' : Amb q n' g κ}
theorem hs_cauchy {B : Type} [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B] {u v w : (Fin r → ℕ) → B} {a b}
    (h : HasSum u a) (h' : HasSum v b) (e : ∀ c : Fin r →₀ ℕ, w c = ∑ p ∈ antidiagonal c, u p.1 * v p.2) : HasSum w (a * b) := by
  have h1 := summable_on_prod_of_summable h.summable h'.summable
  have h2 := h.mul h' h1
  exact hs_anti h2 e
theorem dp_zero (t : Fin r → Y.A) : Y.dp t 0 = 1 := by simp [Amb.dp]
theorem dp_succ (t : Fin r → Y.A) (a s) : Y.dp t (a + Pi.single s 1) * (a s + 1) = t s * Y.dp t a := by
  have e1 : ∏ u, ((a + Pi.single s 1 : Fin r → ℕ) u).factorial = (a s + 1) * ∏ u, (a u).factorial := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), ← Finset.mul_prod_erase _ (fun u => (a u).factorial) (Finset.mem_univ s),
      ← mul_assoc, ← Nat.factorial_succ]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun u hu => by simp [Finset.ne_of_mem_erase hu]
  have e2 : ∏ u, t u ^ (a + Pi.single s 1 : Fin r → ℕ) u = t s * ∏ u, t u ^ a u := by
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [mul_comm, Finset.prod_eq_single s (fun b _ e => by simp [e]) (by simp)]
    simp
  have e3 : ((a s : Y.A) + 1) = algebraMap ℚ_[q] _ ((a s + 1 : ℕ) : ℚ_[q]) := by simp
  rw [Amb.dp, Amb.dp, e1, e2, e3, mul_comm, ← Algebra.smul_def, smul_smul, Nat.cast_mul, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)), one_mul, mul_smul_comm]
theorem dp_one (t : Fin r → Y.A) (s) : Y.dp t (Pi.single s 1) = t s := by
  simpa [dp_zero] using dp_succ t 0 s
theorem dp_add (t t' : Fin r → Y.A) (c : Fin r →₀ ℕ) : Y.dp (t + t') c = ∑ p ∈ antidiagonal c, Y.dp t p.1 * Y.dp t' p.2 := by
  refine ser_mul (ode (K := ℚ_[q]) {ser (Y.dp (t + t')) - ser (Y.dp t) * ser (Y.dp t')} ?_ ?_ rfl) c
  · rintro _ rfl
    simp [MvPowerSeries.coeff_mul, ser_coeff, dp_zero, -MvPowerSeries.coeff_zero_eq_constantCoeff]
  · rintro _ rfl s
    refine Submodule.mem_span_singleton.2 ⟨t s + t' s, ?_⟩
    rw [map_sub, Derivation.leibniz, pderiv_series_of_recurrence (dp_succ _ · s), pderiv_series_of_recurrence (dp_succ _ · s), pderiv_series_of_recurrence (dp_succ _ · s)]
    simp only [Algebra.smul_def, Pi.add_apply, map_add, Algebra.algebraMap_self, RingHom.id_apply]
    ring
theorem dp_kill {t : Fin r → Y.A} {a : Fin r → ℕ} {s} (ha : a s ≠ 0) (ht : t s = 0) : Y.dp t a = 0 := by
  rw [Amb.dp, Finset.prod_eq_zero (f := fun s => t s ^ a s) (Finset.mem_univ s) (by simp [ha, ht]), smul_zero]
theorem dp_der (D : Derivation ℤ Y.A Y.A) (t : Fin r → Y.A) (a) :
    D (Y.dp t a) = ∑ s, (if a s = 0 then 0 else Y.dp t (a - Pi.single s 1)) * D (t s) := by
  induction a using ind with
  | h0 => simp [dp_zero]
  | h1 a s ih =>
    refine sub_eq_zero.1 (eq_zero_of_mul_natCast_eq_zero (K := ℚ_[q]) (Nat.succ_ne_zero (a s)) ?_)
    have e := congrArg D (dp_succ t a s)
    rw [D.leibniz, D.leibniz, ih] at e
    simp only [map_add, Derivation.map_natCast, Derivation.map_one_eq_zero, smul_eq_mul, add_zero, mul_zero, zero_add] at e
    have e2 : ∀ u, (if (a + Pi.single s 1 : Fin r → ℕ) u = 0 then 0 else Y.dp t (a + Pi.single s 1 - Pi.single u 1)) * (a s + 1) =
        t s * (if a u = 0 then 0 else Y.dp t (a - Pi.single u 1)) + if u = s then Y.dp t a else 0 := by
      intro u
      by_cases z : a u = 0
      · by_cases h : u = s
        · subst h; simp [z]
        · simp [z, h]
      · obtain ⟨a, rfl⟩ := split z
        rw [if_neg z, if_neg (by simp), add_right_comm, add_tsub_cancel_right, add_tsub_cancel_right, ← dp_succ]
        by_cases h : u = s
        · subst h; simp; ring
        · simp [h, Pi.single_eq_of_ne' h]
    rw [sub_mul, Finset.sum_mul, Nat.cast_succ, mul_comm, e]
    simp only [mul_right_comm _ (D _), e2, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    simp

variable (d : Fin r → Derivation ℤ Y.A Y.A) (F : Amb.Hm Y Y') (t : Fin r → Y'.A)
abbrev tm (x : Y.A) (a : Fin r → ℕ) : Y'.A := Y'.dp t a * F (mon (fun s => d s) a x)
theorem taylorTerm_add (x y a) : tm d F t (x + y) a = tm d F t x a + tm d F t y a := by
  rw [tm, show mon _ a (x + y) = _ from (monH d a).map_add x y, map_add, mul_add]; rfl
theorem taylorTerm_zero (x) : tm d F t x 0 = F x := by rw [tm, dp_zero, mon_zero, one_mul]
variable {d} (hd : ∀ s t x, d s (d t x) = d t (d s x))
include hd
theorem taylorTerm_single (x s) : tm d F t x (Pi.single s 1) = t s * F (d s x) := by
  have := mon_succ hd 0 s x
  rw [zero_add, mon_zero] at this
  rw [tm, dp_one, this]
theorem taylorTerm_succ (x s a) : tm d F t x (a + Pi.single s 1) * (a s + 1) = t s * tm d F t (d s x) a := by
  rw [tm, mon_succ hd, mul_right_comm, dp_succ, mul_assoc]
theorem taylorTerm_mul (x y) (c : Fin r →₀ ℕ) : tm d F t (x * y) c = ∑ p ∈ antidiagonal c, tm d F t x p.1 * tm d F t y p.2 := by
  let Q := fun x y => ser (tm d F t (x * y)) - ser (tm d F t x) * ser (tm d F t y)
  refine ser_mul (ode (K := ℚ_[q]) {f | ∃ x y, f = Q x y} ?_ ?_ ⟨x, y, rfl⟩) c
  · rintro _ ⟨x, y, rfl⟩
    simp [Q, MvPowerSeries.coeff_mul, ser_coeff, taylorTerm_zero, -MvPowerSeries.coeff_zero_eq_constantCoeff]
  · rintro _ ⟨x, y, rfl⟩ s
    have e : ser (tm d F t (d s (x * y))) = ser (tm d F t (x * d s y)) + ser (tm d F t (d s x * y)) := by
      ext c
      rw [map_add, ser_coeff, ser_coeff, ser_coeff, ← taylorTerm_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y]
    have : MvPowerSeries.pderiv (R := Y'.A) s (Q x y) = t s • (Q x (d s y) + Q (d s x) y) := by
      simp only [Q]
      rw [map_sub, Derivation.leibniz, pderiv_series_of_recurrence (taylorTerm_succ F t hd _ s), pderiv_series_of_recurrence (taylorTerm_succ F t hd _ s), pderiv_series_of_recurrence (taylorTerm_succ F t hd _ s), e]
      simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (add_mem (Submodule.subset_span ⟨_, _, rfl⟩) (Submodule.subset_span ⟨_, _, rfl⟩))
theorem hs_const {x} (hx : ∀ s, d s x = 0 ∨ t s = 0) : HasSum (tm d F t x) (F x) := by
  rw [← taylorTerm_zero d F t]
  refine hasSum_single 0 fun a ha => ?_
  obtain ⟨s, hs⟩ := Function.ne_iff.1 ha
  rcases hx s with h | h
  · rw [tm, mon_kill hd (by simp) hs h, map_zero, mul_zero]
  · rw [tm, dp_kill hs h, zero_mul]
theorem hs_mul {x y a b} (h : HasSum (tm d F t x) a) (h' : HasSum (tm d F t y) b) : HasSum (tm d F t (x * y)) (a * b) :=
  hs_cauchy h h' (taylorTerm_mul F t hd x y)
theorem ex_hom (h : ∀ x, Summable (tm d F t x)) : ∃ F' : Amb.Hm Y Y', ∀ x, HasSum (tm d F t x) (F' x) :=
  ⟨{ toFun := fun x => ∑' a, tm d F t x a
     map_one' := by rw [(hs_const F t hd (by simp)).tsum_eq, map_one]
     map_zero' := by rw [(hs_const F t hd (by simp)).tsum_eq, map_zero]
     map_mul' := fun x y => (hs_mul F t hd (h x).hasSum (h y).hasSum).tsum_eq
     map_add' := fun x y => by rw [← (h x).tsum_add (h y)]; exact tsum_congr (taylorTerm_add d F t x y) }, fun x => (h x).hasSum⟩
variable {F t}
theorem hs_add {F' : Amb.Hm Y Y'} {t' x y} (h : ∀ x, HasSum (tm d F t x) (F' x)) (h' : HasSum (tm d F' t' x) y)
    (hs : Summable fun p : (Fin r → ℕ) × (Fin r → ℕ) => Y'.dp t' p.1 * tm d F t (mon (fun s => d s) p.1 x) p.2) :
    HasSum (tm d F (t + t') x) y := by
  obtain ⟨z, h1⟩ := hs
  have h2 : HasSum (tm d F' t' x) z := h1.prod_fiberwise fun b => by
    have := (h (mon (fun s => d s) b x)).mul_left (Y'.dp t' b)
    exact this
  obtain rfl : z = y := h2.unique h'
  refine hs_anti h1 fun c => ?_
  rw [tm, add_comm t, dp_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.1 hp, Finsupp.coe_add, add_comm (⇑p.1), mon_add hd, mul_assoc]
theorem hs_der {F' : Amb.Hm Y Y'} (h : ∀ x, HasSum (tm d F t x) (F' x)) (D : Derivation ℤ Y'.A Y'.A) (hD : ∀ x, ‖D x‖ ≤ ‖x‖) (x) :
    HasSum (fun a => Y'.dp t a * D (F (mon (fun s => d s) a x))) (D (F' x) - ∑ s, F' (d s x) * D (t s)) := by
  have h1 := (h x).map D (AddMonoidHomClass.continuous_of_bound D 1 (by simpa using hD))
  have h2 : ∀ s, HasSum (fun a : Fin r → ℕ => (if a s = 0 then 0 else Y'.dp t (a - Pi.single s 1)) * F (mon (fun s => d s) a x)) (F' (d s x)) := by
    intro s
    refine ((add_left_injective (Pi.single s 1)).hasSum_iff fun a ha => ?_).1 ?_
    · rw [if_pos, zero_mul]
      by_contra z
      obtain ⟨a, rfl⟩ := split z
      exact ha ⟨a, rfl⟩
    · refine (congrArg (HasSum · _) (funext fun a => ?_)).mp (h (d s x))
      rw [Function.comp, if_neg (by simp), add_tsub_cancel_right, mon_succ hd]
  convert h1.sub (hasSum_sum fun s _ => (h2 s).mul_right (D (t s))) using 2 with a
  simp only [Function.comp, tm, Derivation.leibniz, dp_der, smul_eq_mul, Finset.mul_sum]
  rw [add_sub_assoc, ← Finset.sum_sub_distrib, Finset.sum_eq_zero (fun s _ => by ring), add_zero]

end MumfordTateTateForms.LG.LevelRing.N
