import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.Nonvanishing
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.FunctionalEquationPowerSeries
open Cv Cv.GodementJacquetCoefficient Cv.WhittakerUnfolding B2 ConverseTheoremTwists
variable {Om : Type} [Field Om]
def PowerEulerPolynomial (d : ℕ) (A : Multiset Om) : Om[X] := (A.map fun y => 1 - C y * X ^ d).prod
theorem powerEulerPolynomial_add (d : ℕ) (A B : Multiset Om) : PowerEulerPolynomial d (A + B) = PowerEulerPolynomial d A * PowerEulerPolynomial d B := by simp [PowerEulerPolynomial]
theorem eval_Ld (d : ℕ) (A : Multiset Om) (T : Om) : (PowerEulerPolynomial d A).eval T = InverseLocalEulerFactorValue A (T ^ d) := by simp [PowerEulerPolynomial, InverseLocalEulerFactorValue, eval_multiset_prod]
theorem powerEulerPolynomial_eval_zero {d : ℕ} (hd : d ≠ 0) (A : Multiset Om) : (PowerEulerPolynomial d A).eval 0 = 1 := by simp [eval_Ld, hd, InverseLocalEulerFactorValue]
theorem Ld_ne_zero {d : ℕ} (hd : d ≠ 0) (A : Multiset Om) : PowerEulerPolynomial d A ≠ 0 := fun h => by simpa [h] using powerEulerPolynomial_eval_zero hd A
theorem prod_one_sub_eq_powerEulerPolynomial_one (A : Multiset Om) : (A.map fun b => 1 - C b * X).prod = PowerEulerPolynomial 1 A := by simp [PowerEulerPolynomial]
theorem roots_Ld_one {A : Multiset Om} (h : 0 ∉ A) : (PowerEulerPolynomial 1 A).roots = A.map (·⁻¹) := by
  induction A using Multiset.induction_on with
  | empty => simp [PowerEulerPolynomial]
  | cons a A ih =>
    rw [Multiset.mem_cons, not_or] at h
    have e : PowerEulerPolynomial 1 {a} = C (-a) * (X - C a⁻¹) := by
      have : C a * C a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ (Ne.symm h.1), map_one]
      simp only [PowerEulerPolynomial, Multiset.map_singleton, Multiset.prod_singleton, map_neg]
      linear_combination -this
    rw [← Multiset.singleton_add, powerEulerPolynomial_add, roots_mul (mul_ne_zero (Ld_ne_zero one_ne_zero _) (Ld_ne_zero one_ne_zero _)), ih h.2, e,
      roots_C_mul _ (neg_ne_zero.2 (Ne.symm h.1)), roots_X_sub_C, Multiset.map_add, Multiset.map_singleton]
theorem powerEulerPolynomial_injective {d : ℕ} (hd : d ≠ 0) {A B : Multiset Om} (hA : 0 ∉ A) (hB : 0 ∉ B) (h : PowerEulerPolynomial d A = PowerEulerPolynomial d B) : A = B := by
  have e : ∀ A : Multiset Om, PowerEulerPolynomial d A = expand Om d (PowerEulerPolynomial 1 A) := fun A => by simp [PowerEulerPolynomial, map_multiset_prod]
  rw [e, e, expand_inj (Nat.pos_of_ne_zero hd)] at h
  exact Multiset.map_injective inv_injective (by rw [← roots_Ld_one hA, h, roots_Ld_one hB])
theorem flip {B : Multiset Om} (h : 0 ∉ B) {x : Om} (hx : x ≠ 0) : InverseLocalEulerFactorValue B x⁻¹ * x ^ B.card = (B.map (-·)).prod * InverseLocalEulerFactorValue (B.map (·⁻¹)) x := by
  induction B using Multiset.induction_on with
  | empty => simp [InverseLocalEulerFactorValue]
  | cons a A ih =>
    rw [Multiset.mem_cons, not_or] at h
    have := ih h.2
    have a0 := Ne.symm h.1
    simp only [InverseLocalEulerFactorValue, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ] at this ⊢
    have e : (1 - a * x⁻¹) * x = -a * (1 - a⁻¹ * x) := by field_simp; ring
    rw [mul_mul_mul_comm (-a), ← this, ← e]; ring
theorem Ld_eval_inv_functional_equation (d : ℕ) {B : Multiset Om} (h : 0 ∉ B) {q : Om} (hq : q ≠ 0) : ∃ (c : Om) (n : ℕ), c ≠ 0 ∧ ∀ T, T ≠ 0 →
    (PowerEulerPolynomial d B).eval (q⁻¹ * T⁻¹) * T ^ n = c * (PowerEulerPolynomial d (B.map (q ^ d / ·))).eval T := by
  refine ⟨(B.map (-·)).prod / (q ^ d) ^ B.card, d * B.card, div_ne_zero (Multiset.prod_ne_zero (by simpa using h)) (by positivity), fun T hT => ?_⟩
  have := flip h (x := (q * T) ^ d) (pow_ne_zero _ (mul_ne_zero hq hT))
  have e : InverseLocalEulerFactorValue (B.map (·⁻¹)) ((q * T) ^ d) = InverseLocalEulerFactorValue (B.map (q ^ d / ·)) (T ^ d) := by
    simp only [InverseLocalEulerFactorValue, Multiset.map_map, Function.comp]
    congr 2; funext b; ring
  rw [eval_Ld, eval_Ld, ← mul_inv, inv_pow, ← e, div_mul_eq_mul_div, ← this, mul_pow, mul_pow, pow_mul]
  field_simp
theorem eq_of [Infinite Om] {p q : Om[X]} (hp : p.eval 0 = 1) (hq : q.eval 0 = 1) {c c' : Om} {n n' : ℕ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (h : ∀ T, T ≠ 0 → c * p.eval T * T ^ n = c' * q.eval T * T ^ n') : p = q := by
  wlog hn : n ≤ n' generalizing p q c c' n n'
  · exact (this hq hp hc' hc (fun T a => (h T a).symm) (by omega)).symm
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e : C c * p = C c' * q * X ^ i := eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : Om)).infinite_compl.mono fun T a => by
    have := h T a
    rw [pow_add, mul_comm (T ^ n), ← mul_assoc] at this
    simpa using mul_right_cancel₀ (pow_ne_zero n a) this)
  have e0 := congrArg (eval 0) e
  rcases i with _ | i
  · simp [hp, hq] at e0 e
    subst e0
    exact mul_left_cancel₀ (C_ne_zero.2 hc) e
  · simp [hp, hc] at e0
theorem rescale_coe_eq_comp (r : Om) (p : Om[X]) : PowerSeries.rescale r (p : PowerSeries Om) = (p.comp (C r * X) : Om[X]) := by
  ext n; rw [PowerSeries.coeff_rescale, coeff_coe, coeff_coe, comp_C_mul_X_coeff, mul_comm]
theorem one_side {M M' Γ : PowerSeries Om} {g h L L' : Om[X]} {w r : Om} {a : ℤ} (h1 : M * g = L) (h2 : M' * h = L')
    (h3 : ∀ e, zc M e = w * zc (PowerSeries.rescale r M' * Γ) (a - e)) : ∃ p : Om[X],
      ((p * h.comp (C r * X) : Om[X]) : PowerSeries Om) = ((C w * L'.comp (C r * X) : Om[X]) : PowerSeries Om) * Γ ∧ ∀ T, T ≠ 0 → L.eval T = T ^ a * p.eval T⁻¹ * g.eval T := by
  obtain ⟨p, p', e1, e2, e3⟩ := le_conv (Om := Om) M (PowerSeries.C w * (PowerSeries.rescale r M' * Γ)) a fun j => by rw [zc_C_mul_eq_mul, h3]
  refine ⟨p', ?_, fun T hT => ?_⟩
  · rw [coe_mul, coe_mul, ← rescale_coe_eq_comp, ← rescale_coe_eq_comp, ← h2, ← e2, map_mul, coe_C]; ring
  · rw [e1, ← coe_mul, coe_inj] at h1
    rw [← h1, eval_mul]
    exact congrArg (· * _) (e3 T hT)
theorem two [Infinite Om] {d : ℕ} (hd : d ≠ 0) {M₁ M₂ M₁' M₂' Γ : PowerSeries Om} {A₁ A₂ B₁ B₂ B₁' B₂' : Multiset Om} {w₁ w₂ q : Om} {a : ℤ} (hq : q ≠ 0) (w1 : w₁ ≠ 0) (w2 : w₂ ≠ 0)
    (a1 : 0 ∉ A₁) (a2 : 0 ∉ A₂) (b1 : 0 ∉ B₁') (b2 : 0 ∉ B₂') (h1 : M₁ * PowerEulerPolynomial d A₁ = PowerEulerPolynomial 1 B₁) (h2 : M₂ * PowerEulerPolynomial d A₂ = PowerEulerPolynomial 1 B₂)
    (h1' : M₁' * PowerEulerPolynomial d (A₁.map (·⁻¹)) = PowerEulerPolynomial 1 B₁') (h2' : M₂' * PowerEulerPolynomial d (A₂.map (·⁻¹)) = PowerEulerPolynomial 1 B₂')
    (f1 : ∀ e, zc M₁ e = w₁ * zc (PowerSeries.rescale q⁻¹ M₁' * Γ) (a - e)) (f2 : ∀ e, zc M₂ e = w₂ * zc (PowerSeries.rescale q⁻¹ M₂' * Γ) (a - e)) :
    PowerEulerPolynomial 1 B₁ * PowerEulerPolynomial d A₂ * PowerEulerPolynomial d (A₁.map (q ^ d * ·)) * PowerEulerPolynomial 1 (B₂'.map (q / ·)) = PowerEulerPolynomial 1 B₂ * PowerEulerPolynomial d A₁ * PowerEulerPolynomial d (A₂.map (q ^ d * ·)) * PowerEulerPolynomial 1 (B₁'.map (q / ·)) := by
  obtain ⟨p₁, e1, v1⟩ := one_side h1 h1' f1
  obtain ⟨p₂, e2, v2⟩ := one_side h2 h2' f2
  have e : p₁ * (PowerEulerPolynomial d (A₁.map (·⁻¹))).comp (C q⁻¹ * X) * (C w₂ * (PowerEulerPolynomial 1 B₂').comp (C q⁻¹ * X)) = p₂ * (PowerEulerPolynomial d (A₂.map (·⁻¹))).comp (C q⁻¹ * X) * (C w₁ * (PowerEulerPolynomial 1 B₁').comp (C q⁻¹ * X)) := by
    rw [← coe_inj, coe_mul, e1, coe_mul (p₂ * _), e2]; ring
  obtain ⟨c1, n1, z1, k1⟩ := Ld_eval_inv_functional_equation d (B := A₁.map (·⁻¹)) (by simpa using a1) hq
  obtain ⟨c2, n2, z2, k2⟩ := Ld_eval_inv_functional_equation d (B := A₂.map (·⁻¹)) (by simpa using a2) hq
  obtain ⟨c3, n3, z3, k3⟩ := Ld_eval_inv_functional_equation 1 b1 hq
  obtain ⟨c4, n4, z4, k4⟩ := Ld_eval_inv_functional_equation 1 b2 hq
  simp only [Multiset.map_map, Function.comp, div_inv_eq_mul, pow_one] at k1 k2 k3 k4
  refine eq_of (c := c1 * c4 * w₂) (c' := c2 * c3 * w₁) (n := n2 + n3) (n' := n1 + n4) (by simp [powerEulerPolynomial_eval_zero, hd]) (by simp [powerEulerPolynomial_eval_zero, hd]) (by positivity) (by positivity) fun T hT => ?_
  have := congrArg (eval T⁻¹) e
  simp only [eval_mul, eval_comp, eval_C, eval_X, v1 T hT, v2 T hT] at this ⊢
  have j1 := k1 T hT
  have j2 := k2 T hT
  have j3 := k3 T hT
  have j4 := k4 T hT
  rw [← inv_mul_eq_iff_eq_mul₀ z1] at j1
  rw [← inv_mul_eq_iff_eq_mul₀ z2] at j2
  rw [← inv_mul_eq_iff_eq_mul₀ z3] at j3
  rw [← inv_mul_eq_iff_eq_mul₀ z4] at j4
  rw [← j1, ← j2, ← j3, ← j4]
  generalize q⁻¹ * T⁻¹ = x at this ⊢
  generalize T⁻¹ = y, A₁.map (·⁻¹) = u, A₂.map (·⁻¹) = v at this ⊢
  field_simp
  linear_combination (exp := 1) (T ^ (n1 + n2 + n3 + n4) * eval T (PowerEulerPolynomial d A₁) * eval T (PowerEulerPolynomial d A₂)) * this
theorem le_of {A Y Y' : Multiset Om} {Q c ζ : Om} (hc : c ≠ 0) (hQ : ∀ a ∈ A, ∀ b ∈ A, a ≠ Q * b) (hζ : ∀ a ∈ A, ∀ b ∈ A + Y', a ≠ ζ * b)
    (h : (A + Y' + (A.map (Q * ·) + Y).map (ζ * ·)).map (c * ·) = ((A + Y').map (ζ * ·) + (A.map (Q * ·) + Y)).map (c * ·)) : A ≤ Y := by
  replace h := Multiset.map_injective (mul_right_injective₀ hc) h
  refine Multiset.le_iff_count.2 fun a => ?_
  by_cases ha : a ∈ A
  swap
  · simp [ha]
  have := congrArg (Multiset.count a) h
  have z1 : ((A + Y').map (ζ * ·)).count a = 0 := Multiset.count_eq_zero.2 fun e => by
    obtain ⟨b, e1, e2⟩ := Multiset.mem_map.1 e; exact hζ a ha b e1 e2.symm
  have z2 : (A.map (Q * ·)).count a = 0 := Multiset.count_eq_zero.2 fun e => by
    obtain ⟨b, e1, e2⟩ := Multiset.mem_map.1 e; exact hQ a ha b e1 e2.symm
  simp only [Multiset.count_add, z1, z2] at this
  omega
theorem X_mul_derivative_Ld {d : ℕ} (hd : d ≠ 0) (B : Multiset Om) : PowerSeries.X * PowerSeries.derivative (R := Om) (PowerEulerPolynomial d B : PowerSeries Om) =
    (PowerEulerPolynomial d B : PowerSeries Om) * PowerSeries.mk fun m => if m ≠ 0 ∧ d ∣ m then -(d * psm B (m / d)) else 0 := by
  induction B using Multiset.induction_on with
  | empty =>
    have : (PowerSeries.mk fun m => if m ≠ 0 ∧ d ∣ m then -(d * psm (0 : Multiset Om) (m / d)) else 0) = 0 := by ext m; simp [psm]
    rw [this]; simp [PowerEulerPolynomial]
  | cons b B ih =>
    have e1 : (PowerSeries.mk fun m => if m ≠ 0 ∧ d ∣ m then -(d * psm (b ::ₘ B) (m / d)) else 0) =
        (PowerSeries.mk fun m => if m ≠ 0 ∧ d ∣ m then -(d * b ^ (m / d)) else 0) + PowerSeries.mk fun m => if m ≠ 0 ∧ d ∣ m then -(d * psm B (m / d)) else 0 := by
      ext m; simp only [map_add, PowerSeries.coeff_mk]; split_ifs <;> simp [psm, mul_add, add_comm]
    have e2 : (1 - PowerSeries.C b * PowerSeries.X ^ d) * (PowerSeries.mk fun m => if m ≠ 0 ∧ d ∣ m then -(d * b ^ (m / d)) else 0) = -(PowerSeries.C (d * b) * PowerSeries.X ^ d) := by
      ext m
      rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
      simp only [PowerSeries.coeff_mk]
      have p := Nat.pos_of_ne_zero hd
      by_cases h : d ≤ m
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
        rcases eq_or_ne i 0 with rfl | a
        · simp [hd, Nat.div_self p]
        · by_cases c : d ∣ i <;> simp [a, c, Nat.add_div_left _ p, pow_succ]
          ring
      · rw [if_neg fun a => h (Nat.le_of_dvd (Nat.pos_of_ne_zero a.1) a.2), if_neg h, if_neg (by omega)]; simp
    have e3 : PowerSeries.X * PowerSeries.derivative (R := Om) (1 - PowerSeries.C b * PowerSeries.X ^ d) = -(PowerSeries.C (d * b) * PowerSeries.X ^ d) := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
      simp [Derivation.leibniz, Derivation.leibniz_pow]; ring
    have e4 : (PowerEulerPolynomial d (b ::ₘ B) : PowerSeries Om) = (1 - PowerSeries.C b * PowerSeries.X ^ d) * (PowerEulerPolynomial d B : PowerSeries Om) := by simp [PowerEulerPolynomial]
    rw [e4, e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination (1 - PowerSeries.C b * PowerSeries.X ^ d) * ih + (PowerEulerPolynomial d B : PowerSeries Om) * (e3 - e2)
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ}
theorem rem (E : HeckeEigenvalueFrame gen K0 om ψ pi) {T : Finset (P ka K)} {z} (hz : z ∉ T) {A A' : Sat ka K Om} {S : ValuationSubringSet K} {B} (h : A'.IsPartialLFunction₄ S B 0) (hS : ∀ V : P ka K, V.1 ∉ S ↔ V ≠ z ∧ V ∉ T)
    (hA : ∀ V, V ≠ z → V ∉ T → A' V = A V) : PowerSeries.mk (PartialLSeriesCoeff T A) * PowerEulerPolynomial z.deg (A z) = PowerEulerPolynomial 1 B := by
  have := E.fr.2.2.1
  have := E.fr.1
  obtain ⟨a, b⟩ := E.eu1 ka K Om gen K0 om ψ 0 E.fr T A
  have c := ode_prod B
  have c' := X_mul_derivative_Ld (E.deg_ne z) (A z)
  rw [prod_one_sub_eq_powerEulerPolynomial_one] at c
  have e : (PowerSeries.mk fun m => if m = 0 then 0 else -psm B m) = (PowerSeries.mk fun m => if m = 0 then 0 else A.sn (sS T) m) +
      PowerSeries.mk fun m => if m ≠ 0 ∧ z.deg ∣ m then -(z.deg * psm (A z) (m / z.deg)) else 0 := by
    ext m
    by_cases hm : m = 0
    · simp [hm]
    obtain ⟨_, f⟩ := (FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K E.fr.2.1).2.2
    have f1 : {V : P ka K | V.deg ∣ m}.Finite := ((Set.finite_le_nat m).biUnion fun n _ => (f n).1).subset fun V a =>
      Set.mem_biUnion (Nat.le_of_dvd (by omega) a) rfl
    have s : ∀ V : P ka K, V.1 ∈ sS T ↔ V ∈ T := fun _ => val_mem_sS_iff_mem
    have := h.2 m (by omega)
    rw [show psm (0 : Multiset Om) m = 0 by simp [psm], zero_sub] at this
    simp only [map_add, PowerSeries.coeff_mk, hm, if_false, ← this, Sat.sn, finsum_eq_if, hS, s]
    rw [← finsum_eq_single (fun V : P ka K => if V = z then if m ≠ 0 ∧ z.deg ∣ m then -(z.deg * psm (A z) (m / z.deg)) else 0 else 0) z (fun V a => if_neg a) |>.trans (if_pos rfl),
      ← finsum_add_distrib]
    rotate_left
    · exact f1.subset fun V a => by_contra fun b => a (if_neg fun c => b c.2)
    · exact (Set.finite_singleton z).subset fun V a => by_contra fun b => a (if_neg b)
    refine finsum_congr fun V => ?_
    by_cases t : V = z
    · subst t; by_cases u : V.deg ∣ m <;> simp [hz, u, hm]
    · by_cases u : V ∈ T
      · simp [t, u]
      · simp [t, u, hA V t u]
  refine sub_eq_zero.1 (eq_zero_of_X_mul_derivative_eq_mul (g := PowerSeries.mk fun m => if m = 0 then 0 else -psm B m) ?_ ?_ (by simp))
  · rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul, sub_mul, ← c, e]
    linear_combination PowerSeries.mk (PartialLSeriesCoeff T A) * c' + (PowerEulerPolynomial z.deg (A z) : PowerSeries Om) * b
  · simp [a, coeff_zero_eq_eval_zero, powerEulerPolynomial_eval_zero, E.deg_ne z]
end PadicSections.G.FunctionFieldLanglands.FunctionalEquationPowerSeries
