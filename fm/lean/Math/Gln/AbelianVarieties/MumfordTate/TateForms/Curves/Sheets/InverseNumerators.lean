import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Defs

noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG

section oInvBW
variable {n p : ℕ} [Fact p.Prime] {k : IntermediateField ℚ_[p] ℂ_[p]}

theorem coeffBounded_mono {R R' : ℝ} {f : PadicPowerSeries n p} (h : OBd k R f) (hR : R ≤ R') : OBd k R' f :=
  fun β => ⟨(h β).1, (h β).2.trans hR⟩

theorem coeffBounded_add {R : ℝ} {f g : PadicPowerSeries n p} (hf : OBd k R f) (hg : OBd k R g) :
    OBd k R (f + g) := fun β => by
  rw [map_add]
  exact ⟨add_mem (hf β).1 (hg β).1,
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf β).2 (hg β).2)⟩

theorem coeffBounded_sub {R : ℝ} {f g : PadicPowerSeries n p} (hf : OBd k R f) (hg : OBd k R g) :
    OBd k R (f - g) := fun β => by
  rw [map_sub, sub_eq_add_neg]
  exact ⟨add_mem (hf β).1 (neg_mem (hg β).1), (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hf β).2 (by rw [norm_neg]; exact (hg β).2))⟩

theorem coeffBounded_mul_of_nonneg {R R' : ℝ} {f g : PadicPowerSeries n p} (hf : OBd k R f) (hg : OBd k R' g) (hR : 0 ≤ R)
    (hR' : 0 ≤ R') : OBd k (R * R') (f * g) := fun β => by
  rw [MvPowerSeries.coeff_mul]
  exact ⟨sum_mem fun x _ => mul_mem (hf _).1 (hg _).1,
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hR hR') fun x _ => by
      rw [norm_mul]; exact mul_le_mul (hf _).2 (hg _).2 (norm_nonneg _) hR⟩

theorem coeffBounded_C {R : ℝ} {x : ℂ_[p]} (hx : x ∈ k) (hR : ‖x‖ ≤ R) :
    OBd k R (MvPowerSeries.C x : PadicPowerSeries n p) := fun β => by
  classical
  rw [MvPowerSeries.coeff_C]
  split_ifs
  · exact ⟨hx, hR⟩
  · exact ⟨zero_mem _, by rw [norm_zero]; exact (norm_nonneg x).trans hR⟩

theorem coeffBounded_zero_of_nonneg {R : ℝ} (hR : 0 ≤ R) : OBd k R (0 : PadicPowerSeries n p) := fun β => by
  rw [map_zero, norm_zero]; exact ⟨zero_mem _, hR⟩

theorem coeffBounded_one : OBd k 1 (1 : PadicPowerSeries n p) := by
  have := coeffBounded_C (n := n) (k := k) (one_mem k) (R := 1) (le_of_eq norm_one)
  rwa [map_one] at this

theorem coeffBounded_coeff_prod_X_sub_C {R : ℝ} (hR : 1 ≤ R) {ι : Type} [DecidableEq ι] (f : ι → PadicPowerSeries n p)
    (hf : ∀ i, OBd k R (f i)) (s : Finset ι) :
    ∀ e, OBd k (R ^ s.card) ((∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).coeff e) := by
  have h0 : (0 : ℝ) ≤ R := zero_le_one.trans hR
  induction s using Finset.induction_on with
  | empty =>
    intro e
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact coeffBounded_one
    · exact coeffBounded_zero_of_nonneg zero_le_one
  | insert i s hi ih =>
    intro e
    have h1 : (0 : ℝ) ≤ R ^ s.card := pow_nonneg h0 _
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, pow_succ, mul_comm (f i)]
    refine coeffBounded_sub ?_ (coeffBounded_mul_of_nonneg (ih e) (hf i) h1 h0)
    cases e with
    | zero => rw [Polynomial.coeff_X_mul_zero]; exact coeffBounded_zero_of_nonneg (mul_nonneg h1 h0)
    | succ e => rw [Polynomial.coeff_X_mul]; exact coeffBounded_mono (ih e) (le_mul_of_one_le_right h1 hR)

theorem padicComplex_norm_natCast_eq_padic_norm (m : ℕ) : ‖(m : ℂ_[p])‖ = ‖(m : ℚ_[p])‖ := by
  rw [← PadicComplex.norm_extends']
  congr 1
  simp

theorem padicComplex_norm_natCast_le_one₃ (m : ℕ) : ‖(m : ℂ_[p])‖ ≤ 1 := by
  rw [padicComplex_norm_natCast_eq_padic_norm]
  simpa using Padic.norm_int_le_one (p := p) (m : ℤ)

theorem inv_pow_le_norm_natCast_of_padicValNat_lt (m a : ℕ) (hm : m ≠ 0) (hv : padicValNat p m + 1 ≤ a) :
    ((p : ℝ) ^ a)⁻¹ ≤ ‖(m : ℂ_[p])‖ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := (Padic.norm_int_le_pow_iff_dvd (p := p) (m : ℤ) (padicValNat p m + 1)).not.mpr
    (by exact_mod_cast pow_succ_padicValNat_not_dvd (p := p) hm)
  rw [not_le, zpow_neg, zpow_natCast, Int.cast_natCast] at h
  rw [padicComplex_norm_natCast_eq_padic_norm]
  exact (inv_anti₀ (pow_pos hp0 _)
    (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) hv)).trans h.le

theorem prod_range_sub_eq_factorial (c : ℕ) : ∏ j ∈ Finset.range c, ((c : ℤ) - j) = (c.factorial : ℤ) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ]
    push_cast
    simp only [add_sub_add_right_eq_sub, sub_zero, ih]
    ring

theorem prod_range_neg_succ_eq_neg_one_pow_mul_factorial (m : ℕ) :
    ∏ j ∈ Finset.range m, (-((j : ℤ) + 1)) = (-1) ^ m * (m.factorial : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]; push_cast; ring

theorem prod_erase_sub_eq_sign_mul_factorial_mul_factorial {a : ℕ} (c : Fin a) :
    ∏ c' ∈ Finset.univ.erase c, (((c : ℕ) : ℤ) - ((c' : ℕ) : ℤ)) =
      (-1) ^ (a - 1 - c) * (((c : ℕ).factorial : ℤ) * ((a - 1 - c).factorial : ℤ)) := by
  have hc := c.isLt
  let g : ℕ → ℤ := fun j => if j = c then 1 else ((c : ℕ) : ℤ) - j
  have h1 : ∏ c' ∈ Finset.univ.erase c, (((c : ℕ) : ℤ) - ((c' : ℕ) : ℤ)) = ∏ c' : Fin a, g c' := by
    rw [← Finset.prod_erase Finset.univ (f := fun c' : Fin a => g c') (a := c) (by simp [g])]
    refine Finset.prod_congr rfl fun c' hc' => ?_
    have : (c' : ℕ) ≠ c := fun h => (Finset.mem_erase.mp hc').1 (Fin.ext h)
    simp [g, this]
  obtain ⟨m, hm⟩ : ∃ m, a = (c : ℕ) + 1 + m := ⟨a - 1 - c, by omega⟩
  have hr : Finset.range a = Finset.range ((c : ℕ) + 1 + m) := by rw [← hm]
  have h2 : ∏ j ∈ Finset.range c, g j = ∏ j ∈ Finset.range c, (((c : ℕ) : ℤ) - j) :=
    Finset.prod_congr rfl fun j hj => by simp [g, (Finset.mem_range.mp hj).ne]
  have h3 : ∏ j ∈ Finset.range m, g (c + 1 + j) = ∏ j ∈ Finset.range m, (-((j : ℤ) + 1)) :=
    Finset.prod_congr rfl fun j _ => by
      simp only [g, if_neg (show (c : ℕ) + 1 + j ≠ c by omega)]; push_cast; ring
  have h4 : g c = 1 := by simp [g]
  rw [h1, Fin.prod_univ_eq_prod_range g a, hr, Finset.prod_range_add, Finset.prod_range_succ, h2,
    h3, h4, prod_range_sub_eq_factorial, prod_range_neg_succ_eq_neg_one_pow_mul_factorial, show a - 1 - c = m by omega]
  ring

def inverseRowNumerator {a : ℕ} (w : PadicPowerSeries n p) (c : Fin a) : Polynomial (PadicPowerSeries n p) :=
  ∏ c' ∈ Finset.univ.erase c, (Polynomial.X - Polynomial.C (w + ((c' : ℕ) : PadicPowerSeries n p)))

def inverseRowDenominator {a : ℕ} (c : Fin a) : ℂ_[p] :=
  ∏ c' ∈ Finset.univ.erase c, (((c : ℕ) : ℂ_[p]) - ((c' : ℕ) : ℂ_[p]))

theorem norm_inverseRowDenominator_bound {a : ℕ} (c : Fin a) : ‖(inverseRowDenominator (p := p) c)⁻¹‖ ≤ (p : ℝ) ^ a := by
  have hc := c.isLt
  have hD : inverseRowDenominator (p := p) c =
      ((∏ c' ∈ Finset.univ.erase c, (((c : ℕ) : ℤ) - ((c' : ℕ) : ℤ)) : ℤ) : ℂ_[p]) := by
    simp [inverseRowDenominator]
  have hn : ‖inverseRowDenominator (p := p) c‖ =
      ‖((c : ℕ).factorial : ℂ_[p])‖ * ‖((a - 1 - c).factorial : ℂ_[p])‖ := by
    rw [hD, prod_erase_sub_eq_sign_mul_factorial_mul_factorial]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hf : ((a - 1).factorial : ℂ_[p]) =
      ((a - 1).choose c : ℂ_[p]) * ((c : ℕ).factorial : ℂ_[p]) * ((a - 1 - c).factorial : ℂ_[p]) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (show (c : ℕ) ≤ a - 1 by omega)).symm
  have hl := inv_pow_le_norm_natCast_of_padicValNat_lt (p := p) ((a - 1).factorial) a (Nat.factorial_ne_zero _)
    (by have := padicValNat_factorial_le (p := p) (a - 1); omega)
  have hle : ‖((a - 1).factorial : ℂ_[p])‖ ≤ ‖inverseRowDenominator (p := p) c‖ := by
    rw [hf, hn, norm_mul, norm_mul, mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (padicComplex_norm_natCast_le_one₃ _)
  rw [norm_inv]
  exact inv_le_of_inv_le₀ (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) (hl.trans hle)

end oInvBW

theorem sheetInverseNumerators_holds : SheetInverseNumerators := by
  intro n p _ k a N w hw
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hR : (1 : ℝ) ≤ (p : ℝ) ^ N := one_le_pow₀ hp1
  have hu : ∀ c : ℕ, OBd k ((p : ℝ) ^ N) (w + ((c : ℕ) : PadicPowerSeries n p)) := fun c => by
    refine coeffBounded_add hw ?_
    have := coeffBounded_C (n := n) (k := k) (natCast_mem k c) ((padicComplex_norm_natCast_le_one₃ c).trans hR)
    rwa [map_natCast] at this
  have hcard : ∀ c : Fin a, (Finset.univ.erase c).card = a - 1 := fun c => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  refine ⟨Matrix.of fun e c => MvPowerSeries.C (inverseRowDenominator (p := p) c)⁻¹ * (inverseRowNumerator w c).coeff e,
    mul_eq_one_comm.mp ?_, fun e c => ?_⟩
  · ext c'' c
    have hc := c.isLt
    have hdeg : (inverseRowNumerator w c).natDegree < a := by
      refine (Polynomial.natDegree_prod_le (s := Finset.univ.erase c)
        (f := fun c' => Polynomial.X - Polynomial.C (w + ((c' : ℕ) : PadicPowerSeries n p)))).trans_lt ?_
      refine (Finset.sum_le_sum fun c' _ => Polynomial.natDegree_X_sub_C_le _).trans_lt ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]; omega
    have hsub : ∀ c' : Fin a, w + ((c'' : ℕ) : PadicPowerSeries n p) - (w + ((c' : ℕ) : PadicPowerSeries n p)) =
        MvPowerSeries.C (((c'' : ℕ) : ℂ_[p]) - ((c' : ℕ) : ℂ_[p])) := fun c' => by
      rw [map_sub, map_natCast, map_natCast]; ring
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [show ∑ e : Fin a, (w + ((c'' : ℕ) : PadicPowerSeries n p)) ^ (e : ℕ) *
        (MvPowerSeries.C (inverseRowDenominator (p := p) c)⁻¹ * (inverseRowNumerator w c).coeff e) =
        MvPowerSeries.C (inverseRowDenominator (p := p) c)⁻¹ * (inverseRowNumerator w c).eval (w + ((c'' : ℕ) : PadicPowerSeries n p)) by
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum, Finset.sum_range]
      exact Finset.sum_congr rfl fun e _ => by ring]
    rw [inverseRowNumerator, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hsub]
    split_ifs with h
    · rw [h, ← map_prod (MvPowerSeries.C : ℂ_[p] →+* PadicPowerSeries n p),
        ← map_mul (MvPowerSeries.C : ℂ_[p] →+* PadicPowerSeries n p),
        show (∏ c' ∈ Finset.univ.erase c, (((c : ℕ) : ℂ_[p]) - ((c' : ℕ) : ℂ_[p]))) =
          inverseRowDenominator (p := p) c from rfl, inv_mul_cancel₀, map_one]
      exact Finset.prod_ne_zero_iff.mpr fun c' hc' => sub_ne_zero.mpr fun h' =>
        (Finset.mem_erase.mp hc').1 (Fin.ext (Nat.cast_injective h').symm)
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩) (by simp), mul_zero]
  · rw [Matrix.of_apply]
    have h1 := coeffBounded_mul_of_nonneg (coeffBounded_C (n := n) (k := k)
      (inv_mem (show inverseRowDenominator (p := p) c ∈ k from
        prod_mem fun c' _ => sub_mem (natCast_mem k _) (natCast_mem k _))) (norm_inverseRowDenominator_bound c))
      (coeffBounded_coeff_prod_X_sub_C hR _ (fun c' : Fin a => hu c') (Finset.univ.erase c) e)
      (by positivity) (by positivity)
    rw [hcard] at h1
    refine coeffBounded_mono h1 ?_
    rw [← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ hp1 ?_
    have : N * (a - 1) ≤ N * a := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    linarith

end MumfordTateTateForms.LU
