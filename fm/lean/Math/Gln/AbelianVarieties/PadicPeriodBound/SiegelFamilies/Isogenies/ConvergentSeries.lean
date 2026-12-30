import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.DiscEquation
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Recursion
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.Part01

open MvPowerSeries Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.W
variable {n p : ℕ} [Fact p.Prime]

theorem ind {P : (Fin n →₀ ℕ) → Prop} (h0 : P 0)
    (h : ∀ e ν, (∀ e' : Fin n →₀ ℕ, e'.degree ≤ e.degree → P e') → P (e + Finsupp.single ν 1)) (d) : P d := by
  induction hk : d.degree using Nat.strong_induction_on generalizing d with
  | _ k ih =>
    by_cases z : d = 0
    · exact z ▸ h0
    obtain ⟨ν, hν⟩ : ∃ k, d k ≠ 0 := by by_contra! h; exact z (Finsupp.ext h)
    obtain ⟨e, rfl⟩ : ∃ e, e + Finsupp.single ν 1 = d := ⟨_, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))⟩
    refine h e ν fun e' he => ih _ ?_ _ rfl
    rw [← hk, map_add, Finsupp.degree_single]; omega

theorem coeff_pderiv_mvPowerSeries {R : Type} [CommRing R] (f : MvPowerSeries (Fin n) R) (e ν) :
    coeff e (pderiv (R := R) ν f) = coeff (e + Finsupp.single ν 1) f * ((e ν + 1 : ℕ) : R) := by
  rw [coeff_pderiv]; push_cast; ring

theorem p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem nat_norm (m : ℕ) : ‖(m : ℂ_[p])‖ = ‖(m : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
theorem p_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [nat_norm, Padic.norm_p]
theorem fac (m : ℕ) : ‖(m.factorial : ℂ_[p])‖⁻¹ ≤ (p : ℝ) ^ m := by
  rw [nat_norm, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast m.factorial_ne_zero), Padic.valuation_natCast, _root_.zpow_neg, inv_inv,
    _root_.zpow_natCast]
  exact pow_le_pow_right₀ p1.le (padicValNat_factorial_le p m)

def Bd (c : ℝ) (k : ℕ) (f : PS n p) : Prop := ∀ d : Fin n →₀ ℕ, ‖coeff d f‖ ≤ c ^ (d.degree + k)
theorem Bd.mono {c c' : ℝ} {k} {f : PS n p} (h : Bd c k f) (c0 : 0 ≤ c) (l : c ≤ c') : Bd c' k f :=
  fun d => (h d).trans (pow_le_pow_left₀ c0 l _)
theorem Bd.pd {c : ℝ} {k} {f : PS n p} (h : Bd c k f) (ν) : Bd c (k + 1) (pderiv (R := ℂ_[p]) ν f) := fun d => by
  rw [coeff_pderiv_mvPowerSeries, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans ((h _).trans_eq ?_)
  rw [map_add, Finsupp.degree_single, add_right_comm, add_assoc]
theorem Bd.cm {c : ℝ} {k} {f : PS n p} (h : Bd c (k + 1) f) (c0 : 0 ≤ c) {q : ℂ_[p]} (hq : ‖q‖ * c ≤ 1) : Bd c k (C q * f) := fun d => by
  rw [coeff_C_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_left (h d) (norm_nonneg _)).trans ?_
  rw [← add_assoc, pow_succ', ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hq
theorem Bd.mul {c : ℝ} {k k'} {f g : PS n p} (a : Bd c k f) (b : Bd c k' g) (c0 : 0 ≤ c) : Bd c (k + k') (f * g) := fun d => by
  classical
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [norm_mul, ← hx, map_add, add_add_add_comm, pow_add]
  exact mul_le_mul (a _) (b _) (norm_nonneg _) (by positivity)
theorem bd_C {c : ℝ} (c1 : 1 ≤ c) {k} {a : ℂ_[p]} (h : ‖a‖ ≤ c ^ k) : Bd c k (C a : PS n p) := fun d =>
  (S.coeff_C_le a d).trans (h.trans (pow_le_pow_right₀ c1 (by omega)))

open Filter
theorem ev_bd {c : ℝ} {k} {f : PS n p} (c1 : 1 ≤ c) (h : Bd c k f) : ∀ᶠ c in atTop, Bd c 1 f :=
  (eventually_ge_atTop (c ^ (k + 1))).mono fun _ l => Bd.mono (fun d => (h d).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ c1 (by nlinarith))) (by positivity) l

def Cv (n p : ℕ) [Fact p.Prime] : Subring (PS n p) where
  carrier := {f | ∀ᶠ c in atTop, Bd c 1 f}
  mul_mem' a b := by
    obtain ⟨c, h, h', c1⟩ := (a.and (b.and (eventually_ge_atTop 1))).exists
    exact ev_bd c1 (h.mul h' (by linarith))
  add_mem' a b := (a.and b).mono fun c h d => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.1 d) (h.2 d))
  neg_mem' a := a.mono fun c h d => by rw [map_neg, norm_neg]; exact h d
  one_mem' := ev_bd (k := 0) le_rfl (bd_C (a := 1) le_rfl (by simp))
  zero_mem' := ev_bd (k := 0) le_rfl fun d => by simp
theorem C_mem_convergentSeries (a : ℂ_[p]) : (C a : PS n p) ∈ Cv n p :=
  ev_bd (k := 1) (le_max_left 1 ‖a‖) (bd_C (le_max_left _ _) (by simp))
theorem pderiv_mem_convergentSeries {f : PS n p} (h : f ∈ Cv n p) (ν) : pderiv (R := ℂ_[p]) ν f ∈ Cv n p := by
  obtain ⟨c, h, c1⟩ := (h.and (eventually_ge_atTop 1)).exists
  exact ev_bd c1 (h.pd ν)
theorem mem_convergentSeries_of_polynomialGrowth {f : PS n p} (h : HasPolynomialGrowthCoeff f) : f ∈ Cv n p := by
  obtain ⟨B, k, h⟩ := h
  refine ev_bd (c := max (2 ^ k) B) (k := 2) (le_max_of_le_left (one_le_pow₀ one_le_two)) fun d => (h d).trans ?_
  rw [pow_succ']
  refine mul_le_mul (le_max_right _ _) ?_ (by positivity) (le_max_of_le_left (by positivity))
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _)
  rw [← pow_mul, pow_mul']
  refine pow_le_pow_left₀ (by positivity) ?_ _
  exact_mod_cast Nat.lt_two_pow_self (n := d.degree + 1)
theorem convergent_of_C_mul_convergent {f : PS n p} {q : ℂ_[p]} (q0 : q ≠ 0) (h : C q * f ∈ Cv n p) : f ∈ Cv n p := by
  have := mul_mem (C_mem_convergentSeries q⁻¹) h
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ q0, map_one, one_mul] at this

theorem mem_convergentSeries_of_pderiv_stable (A : Set (PS n p)) {Q : ℂ_[p]} (Q0 : Q ≠ 0) (h0 : ∀ f ∈ A, ‖coeff 0 f‖ ≤ 1)
    (hd : ∀ ν, ∀ f ∈ A, C Q * pderiv (R := ℂ_[p]) ν f ∈ A) {f} (hf : f ∈ A) : f ∈ Cv n p := by
  have k : ∀ d : Fin n →₀ ℕ, ∀ f ∈ A, ‖coeff d f * Q ^ d.degree * (∏ i, (d i).factorial : ℕ)‖ ≤ 1 := ind (by simpa using h0)
    fun e ν ih f hf => by
      have e1 : ∏ i, ((e + Finsupp.single ν 1 : Fin n →₀ ℕ) i).factorial = (e ν + 1) * ∏ i, (e i).factorial := by
        exact_mod_cast prod_factorial_add_single e ν
      convert ih e le_rfl _ (hd ν f hf) using 2
      rw [e1, coeff_C_mul, coeff_pderiv_mvPowerSeries, map_add, Finsupp.degree_single, Nat.cast_mul]
      ring
  have n0 := norm_pos_iff.2 Q0
  refine ev_bd (k := 0) (le_max_left 1 (‖Q‖⁻¹ * p)) (Bd.mono (fun d => ?_) (by positivity) (le_max_right _ _))
  have f0 : 0 < ‖((∏ i, (d i).factorial : ℕ) : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.prod_factorial_pos _ _).ne')
  have := k d f hf
  rw [norm_mul, norm_mul, norm_pow, ← le_mul_inv_iff₀ f0, ← le_mul_inv_iff₀ (by positivity), one_mul] at this
  rw [add_zero, mul_pow, inv_pow, mul_comm]
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [Nat.cast_prod, norm_prod, ← Finset.prod_inv_distrib, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => fac _

theorem core {m : Type} [Fintype m] [DecidableEq m] (S : Set (PS n p)) {q : ℂ_[p]} (q0 : q ≠ 0) (W U : Matrix m m (PS n p)) (hU : U * W = 1)
    (A : Subring (PS n p)) (hA : A = Subring.closure (S ∪ {f | ∃ i j, f = C q * U i j}))
    (h0 : ∀ f ∈ S, ‖coeff 0 f‖ ≤ 1) (hU0 : ∀ i j, ‖q * coeff 0 (U i j)‖ ≤ 1) (hq : C q ∈ S) (hW : ∀ i j, C q * W i j ∈ S)
    (hd : ∀ ν, ∀ f ∈ S, C q ^ 3 * pderiv (R := ℂ_[p]) ν f ∈ A) : A ≤ Cv n p := by
  have mS : ∀ f ∈ S, f ∈ A := fun f h => hA ▸ Subring.subset_closure (.inl h)
  have mU : ∀ i j, C q * U i j ∈ A := fun i j => hA ▸ Subring.subset_closure (.inr ⟨i, j, rfl⟩)
  have dC : ∀ ν (f : PS n p), pderiv (R := ℂ_[p]) ν (C q * f) = C q * pderiv (R := ℂ_[p]) ν f := fun ν f => by
    rw [← smul_eq_C_mul, ← smul_eq_C_mul, Derivation.map_smul]
  refine fun f hf => mem_convergentSeries_of_pderiv_stable (A : Set (PS n p)) (pow_ne_zero 5 q0) (fun f hf => ?_) (fun ν f hf => ?_) hf
  · have : A ≤ (AnalyticFunctionsDef1 p).comap constantCoeff := hA ▸ Subring.closure_le.2 (by
      rintro f (h | ⟨i, j, rfl⟩)
      · exact h0 f h
      · exact (congrArg norm (coeff_C_mul 0 _ _)).trans_le (hU0 i j))
    exact this hf
  replace hf : f ∈ Subring.closure _ := hA ▸ hf
  rw [map_pow]
  change _ ∈ A
  induction hf using Subring.closure_induction with
  | mem f h =>
    obtain h | ⟨i, j, rfl⟩ := h
    · convert mul_mem (pow_mem (mS _ hq) 2) (hd ν f h) using 1
      ring
    have e := K.der_mul (pderiv (R := ℂ_[p]) ν) U W
    have e1 : (1 : Matrix m m (PS n p)).map (pderiv (R := ℂ_[p]) ν) = 0 := by
      ext a b : 2
      by_cases h : a = b <;> simp [h, one_apply]
    have e2 := congrArg (· * U) (eq_neg_of_add_eq_zero_left (e.symm.trans (hU ▸ e1)))
    simp only [Matrix.mul_assoc, mul_eq_one_comm.1 hU, Matrix.mul_one, Matrix.neg_mul] at e2
    rw [dC, show pderiv (R := ℂ_[p]) ν (U i j) = _ from Matrix.ext_iff.2 e2 i j]
    simp only [Matrix.neg_apply, Matrix.mul_apply, mul_neg, Finset.mul_sum]
    refine neg_mem (sum_mem fun a _ => sum_mem fun b _ => ?_)
    convert mul_mem (mU i a) (mul_mem (hd ν _ (hW a b)) (mU b j)) using 1
    rw [dC, Matrix.map_apply]; ring
  | zero => simp
  | one => simp
  | add f g _ _ a b => rw [map_add, mul_add]; exact add_mem a b
  | neg f _ a => rw [map_neg, mul_neg]; exact neg_mem a
  | mul f g hf hg a b =>
    convert add_mem (mul_mem (hA ▸ hf : f ∈ A) b) (mul_mem (hA ▸ hg : g ∈ A) a) using 1
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

end MumfordTateTateForms.LG.LevelRing.W
