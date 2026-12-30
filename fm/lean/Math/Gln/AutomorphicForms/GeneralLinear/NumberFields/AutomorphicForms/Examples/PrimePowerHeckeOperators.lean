import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.RankTwoLemmas
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open Complex CongruenceSubgroup Finset
open UpperHalfPlane hiding I
open FiniteCoverTheory.Statement (IsMaassEigenform)
open scoped MatrixGroups

noncomputable section
namespace GeneralLinearForms.Examples₂.Pow
open GeneralLinearForms.ClassicalForms

theorem sum_mul' (g : ℕ → ℂ) (m n : ℕ) : ∑ i ∈ range (m * n), g i = ∑ r ∈ range m, ∑ b ∈ range n, g (m * b + r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, ← sum_add_distrib]; simp only [sum_range_succ]

variable (F : ℂ → ℂ) (p : ℕ) (x : ℂ)

def B (l : ℕ) (z : ℂ) : ℂ := ∑ r ∈ range (p ^ l), F ((z + r) / p ^ l)
def H (j : ℕ) (z : ℂ) : ℂ := ∑ a ∈ antidiagonal j, x ^ a.1 * B F p a.2 (p ^ a.1 * z)

theorem B_zero (z : ℂ) : B F p 0 z = F z := by simp [B]
theorem H_zero (z : ℂ) : H F p x 0 z = F z := by simp [H, B]
theorem H_succ (j : ℕ) (z : ℂ) : H F p x (j + 1) z = B F p (j + 1) z + x * H F p x j (p * z) := by
  rw [H, Nat.sum_antidiagonal_succ, H, mul_sum]
  simp only [pow_zero, one_mul, pow_succ, mul_assoc, mul_left_comm x]

def cf (t d : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => t
  | j + 2 => t * cf t d (j + 1) - d * cf t d j

theorem ser (t d : ℂ) : IsInverseEulerSeries (cf t d) (two t d) := by
  obtain ⟨α, β, a, b, e⟩ := exists_two t d
  have : ((two t d).map fun z => 1 - PowerSeries.C z * PowerSeries.X).prod =
      1 - PowerSeries.C t * PowerSeries.X + PowerSeries.C d * PowerSeries.X * PowerSeries.X := by
    simp only [e, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    rw [← a, ← b, map_add, map_mul]; ring
  rw [IsInverseEulerSeries, this]
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub]
  rcases n with _ | _ | n <;> simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_one, cf]
  ring

variable {F p x} {c : ℂ} (hp : 0 < p) (per : Function.Periodic F 1)
  (h : ∀ z : ℂ, 0 < z.im → x * F (p * z) + ∑ b ∈ range p, F ((z + b) / p) = c * F z)
include hp

theorem up {z : ℂ} (hz : 0 < z.im) : 0 < (p * z).im := by simpa [hp] using hz

include per h

theorem B_step (l : ℕ) {z : ℂ} (hz : 0 < z.im) : c * B F p (l + 1) z = x * p * B F p l z + B F p (l + 2) z := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1 : ∑ r ∈ range (p ^ (l + 1)), F (p * ((z + r) / p ^ (l + 1))) = p * B F p l z := by
    rw [pow_succ p, sum_mul', B, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_congr rfl (g := fun _ => F ((z + r) / p ^ l)) fun b _ => ?_]
    · simp
    rw [← per.nat_mul b ((z + r) / p ^ l)]
    congr 1; push_cast; field_simp; ring
  have h2 : ∑ r ∈ range (p ^ (l + 1)), ∑ b ∈ range p, F (((z + r) / p ^ (l + 1) + b) / p) = B F p (l + 2) z := by
    rw [B, pow_succ p (l + 1), sum_mul']
    refine sum_congr rfl fun r _ => sum_congr rfl fun b _ => ?_
    congr 1; push_cast; field_simp; ring
  rw [mul_assoc, ← h1, ← h2, B, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => (h _ ?_).symm
  rw [← Nat.cast_pow, div_natCast_im]
  exact div_pos (by simpa using hz) (by positivity)

omit hp per in
theorem H_one {z : ℂ} (hz : 0 < z.im) : H F p x 1 z = c * F z := by
  rw [H_succ, H_zero, ← h z hz, add_comm]; simp [B]

theorem H_step (j : ℕ) {z : ℂ} (hz : 0 < z.im) : H F p x (j + 2) z = c * H F p x (j + 1) z - x * p * H F p x j z := by
  induction j generalizing z with
  | zero =>
    rw [H_succ, H_succ F p x 0 z, zero_add, H_one h (up hp hz), H_zero, H_zero]
    linear_combination -B_step hp per h 0 hz - x * p * B_zero F p z
  | succ j ih =>
    rw [H_succ, H_succ F p x (j + 1) z, H_succ F p x j z, ih (up hp hz)]
    linear_combination -B_step hp per h (j + 1) hz

theorem H_eq {t : ℂ} (hc : c = rt p * t) (j : ℕ) {z : ℂ} (hz : 0 < z.im) : H F p x j z = rt p ^ j * cf t x j * F z := by
  have sq : rt p ^ 2 = p := by rw [rt, ← ofReal_pow, Real.sq_sqrt p.cast_nonneg]; simp
  induction j using Nat.twoStepInduction with
  | zero => simp [H_zero, cf]
  | one => simp [H_one h hz, cf, hc]
  | more j a b => rw [H_step hp per h j hz, a, b, cf, hc, ← sq]; ring

omit hp per h

theorem mem_hermite_two_iff {m : ℕ} (hm : m ≠ 0) (C : Fin 2 → Fin 2 → ℕ) : C ∈ HermiteNormalForms 2 m ↔ C 0 0 * C 1 1 = m ∧ C 1 0 = 0 ∧ C 0 1 < C 1 1 := by
  simp only [HermiteNormalForms, mem_filter, Fintype.mem_piFinset, mem_range, Fin.forall_fin_two, Fin.prod_univ_two]
  refine ⟨fun h => ⟨h.2.1, h.2.2.2.1.1 (by decide), h.2.2.1.2.2 (by decide)⟩, fun ⟨a, b, c⟩ => ?_⟩
  have := Nat.le_of_dvd hm.bot_lt (Dvd.intro _ a)
  have := Nat.le_of_dvd hm.bot_lt (Dvd.intro_left _ a)
  simp [a, b, c]; omega

theorem sum_hermite_prime_pow (hp : p.Prime) (j : ℕ) (g : ℕ → ℕ → ℕ → ℂ) :
    ∑ C ∈ HermiteNormalForms 2 (p ^ j), g (C 0 0) (C 0 1) (C 1 1) = ∑ a ∈ antidiagonal j, ∑ r ∈ range (p ^ a.2), g (p ^ a.1) r (p ^ a.2) := by
  have hm := pow_ne_zero j hp.ne_zero
  have inj := Nat.pow_right_injective hp.two_le
  rw [sum_sigma']
  refine (sum_bij (fun y _ => ![![p ^ y.1.1, y.2], ![0, p ^ y.1.2]]) ?_ ?_ ?_ fun _ _ => rfl).symm
  · rintro ⟨⟨a, l⟩, r⟩ hy
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, mem_range] at hy
    exact (mem_hermite_two_iff hm _).2 ⟨by rw [← hy.1, pow_add]; rfl, rfl, hy.2⟩
  · rintro ⟨⟨a, l⟩, r⟩ - ⟨⟨a', l'⟩, r'⟩ - e
    obtain rfl : a = a' := inj (congrFun₂ e 0 0)
    obtain rfl : l = l' := inj (congrFun₂ e 1 1)
    obtain rfl : r = r' := congrFun₂ e 0 1
    rfl
  · intro C hC
    obtain ⟨h1, h2, h3⟩ := (mem_hermite_two_iff hm C).1 hC
    obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro _ h1)
    obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro_left _ h1)
    refine ⟨⟨(a, l), C 0 1⟩, ?_, ?_⟩
    · simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, mem_range]
      exact ⟨inj (by simp only [pow_add, ← ha, ← hl, h1]), hl ▸ h3⟩
    · ext i k; fin_cases i <;> fin_cases k <;> simp [ha, hl, h2]

theorem act {m : ℕ} (hm : m ≠ 0) {C : Fin 2 → Fin 2 → ℕ} (hC : C ∈ HermiteNormalForms 2 m) (z : ℍ) :
    realGLOfMatrix C • z = ofComplex ((C 0 0 * z + C 0 1) / C 1 1) := by
  obtain ⟨h1, h2⟩ := Main.Top.s_ClassicalHecke_hermiteFormTriangularDet 2 m C hC
  have e := (h2 hm).1
  rw [← ofComplex_apply (realGLOfMatrix C • z), coe_smul_of_det_pos (by
    rw [Matrix.GeneralLinearGroup.val_det_apply, e, (h1 ℝ).2]; positivity)]
  simp [num, denom, e, ClassicalHecke.cst, ((mem_hermite_two_iff hm C).1 hC).2.1]

end GeneralLinearForms.Examples₂.Pow

namespace GeneralLinearForms.Examples₂
open _root_.GeneralLinearForms.Examples₂.Pow GeneralLinearForms.ClassicalForms

theorem s_pow {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ) (f : ℍ → ℂ) : St_pow χ b f := fun μ p hf hp hN => by
  have hr : rt p ≠ 0 := by simp [rt, hp.ne_zero]
  have per : Function.Periodic (f ∘ ofComplex) (1 : ℝ) := periodic_comp_ofComplex fun z => by
    have := hf.modular ModularGroup.T (Gamma0_mem.2 (by simp [ModularGroup.T])) z
    rw [modular_T_smul] at this
    simpa [ModularGroup.T] using this
  have h (z : ℂ) (hz : 0 < z.im) : χ p * (f ∘ ofComplex) (p * z) + ∑ r ∈ range p, (f ∘ ofComplex) ((z + r) / p) = rt p * b p * (f ∘ ofComplex) z := by
    have := (div_eq_iff hr).1 (hf.hecke p hp hN ⟨z, hz⟩)
    simp only [Function.comp, ofComplex_apply_of_im_pos hz]
    linear_combination this
  refine ⟨cf (b p) (χ p), fun j => ⟨pow_ne_zero j hp.ne_zero, (hp.coprime_iff_not_dvd.2 hN).pow_left j, fun g : GL (Fin 2) ℝ => ?_⟩, ser _ _⟩
  have key := H_eq hp.pos per h rfl j (g • UpperHalfPlane.I).im_pos
  have e : ((√((p ^ j : ℕ) : ℝ) : ℝ) : ℂ) = rt p ^ j := by
    rw [rt, ← ofReal_pow, Nat.cast_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_pow_comm p.cast_nonneg]
  rw [Tm, e, pow_one, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero j hr), ← mul_assoc]
  simp only [Function.comp, ofComplex_apply] at key
  rw [← key]
  refine (sum_congr rfl fun C hC => ?_).trans ((sum_hermite_prime_pow hp j fun a r d =>
    χ a * f (ofComplex ((a * (g • UpperHalfPlane.I : ℍ) + r) / d))).trans ?_)
  · rw [mul_smul, act (pow_ne_zero j hp.ne_zero) hC]; simp
  · simp [H, B, mul_sum]

end GeneralLinearForms.Examples₂
