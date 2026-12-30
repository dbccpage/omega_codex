import Gln.ForMathlib.Modular.HeckeExpander
import Gln.ForMathlib.Modular.Functions.LineUnit
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix Finset LaurentSeries
open ZMod (stdAddChar)
open Matrix.SpecialLinearGroup (transvection_coe)
open scoped MatrixGroups Pointwise

namespace Modular.regularFunctions

variable {p a : ℕ} [Fact p.Prime] (O : ValuationSubring ℂ) (f : regularFunctions p)

theorem gaussNorm_le_shift (t : ZMod p) : gaussNorm O 1 f ≤ gaussNorm O (shift t) f := by
  refine gaussNorm_le_iff.2 fun n => ?_
  have coeff_eq : (f.1 1).series.coeff n = stdAddChar (t * n : ZMod p) *
      (f.1 (shift t)).series.coeff n := by
    simpa using coeff_series_eq_stdAddChar_mul (regularFunctions_le_weightZeroForms f.2)
      (g := shift t) (by simp [← Matrix.ext_iff, transvection_coe]) 1 n
  grw [coeff_eq, map_mul, valuation_coeff_le_gaussNorm,
    O.valuation_le_one ⟨_, cyclotomicIntegers_le O (stdAddChar_mem_cyclotomicIntegers _)⟩, one_mul]

variable (ha : 0 < a)
include ha

theorem exists_cusp_pow_mul_gaussNorm_le (pole_le : ∀ g, PoleOrderLE (a * p * p) (f.1 g).series) :
    ∃ d : SL(2, ZMod p), d 1 0 ≠ 0 ∧
      O.valuation p ^ (36 * a) * gaussNorm O 1 f ≤ gaussNorm O d f := by
  obtain ⟨d, hd, largest⟩ := Set.exists_max_image {d : SL(2, ZMod p) | d 1 0 ≠ 0} (gaussNorm O · f)
    (Set.toFinite _) ⟨ModularGroup.S, by simp [ModularGroup.coe_S]⟩
  obtain ⟨U, hU, U_eq⟩ := exists_coe_eq_lineUnit (p := p) ![1, 0]
  let u : regularFunctions p := ⟨_, hU.mem_regularFunctions⟩
  have start (g : SL(2, ZMod p)) (hg : g 1 0 = 0) :
      StartsWith (u.1 g).series (p ^ 2 - p) (p ^ 12) := by
    simpa [lineUnitOrder, hg] using startsWith_lineUnit (by simp) (by simp) (U_eq g)
  have lower : O.valuation p ^ 12 ≤ gaussNorm O 1 u := by
    grw [← map_pow, ← (start 1 rfl).coeff_eq, valuation_coeff_le_gaussNorm]
  have upper (g) : gaussNorm O g u ≤ 1 := gaussNorm_le_iff.2 fun n =>
    O.valuation_le_one ⟨_, hU.mem_coeffSubring_valuationSubring O g n⟩
  have maximum : gaussNorm O 1 (u ^ (3 * a) * f) ≤ gaussNorm O d f := by
    refine gaussNorm_le_of_forall_cusp fun g => ?_
    by_cases hg : g 1 0 = 0
    ·
      have zero : PoleOrderLE (-(p ^ 2 - p)) (u.1 g).series := (start g hg).poleOrderLE
      have order_le : (-(p ^ 2 - p) * (3 * a) + a * p * p : ℤ) ≤ -1 := by
        nlinarith [mul_pos (NeZero.pos p) ha, (Fact.out : p.Prime).two_le]
      left
      simpa using ((zero.pow (3 * a)).mul (pole_le g)).mono order_le
    · right
      grw [map_mul, map_pow, upper, one_pow, one_mul, largest g hg]
  refine ⟨d, hd, ?_⟩
  grw [← maximum, map_mul, map_pow, ← lower, ← pow_mul, ← mul_assoc]
  rfl

theorem pow_le_prod_gaussNorm (pole_le : ∀ g, PoleOrderLE (a * p * p) (f.1 g).series)
    (g : SL(2, ZMod p)) :
    (O.valuation p ^ (103680 * a * p) * gaussNorm O g f) ^ Fintype.card SL(2, ZMod p) ≤
      ∏ g, gaussNorm O g f := by
  let ν (g) := gaussNorm O g f
  obtain ⟨g₀, largest⟩ := Finite.exists_max ν
  let ε := O.valuation p ^ (36 * a)
  have step (e : SL(2, ZMod p) → ℕ) (he : 0 < ∑ h, e h) :
      {γ | ε ^ (∑ h, e h) * ∏ h, ν h ^ e h ≤
        min (∏ h, ν h ^ e h) (∏ h, ν (γ * h) ^ e h)} ^ 6 = Set.univ := by
    let F := ∏ h, translate f h ^ e h
    let μ (g) := gaussNorm O g F
    have poles (g) : PoleOrderLE ((a * ∑ h, e h : ℕ) * p * p) (F.1 g).series := by
      simpa [F, ← mul_sum, mul_right_comm] using
        PoleOrderLE.prod (s := univ) fun h _ => (pole_le (g * h)).pow (e h)
    obtain ⟨d, lower, le⟩ : ∃ d : SL(2, ZMod p), d 1 0 ≠ 0 ∧ ε ^ (∑ h, e h) * μ 1 ≤ μ d := by
      rw [← pow_mul, mul_assoc]
      exact exists_cusp_pow_mul_gaussNorm_le O F (by positivity) poles
    have loss : ε ^ (∑ h, e h) * μ 1 ≤ μ 1 :=
      mul_le_of_le_one_left' (pow_le_one' (pow_le_one' (O.valuation_le_one p) _) _)
    have spread : {γ | ε ^ (∑ h, e h) * μ 1 ≤ min (μ 1) (μ γ)} ^ 6 = Set.univ :=
      pow_six_eq_univ_of_shift_mem (le_min loss le) lower fun t =>
        le_min loss (loss.trans (gaussNorm_le_shift O F t))
    simpa only [μ, F, map_prod, map_pow, gaussNorm_translate, one_mul] using spread
  have enough : 2 * (2 * 6) ^ 2 * Real.log (2 * Fintype.card SL(2, ZMod p)) ≤ (1440 * p : ℕ) := by
    push_cast
    linarith [log_two_mul_card_le (p := p), Real.log_le_self p.cast_nonneg]
  obtain ⟨-, mean⟩ : ∃ _ : Unit, ∀ (_ : Unit) g,
      (ε ^ (2 * (1440 * p)) * ν g) ^ Fintype.card SL(2, ZMod p) ≤ ∏ h, ν h :=
    exists_pow_le_prod_of_pow_eq_univ (by norm_num) (w₀ := ()) (largest := fun _ => largest)
      (step := fun e he _ => by simpa only [exists_const] using step e he) (hr := enough)
  rw [show 103680 * a * p = 36 * a * (2 * (1440 * p)) by ring, pow_mul]
  exact mean () g

variable {O} in
theorem smul_mem_coeffSubring_of_prod_mem (pole_le : ∀ g, PoleOrderLE (a * p) (f.1 g).series)
    {t : ℂ} (ht : t / p ∈ O) (prod_mem : (∏ g, f.1 g).series ∈ coeffSubring O.toSubring)
    (g : SL(2, ZMod p)) : (t ^ (103680 * a) • f.1 g).series ∈ coeffSubring O.toSubring := by
  have t_le : O.valuation t ≤ O.valuation p := by
    simpa [← O.valuation_le_one_iff, div_le_one₀, zero_lt_iff, NeZero.ne] using ht
  have prod_le : gaussNorm O 1 (∏ g, translate f g) ≤ 1 :=
    gaussNorm_le_iff.2 fun k => by simpa using O.valuation_le_one ⟨_, prod_mem k⟩
  have pow_le := calc
    ((O.valuation p ^ (103680 * a) * gaussNorm O g f) ^ p) ^ Fintype.card SL(2, ZMod p)
      ≤ gaussNorm O 1 (∏ g, translate f g) ^ p := by
        simpa [mul_pow _ _ p, ← pow_mul, prod_pow] using
          pow_le_prod_gaussNorm O (f ^ p) ha (fun g => by simpa using (pole_le g).pow p) g
    _ ≤ 1 := pow_le_one' prod_le p
  rw [pow_le_one_iff Fintype.card_ne_zero, pow_le_one_iff (NeZero.ne p)] at pow_le
  intro m
  grw [← t_le, ← valuation_coeff_le_gaussNorm O g f m] at pow_le
  simpa [← O.valuation_le_one_iff] using pow_le

end Modular.regularFunctions
