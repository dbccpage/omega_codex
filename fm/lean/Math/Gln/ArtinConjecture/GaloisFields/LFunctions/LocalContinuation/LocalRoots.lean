import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalContinuation.LogarithmicSeries
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalContinuation.ConjugateDualRank
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalFactorLogarithmicSeries
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem one_lt_Q (w : RamanujanSelberg.Pl k) : 1 < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by rw [_root_.Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by rw [_root_.Ne, Ideal.absNorm_eq_one_iff]; exact w.isPrime.ne_top
  omega

theorem cpow_pow (Q m : ℕ) (hQ : 0 < Q) (e : ℂ) :
    (((Q ^ m : ℕ) : ℂ)) ^ e = exp (e * (Real.log Q : ℂ)) ^ m := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos hQ m).ne'), ← Complex.exp_nat_mul]
  congr 1
  have : Complex.log ((Q ^ m : ℕ) : ℂ) = (m : ℂ) * (Real.log Q : ℂ) := by
    rw [show ((Q ^ m : ℕ) : ℂ) = ((((Q : ℝ) ^ m : ℝ)) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (by positivity), Real.log_pow]
    push_cast; ring
  rw [this]; ring

theorem sqrt_mul_pow_natCast (m Q : ℕ) : Real.sqrt ((m : ℝ) * (Q : ℝ) ^ m) = Real.sqrt m * Real.sqrt Q ^ m := by
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  congr 1
  rw [show (Q : ℝ) ^ m = (Real.sqrt Q ^ m) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)]]
  exact Real.sqrt_sq (by positivity)

def atoms (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {m : ℕ} (π : Fin m → (base T).Form) (w : RamanujanSelberg.Pl k) :
    Multiset (ℂ × Bool × Fin m) :=
  (Finset.univ : Finset (Fin m)).val.bind (fun j => (roots ((base T).star (π j)).out.1 w).map fun β => (β, true, j)) +
  (Finset.univ : Finset (Fin m)).val.bind (fun a => (roots (π a).out.1 w).map fun α => (α, false, a))

def zc (Q : ℕ) {m : ℕ} (t : Fin m → ℝ) (x : ℂ × Bool × Fin m) : ℂ :=
  x.1 / (Real.sqrt Q : ℂ) * exp (sg x.2.1 * (Real.log Q : ℂ) * (t x.2.2 * I))
def zk (Q : ℕ) {m : ℕ} (x : ℂ × Bool × Fin m) : ℂ := sg x.2.1 * (Real.log Q : ℂ)
def zA (Q : ℕ) {m : ℕ} (t : Fin m → ℝ) (u : ℂ) (x : ℂ × Bool × Fin m) : ℂ := zc Q t x * exp (zk Q x * u)

theorem zA_true_eq_div_mul_exp (Q : ℕ) {m : ℕ} (t : Fin m → ℝ) (u β : ℂ) (j : Fin m) :
    zA Q t u (β, true, j) = β / (Real.sqrt Q : ℂ) * exp ((u + t j * I) * (Real.log Q : ℂ)) := by
  simp only [zA, zc, zk, sg, if_true, one_mul, mul_assoc, ← Complex.exp_add]
  congr 2; ring

theorem zA_false_eq_div_mul_exp_neg (Q : ℕ) {m : ℕ} (t : Fin m → ℝ) (u α : ℂ) (j : Fin m) :
    zA Q t u (α, false, j) = α / (Real.sqrt Q : ℂ) * exp (-(u + t j * I) * (Real.log Q : ℂ)) := by
  simp only [zA, zc, zk, sg, Bool.false_eq_true, if_false, mul_assoc, ← Complex.exp_add]
  congr 2; ring

theorem Ju_apply_eq_sum_sub_sum {B : Base} (W : TowerWithFamilies B) {m : ℕ} (π : Fin m → B.Form) (t : Fin m → ℝ) (u : ℂ) (p : B.P) :
    DualShiftDifference W π t u p = ∑ j, W.dat (B.star (π j)) p * (nm p : ℂ) ^ (u + t j * I) -
      ∑ a, W.dat (π a) p * (nm p : ℂ) ^ (-(u + t a * I)) := by
  simp [DualShiftDifference, ArtinGalois.AutomorphicHeckeAnalysis.L6.dz, sh, Finset.sum_apply]

theorem formCoefficient_term_eq_sum_roots_pow (f : RamanujanSelberg.Form k) (p : (places k).P) (Q : ℕ) (hQ : Ideal.absNorm (wOf p).asIdeal = Q)
    (hQ0 : 0 < Q) (hm : 0 < deg p) (e : ℂ) :
    ArtinGalois.PW.normalizedPowerSumDatum f p * (((Q ^ deg p : ℕ)) : ℂ) ^ e = ((roots f (wOf p)).map fun r =>
      (r / (Real.sqrt Q : ℂ) * exp (e * (Real.log Q : ℂ))) ^ deg p).sum / (Real.sqrt (deg p) : ℂ) := by
  have hsm : (Real.sqrt (deg p) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (deg p) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    exact_mod_cast this.ne'
  have hsq : (Real.sqrt Q : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt Q := Real.sqrt_pos.2 (by exact_mod_cast hQ0)
    exact_mod_cast this.ne'
  unfold ArtinGalois.PW.normalizedPowerSumDatum
  rw [hQ, cpow_pow Q _ hQ0, sqrt_mul_pow_natCast]
  have h : ∀ r : ℂ, (r / (Real.sqrt Q : ℂ) * exp (e * (Real.log Q : ℂ))) ^ deg p / (Real.sqrt (deg p) : ℂ) =
      r ^ deg p * (exp (e * (Real.log Q : ℂ)) ^ deg p / ((Real.sqrt (deg p) : ℂ) * (Real.sqrt Q : ℂ) ^ deg p)) := by
    intro r; rw [mul_pow, div_pow]; field_simp
  symm
  rw [← Multiset.sum_map_div, Multiset.map_congr rfl fun r _ => h r, Multiset.sum_map_mul_right]
  push_cast
  ring

theorem key (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) {m : ℕ}
    (π : Fin m → (base T).Form) (t : Fin m → ℝ) (u : ℂ) (p : (base T).P) (hp : pl p ∉ (W0 T Tw n gc).S)
    (hm : 0 < deg p) (hQ : Ideal.absNorm (wOf p).asIdeal = (places k).q (pl p)) :
    DualShiftDifference (W0 T Tw n gc) π t u p = ((atoms T π (wOf p)).map fun x =>
      sg x.2.1 * zA ((places k).q (pl p)) t u x ^ deg p).sum / (Real.sqrt (deg p) : ℂ) := by
  have hQ0 : 0 < (places k).q (pl p) := by
    rw [← hQ]; exact (one_lt_Q _).le.trans_lt' (by norm_num) |>.trans_le le_rfl
  rw [Ju_apply_eq_sum_sub_sum]
  simp only [TowerWithFamilies.dat, off, hp, if_false]
  have hnm : (nm p : ℂ) = (((places k).q (pl p) ^ deg p : ℕ) : ℂ) := rfl
  simp only [hnm]
  have hb : ∀ (f : (base T).Form) (e : ℂ), (base T).dat f p * ((((places k).q (pl p) ^ deg p : ℕ)) : ℂ) ^ e =
      ((roots f.out.1 (wOf p)).map fun r => (r / (Real.sqrt ((places k).q (pl p)) : ℂ) *
        exp (e * (Real.log ((places k).q (pl p)) : ℂ))) ^ deg p).sum / (Real.sqrt (deg p) : ℂ) :=
    fun f e => formCoefficient_term_eq_sum_roots_pow f.out.1 p _ hQ hQ0 hm e
  simp only [hb]
  rw [atoms, Multiset.map_add, Multiset.sum_add, Multiset.map_bind, Multiset.map_bind, Multiset.sum_bind,
    Multiset.sum_bind, add_div, ← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum, Finset.sum_div,
    Finset.sum_div, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun β _ => ?_
    simp only [Function.comp, zA_true_eq_div_mul_exp, sg, if_true, one_mul]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Multiset.map_map, ← neg_div, ← Multiset.sum_map_neg]
    congr 2
    refine Multiset.map_congr rfl fun α _ => ?_
    simp only [Function.comp, zA_false_eq_div_mul_exp_neg, sg, Bool.false_eq_true, if_false, neg_one_mul]

end ArtinGaloisProofs.LocalFactorLogarithmicSeries
