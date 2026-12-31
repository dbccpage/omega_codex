import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialFamilies.MonomialExpansion
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.MixedMonomialBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialIntegralShiftProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

variable {h : ℕ}

def InFrequencyCone (ℓ : ℝ) (w : LineParameters h) : Prop :=
  0 ≤ w.2.2 ∧ (∀ k, 0 ≤ w.2.1 k) ∧ 0 ≤ w.1 + ∑ k, w.2.1 k ∧ ℓ ≤ w.1 + 2 * ∑ k, w.2.1 k

theorem inFrequencyCone_add {ℓ ℓ' : ℝ} {a b : LineParameters h} (ha : InFrequencyCone ℓ a) (hb : InFrequencyCone ℓ' b) : InFrequencyCone (ℓ + ℓ') (a + b) := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  simp only [InFrequencyCone, Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
  exact ⟨by linarith, fun k => by linarith [a2 k, b2 k], by linarith, by linarith⟩

theorem inFrequencyCone_zero : InFrequencyCone 0 (0 : LineParameters h) := by simp [InFrequencyCone]

theorem Cn_finset_sum {ι : Type} (u : Finset ι) (ℓ : ι → ℝ) (w : ι → LineParameters h) (hw : ∀ x ∈ u, InFrequencyCone (ℓ x) (w x)) :
    InFrequencyCone (∑ x ∈ u, ℓ x) (∑ x ∈ u, w x) := by
  induction u using Finset.induction_on with
  | empty => simpa using (inFrequencyCone_zero (h := h))
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact inFrequencyCone_add (hw a (Finset.mem_insert_self _ _)) (ih fun x hx => hw x (Finset.mem_insert_of_mem hx))

theorem Cn_of_le {ℓ ℓ' : ℝ} {w : LineParameters h} (hw : InFrequencyCone ℓ w) (hl : ℓ' ≤ ℓ) : InFrequencyCone ℓ' w :=
  ⟨hw.1, hw.2.1, hw.2.2.1, hl.trans hw.2.2.2⟩

theorem norm_cpow_eq_exp_log_mul {B : Places} (p : B.P) (hp : nm p ≠ 0) (z : ℂ) :
    (nm p : ℂ) ^ z = exp ((Real.log (nm p) : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp)]
  congr 2
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]

theorem log_len {B : Places} (hn : ∀ p : B.P, 2 ≤ nm p) (μ : B.P →₀ ℕ) :
    Real.log (len μ) = ∑ p ∈ μ.support, μ p • Real.log (nm p) := by
  have e : (len μ : ℝ) = ∏ p ∈ μ.support, (nm p : ℝ) ^ μ p := by
    simp only [len, Finsupp.prod, Nat.cast_prod, Nat.cast_pow]
  rw [e, Real.log_prod (fun p _ => pow_ne_zero _ (by have := hn p; positivity))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.log_pow, nsmul_eq_mul]

theorem sum_single (a : Fin h) (x : ℝ) (z : Fin h → ℂ) :
    ∑ k, ((Pi.single a x : Fin h → ℝ) k : ℂ) * z k = x * z a := by
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  simp

section leaves
variable {B : Base} (W : TowerWithFamilies B) (ψ : Fin h → Option B.Form) (u : ℂ)

def φs (s : Pt h) : B.P → ℂ := sh W.φ (u + s.1)
def Θφs (s : Pt h) : B.P → ℂ := sh W.φ (u + s.1) - sh (sh W.φ (u + s.1)) s.2.2
def Θψs (s : Pt h) : B.P → ℂ :=
  sh (az W ψ s.2.1) (-(u + s.1)) - sh (sh (az W ψ s.2.1) (-(u + s.1))) s.2.2
def Θs (s : Pt h) : B.P → ℂ := Θφs W u s + Θψs W ψ u s

def sg (b : Bool) : ℂ := if b then -1 else 1
def frL (p : B.P) : Bool × Option (Fin h) → LineParameters h
  | (b, none) => (Real.log (nm p), 0, if b then Real.log (nm p) else 0)
  | (b, some a) => (-Real.log (nm p), Pi.single a (Real.log (nm p)), if b then Real.log (nm p) else 0)
def cfL (mφ mψ : ℂ) (p : B.P) : Bool × Option (Fin h) → ℂ
  | (b, none) => mφ * sg b * (W.φ p * (nm p : ℂ) ^ (-u))
  | (b, some a) => mψ * sg b * (st (off W.S (dt B (ψ a))) p * (nm p : ℂ) ^ u)

theorem inFrequencyCone_log_frL (p : B.P) (hp : 2 ≤ nm p) (r : Bool × Option (Fin h)) : InFrequencyCone (Real.log (nm p)) (frL p r) := by
  have hL : 0 ≤ Real.log (nm p) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ nm p))
  obtain ⟨b, _ | a⟩ := r
  · refine ⟨?_, fun k => by simp [frL], ?_, ?_⟩ <;> cases b <;> simp [frL, hL]
  · refine ⟨?_, fun k => ?_, ?_, ?_⟩
    · cases b <;> simp [frL, hL]
    · simp only [frL, Pi.single_apply]; split_ifs <;> simp [hL]
    · simp [frL, Finset.sum_pi_single']
    · simp [frL, Finset.sum_pi_single']; linarith

theorem leaf (hn : ∀ p : B.P, 2 ≤ nm p) (mφ mψ : ℂ) (p : B.P) (s : Pt h) :
    mφ * Θφs W u s p + mψ * Θψs W ψ u s p = ∑ r, cfL W ψ u mφ mψ p r * E (frL p r) s := by
  have hp : nm p ≠ 0 := by have := hn p; omega
  have hφ : mφ * Θφs W u s p = cfL W ψ u mφ mψ p (true, none) * E (frL p (true, none)) s +
      cfL W ψ u mφ mψ p (false, none) * E (frL p (false, none)) s := by
    simp only [Θφs, sh, Pi.sub_apply, cfL, sg, frL, E, if_true, Bool.false_eq_true, if_false, norm_cpow_eq_exp_log_mul p hp,
      Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, sub_zero]
    simp only [mul_neg, neg_neg, mul_add, neg_add, sub_eq_add_neg, neg_mul, Complex.exp_add, Complex.exp_neg]
    ring
  have hψ : mψ * Θψs W ψ u s p = ∑ a, (cfL W ψ u mφ mψ p (true, some a) * E (frL p (true, some a)) s +
      cfL W ψ u mφ mψ p (false, some a) * E (frL p (false, some a)) s) := by
    simp only [Θψs, az, sh, Pi.sub_apply, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [cfL, sg, frL, E, if_true, Bool.false_eq_true, if_false, norm_cpow_eq_exp_log_mul p hp, sum_single,
      Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_neg]
    simp only [mul_neg, neg_neg, mul_add, neg_add, sub_eq_add_neg, neg_mul, Complex.exp_add, Complex.exp_neg]
    ring
  rw [hφ, hψ, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option, Fintype.sum_option,
    Finset.sum_add_distrib]
  ring

theorem fam_mono (hn : ∀ p : B.P, 2 ≤ nm p) (mφ mψ : ℂ) (μ : B.P →₀ ℕ) (R : Set (LineParameters h)) :
    IsSummableExponentialFamily (fun s => mono (fun p => mφ * Θφs W u s p + mψ * Θψs W ψ u s p) μ) R (InFrequencyCone (Real.log (len μ))) := by
  refine (IsSummableExponentialFamily.fin (N := MonomialFactorIndex μ → Bool × Option (Fin h)) (fun g => ∏ x, cfL W ψ u mφ mψ x.1.1 (g x))
    (fun g => ∑ x, frL x.1.1 (g x)) R (fun g => ?_)).congr
      fun s => mono_exp (fun p s => mφ * Θφs W u s p + mψ * Θψs W ψ u s p) (cfL W ψ u mφ mψ) frL
        (fun p s => leaf W ψ u hn mφ mψ p s) μ s
  have := Cn_finset_sum Finset.univ (fun x : MonomialFactorIndex μ => Real.log (nm x.1.1)) (fun x => frL x.1.1 (g x))
    (fun x _ => inFrequencyCone_log_frL x.1.1 (hn _) _)
  rw [sum_monomialFactorIndex μ (fun p => Real.log (nm p)), ← log_len hn] at this
  exact this

theorem leafφ (hn : ∀ p : B.P, 2 ≤ nm p) (p : B.P) (s : Pt h) :
    φs W u s p = ∑ _r : Unit, cfL W ψ u 1 1 p (false, none) * E (frL p (false, none)) s := by
  have hp : nm p ≠ 0 := by have := hn p; omega
  simp only [Finset.univ_unique, Finset.sum_singleton, φs, sh, cfL, sg, frL, E, Bool.false_eq_true, if_false,
    norm_cpow_eq_exp_log_mul p hp, Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, sub_zero]
  simp only [mul_neg, mul_add, neg_add, neg_mul, Complex.exp_add]
  ring

def vandermondeFactor (vdm : Bool) (s : Pt h) : ℂ := if vdm then (Matrix.vandermonde fun a => exp (s.2.1 a)).det else 1
def expFrequencyFactor (j : ℤ) (s : Pt h) : ℂ := ∏ a, exp (j * s.2.1 a)
def IsFrequencyShift (E4 : ℝ) (j : ℤ) (w : LineParameters h) : Prop := w.1 = 0 ∧ w.2.2 = -E4 ∧ ∀ k, -((j : ℝ) + h) ≤ w.2.1 k

theorem tcpow (τ : ℝ) (hτ : 0 < τ) (α : ℂ) : (τ : ℂ) ^ α = exp ((Real.log τ : ℂ) * α) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hτ.ne'), Complex.ofReal_log hτ.le]

theorem fam_shift (vdm : Bool) (j : ℤ) (τ : ℝ) (hτ : 0 < τ) (R : Set (LineParameters h)) :
    IsSummableExponentialFamily (fun s => (τ : ℂ) ^ s.2.2 * vandermondeFactor vdm s * expFrequencyFactor j s) R (IsFrequencyShift (Real.log τ) j) := by
  cases vdm
  · refine (IsSummableExponentialFamily.fin (N := Unit) (fun _ => 1) (fun _ => ((0 : ℝ), fun _ => -(j : ℝ), -Real.log τ)) R
      (fun _ => ⟨rfl, rfl, fun k => by have : (0 : ℝ) ≤ h := Nat.cast_nonneg h; linarith⟩)).congr fun s => ?_
    simp only [vandermondeFactor, expFrequencyFactor, tcpow τ hτ, E, Bool.false_eq_true, if_false, mul_one, one_mul, Finset.univ_unique,
      Finset.sum_singleton, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [zero_mul, neg_zero, zero_sub, neg_mul, Finset.sum_neg_distrib]
    ring
  · refine (IsSummableExponentialFamily.fin (N := Equiv.Perm (Fin h)) (fun e => ((Equiv.Perm.sign e : ℤ) : ℂ))
      (fun e => ((0 : ℝ), fun k => -((e.symm k : ℕ) : ℝ) - j, -Real.log τ)) R
      (fun e => ⟨rfl, rfl, fun k => ?_⟩)).congr fun s => ?_
    rotate_left
    · have : ((e.symm k : ℕ) : ℝ) ≤ h := by exact_mod_cast (e.symm k).2.le
      linarith
    · simp only [vandermondeFactor, expFrequencyFactor, if_true, Matrix.det_apply, Matrix.vandermonde_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      simp only [E, tcpow τ hτ, ← Complex.exp_nat_mul, ← Complex.exp_sum]
      have hs : ∑ i : Fin h, ((i : ℕ) : ℂ) * s.2.1 (e i) = ∑ k, ((e.symm k : ℕ) : ℂ) * s.2.1 k := by
        rw [← Equiv.sum_comp e (fun k => ((e.symm k : ℕ) : ℂ) * s.2.1 k)]
        simp
      rw [hs, show ∀ (g A B C : ℂ), exp A * (g * exp B) * exp C = g * exp (A + B + C) from fun g A B C => by
        rw [Complex.exp_add, Complex.exp_add]; ring]
      congr 2
      push_cast
      simp only [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, zero_mul, neg_zero]
      ring
end leaves
end ArtinGaloisProofs.MonomialIntegralShiftProof
