import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalContinuation.Uniqueness
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalContinuation.LocalFactorFormula
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalFactorLogarithmicSeries
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

def sr (b : Bool) : ℝ := if b then 1 else -1

theorem norm_shiftedRoot (Q : ℕ) {m : ℕ} (t : Fin m → ℝ) (u : ℂ) (x : ℂ × Bool × Fin m) :
    ‖zA Q t u x‖ = ‖x.1‖ / Real.sqrt Q * Real.exp (sr x.2.1 * Real.log Q * u.re) := by
  unfold zA zc zk
  rw [norm_mul, norm_mul, norm_div, Complex.norm_exp, Complex.norm_exp]
  have h1 : (sg x.2.1 * (Real.log Q : ℂ) * ((t x.2.2 : ℂ) * I)).re = 0 := by
    cases x.2.1 <;> simp [sg, Complex.log_im, Complex.natCast_arg]
  have h2 : (sg x.2.1 * (Real.log Q : ℂ) * u).re = sr x.2.1 * Real.log Q * u.re := by
    cases x.2.1 <;> simp [sg, sr, Complex.log_im, Complex.natCast_arg, Complex.log_re, Complex.norm_natCast]
  rw [h1, h2, Real.exp_zero, mul_one]
  simp [Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem sqrt_exp (Q : ℕ) (hQ : 1 < Q) : Real.sqrt Q = Real.exp (Real.log Q / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by exact_mod_cast (show 0 < Q by omega))]
  ring_nf

theorem norm_zA_le_exp (Q : ℕ) (hQ : 1 < Q) {m : ℕ} (t : Fin m → ℝ) (u : ℂ) (x : ℂ × Bool × Fin m) (ϑ : ℝ)
    (h : ‖x.1‖ ≤ (Q : ℝ) ^ ((1 : ℝ) / 2 - ϑ)) :
    ‖zA Q t u x‖ ≤ Real.exp (Real.log Q * (sr x.2.1 * u.re - ϑ)) := by
  rw [norm_shiftedRoot, sqrt_exp Q hQ, Real.rpow_def_of_pos (by exact_mod_cast (show 0 < Q by omega))] at *
  calc ‖x.1‖ / Real.exp (Real.log Q / 2) * Real.exp (sr x.2.1 * Real.log Q * u.re)
      ≤ Real.exp (Real.log Q * ((1 : ℝ) / 2 - ϑ)) / Real.exp (Real.log Q / 2) *
          Real.exp (sr x.2.1 * Real.log Q * u.re) := by gcongr
    _ = _ := by rw [← Real.exp_sub, ← Real.exp_add]; ring_nf

theorem exp_le_norm_zA (Q : ℕ) (hQ : 1 < Q) {m : ℕ} (t : Fin m → ℝ) (u : ℂ) (x : ℂ × Bool × Fin m) (ϑ : ℝ)
    (h : (Q : ℝ) ^ (-((1 : ℝ) / 2 - ϑ)) ≤ ‖x.1‖) :
    Real.exp (Real.log Q * (sr x.2.1 * u.re - 1 + ϑ)) ≤ ‖zA Q t u x‖ := by
  rw [norm_shiftedRoot, sqrt_exp Q hQ]
  rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < Q by omega))] at h
  calc Real.exp (Real.log Q * (sr x.2.1 * u.re - 1 + ϑ))
      = Real.exp (Real.log Q * -((1 : ℝ) / 2 - ϑ)) / Real.exp (Real.log Q / 2) *
          Real.exp (sr x.2.1 * Real.log Q * u.re) := by rw [← Real.exp_sub, ← Real.exp_add]; ring_nf
    _ ≤ _ := by gcongr

theorem shiftedRoot_eq_zero (Q : ℕ) {m : ℕ} (t : Fin m → ℝ) (u : ℂ) (x : ℂ × Bool × Fin m) (h : x.1 = 0) :
    zA Q t u x = 0 := by simp [zA, zc, h]

section FactorRepresentation
variable (Q : ℕ) {m N N' : ℕ} (t : Fin m → ℝ) (xs : Fin N → ℂ × Bool × Fin m) (ys : Fin N' → ℂ × Bool × Fin m)

abbrev IdI (N : ℕ) : Type := Fin N ⊕ {p : Fin N × Fin N // p.1 < p.2}
def cI : IdI N → ℂ
  | Sum.inl i => sg (xs i).2.1 * zc Q t (xs i)
  | Sum.inr p => zc Q t (xs p.1.1) * zc Q t (xs p.1.2)
def kI : IdI N → ℂ
  | Sum.inl i => zk Q (xs i)
  | Sum.inr p => zk Q (xs p.1.1) + zk Q (xs p.1.2)
def sI : IdI N → Bool
  | Sum.inl _ => false
  | Sum.inr p => ((xs p.1.1).2.1 != (xs p.1.2).2.1)

def cS : Fin N × Fin N' → ℂ := fun p => zc Q t (xs p.1) * zc Q t (ys p.2)
def kS : Fin N × Fin N' → ℂ := fun p => zk Q (xs p.1) + zk Q (ys p.2)
def sS : Fin N × Fin N' → Bool := fun p => ((xs p.1).2.1 != (ys p.2).2.1)

theorem wf_inl (u : ℂ) (i : Fin N) : wf (cI Q t xs) (kI Q xs) (Sum.inl i) u = sg (xs i).2.1 * zA Q t u (xs i) := by
  simp [wf, cI, kI, zA, mul_assoc]

theorem wf_inr (u : ℂ) (p : {p : Fin N × Fin N // p.1 < p.2}) :
    wf (cI Q t xs) (kI Q xs) (Sum.inr p) u = zA Q t u (xs p.1.1) * zA Q t u (xs p.1.2) := by
  simp only [wf, cI, kI, zA, add_mul, Complex.exp_add]; ring

theorem wf_S (u : ℂ) (p : Fin N × Fin N') :
    wf (cS Q t xs ys) (kS Q xs ys) p u = zA Q t u (xs p.1) * zA Q t u (ys p.2) := by
  simp only [wf, cS, kS, zA, add_mul, Complex.exp_add]; ring

theorem ite_bne_eq_ite_eq (b b' : Bool) (w : ℂ) :
    (if (b != b') = true then 1 - w else (1 - w)⁻¹) = (if b = b' then (1 - w)⁻¹ else 1 - w) := by
  cases b <;> cases b' <;> simp

theorem Gf_eq_Gin (u : ℂ) : SignedFactorProduct (cI Q t xs) (kI Q xs) (sI xs) u =
    Gin (fun i => zA Q t u (xs i)) (fun i => (xs i).2.1) := by
  rw [SignedFactorProduct, Fintype.prod_sum_type, Gin, ← Finset.prod_inv_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [sI, wf_inl, Bool.false_eq_true, if_false]
  · refine Finset.prod_congr rfl fun p _ => ?_
    simp only [sI, wf_inr]
    exact ite_bne_eq_ite_eq _ _ _

theorem Gf_eq_Gsp (u : ℂ) : SignedFactorProduct (cS Q t xs ys) (kS Q xs ys) (sS xs ys) u =
    Gsp (fun i => zA Q t u (xs i)) (fun i => (xs i).2.1) (fun j => zA Q t u (ys j)) (fun j => (ys j).2.1) := by
  rw [SignedFactorProduct, Gsp]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [sS, wf_S]
  exact ite_bne_eq_ite_eq _ _ _

theorem rootExponent_ne_zero (hQ : 1 < Q) (x : ℂ × Bool × Fin m) : zk Q x ≠ 0 := by
  have : (Real.log Q : ℂ) ≠ 0 := by
    have : 0 < Real.log Q := Real.log_pos (by exact_mod_cast hQ)
    exact_mod_cast this.ne'
  unfold zk; cases x.2.1
  · simp only [sg, Bool.false_eq_true, if_false, neg_one_mul, neg_ne_zero]; exact this
  · simp only [sg, if_true, one_mul]; exact this

theorem zk_add_zk_ne_zero (hQ : 1 < Q) (x y : ℂ × Bool × Fin m) (h : x.2.1 = y.2.1) : zk Q x + zk Q y ≠ 0 := by
  have : (Real.log Q : ℂ) ≠ 0 := by
    have : 0 < Real.log Q := Real.log_pos (by exact_mod_cast hQ)
    exact_mod_cast this.ne'
  unfold zk; rw [h]; obtain ⟨r, b, j⟩ := y; intro h0; apply this
  cases b <;> simp only [sg, Bool.false_eq_true, if_false, if_true] at h0 <;>
    first | linear_combination h0 / 2 | linear_combination -h0 / 2

theorem kI_ne_zero (hQ : 1 < Q) : ∀ k, sI xs k = false → kI Q xs k ≠ 0
  | Sum.inl i, _ => rootExponent_ne_zero Q hQ _
  | Sum.inr p, h => zk_add_zk_ne_zero Q hQ _ _ (by simpa [sI] using h)

theorem kS_ne_zero (hQ : 1 < Q) : ∀ k, sS xs ys k = false → kS Q xs ys k ≠ 0 :=
  fun p h => zk_add_zk_ne_zero Q hQ _ _ (by simpa [sS] using h)
end FactorRepresentation

section nonzero
variable {ι : Type} [Fintype ι] (c : ι → ℂ) (κ : ι → ℂ) (σ : ι → Bool)

theorem numerator_and_denominatorFactorProduct_ne_zero (u : ℂ) (h : ∀ k, 1 - wf c κ k u ≠ 0) : NumeratorFactorProduct c κ σ u ≠ 0 ∧ DenominatorFactorProduct c κ σ u ≠ 0 := by
  constructor
  · rw [NumeratorFactorProduct, Finset.prod_ne_zero_iff]
    intro k _; by_cases hk : σ k <;> simp [hk, h k]
  · rw [DenominatorFactorProduct, Finset.prod_ne_zero_iff]
    intro k _; by_cases hk : σ k <;> simp [hk, h k]

theorem one_sub_ne' {w : ℂ} (h : ‖w‖ ≠ 1) : 1 - w ≠ 0 := by
  intro h0; apply h; rw [show w = 1 by linear_combination -h0]; simp

def GoodM (A : ℝ) (b : Bool) (z : ℂ) : Prop :=
  (b = true → (z = 0 ∨ 1 < ‖z‖) ∧ ‖z‖ ≤ A) ∧ (b = false → ‖z‖ * A < 1 ∧ ‖z‖ < 1)

theorem single_ne {A : ℝ} {b : Bool} {z : ℂ} (h : GoodM A b z) : 1 - sg b * z ≠ 0 := by
  cases b
  · have := (h.2 rfl).2
    apply one_sub_ne'; simp [sg]; linarith
  · rcases (h.1 rfl).1 with h0 | h1
    · simp [sg, h0]
    · apply one_sub_ne'; simp [sg]; linarith

theorem pair_ne {A : ℝ} (hA : 1 ≤ A) {b b' : Bool} {z z' : ℂ} (h : GoodM A b z) (h' : GoodM A b' z') :
    1 - z * z' ≠ 0 := by
  apply one_sub_ne'
  rw [norm_mul]
  cases b <;> cases b'
  · have := (h.2 rfl).2; have := (h'.2 rfl).2
    have : ‖z‖ * ‖z'‖ < 1 := by nlinarith [norm_nonneg z, norm_nonneg z']
    linarith
  · have h1 := (h.2 rfl).1; have h2 := (h'.1 rfl).2
    have : ‖z‖ * ‖z'‖ ≤ ‖z‖ * A := by gcongr
    linarith
  · have h1 := (h.1 rfl).2; have h2 := (h'.2 rfl).1
    have : ‖z‖ * ‖z'‖ ≤ A * ‖z'‖ := by gcongr
    linarith [mul_comm A ‖z'‖]
  · rcases (h.1 rfl).1 with h0 | h1
    · simp [h0]
    rcases (h'.1 rfl).1 with h0' | h1'
    · simp [h0']
    have : 1 < ‖z‖ * ‖z'‖ := by nlinarith
    linarith
end nonzero

end ArtinGaloisProofs.LocalFactorLogarithmicSeries
