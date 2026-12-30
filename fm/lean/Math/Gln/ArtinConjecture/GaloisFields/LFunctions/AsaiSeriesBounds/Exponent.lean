import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiSeriesBounds.FinitePlacesSummable
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s3a
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

section ser
variable {B : Base}

def T1 (a : B.P → ℂ) (w : ℂ) (p : B.P) : ℂ := mu p * sh a w p / (Real.sqrt (deg p) : ℂ)
def T2 (a : B.P → ℂ) (w : ℂ) (p : B.P) : ℂ := sh a w p * sh a w (bar p)
def hh (c : ℤˣ) (a : B.P → ℂ) (w : ℂ) : ℂ := ((c : ℤ) : ℂ) * ∑' p, T1 a w p + (∑' p, T2 a w p) / 2
def FinitePlacesExponent (F : Finset B.V) (c c' : ℤˣ) (a b : B.P → ℂ) (w : ℂ) : ℂ :=
  ∑' p, if pl p ∈ F then ((c : ℤ) : ℂ) * T1 a w p + T2 a w p / 2 - (((c' : ℤ) : ℂ) * T1 b w p + T2 b w p / 2) else 0

theorem asaiProduct_shift_eq_exp (c : ℤˣ) (a : B.P → ℂ) (w : ℂ) : Apm c (sh a w) = exp (hh c a w) := rfl

theorem norm_conj_eq (p : B.P) : nm (bar p) = nm p := by
  have h1 : pl (bar p) = pl p := by unfold pl bar; by_cases h : B.split p.1.1 <;> simp [h]
  have h2 : deg (bar p) = deg p := by unfold deg bar; by_cases h : B.split p.1.1 <;> simp [h]
  unfold nm; rw [h1, h2]

variable (hq : ∀ v, 2 ≤ B.q v)
include hq

theorem one_le_primeNorm_cast (p : B.P) : (1 : ℝ) ≤ nm p := by
  have := hq (pl p)
  unfold nm; exact_mod_cast Nat.one_le_pow _ _ (by omega)

theorem bd_sh {a : B.P → ℂ} {K θ σ : ℝ} (ha : ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-θ)) {w : ℂ} (hw : σ ≤ w.re) (p : B.P) :
    ‖sh a w p‖ ≤ K * (nm p : ℝ) ^ (-(θ + σ)) := by
  have h1 := one_le_primeNorm_cast hq p
  have hpos : 0 < nm p := by exact_mod_cast (lt_of_lt_of_le one_pos h1)
  unfold sh
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpos, neg_re]
  have e : (nm p : ℝ) ^ (-(θ + σ)) = (nm p : ℝ) ^ (-θ) * (nm p : ℝ) ^ (-σ) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  rw [e, ← mul_assoc]
  apply mul_le_mul (ha p) (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (Real.rpow_nonneg (by linarith) _)
    (le_trans (norm_nonneg _) (ha p))

theorem bd_T1 {a : B.P → ℂ} {K θ σ : ℝ} (ha : ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-θ)) {w : ℂ} (hw : σ ≤ w.re) (p : B.P) :
    ‖T1 a w p‖ ≤ K * (nm p : ℝ) ^ (-(θ + σ)) := by
  unfold T1
  have hmu : ‖mu p‖ ≤ 1 := by unfold mu; split_ifs <;> simp
  have hd : (1 : ℝ) ≤ ‖(Real.sqrt (deg p) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.one_le_sqrt.mpr
    have h1 : 1 ≤ deg p := (p.1.2.2).pos
    exact_mod_cast h1
  rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
  have h := bd_sh hq ha hw p
  have h0 : 0 ≤ K * (nm p : ℝ) ^ (-(θ + σ)) := le_trans (norm_nonneg _) h
  calc ‖mu p‖ * ‖sh a w p‖ ≤ 1 * (K * (nm p : ℝ) ^ (-(θ + σ))) := mul_le_mul hmu h (norm_nonneg _) zero_le_one
    _ ≤ K * (nm p : ℝ) ^ (-(θ + σ)) * ‖(Real.sqrt (deg p) : ℂ)‖ := by nlinarith

theorem bd_T2 {a : B.P → ℂ} {K θ σ : ℝ} (ha : ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-θ)) {w : ℂ} (hw : σ ≤ w.re)
    (hs : 0 ≤ θ + σ) (p : B.P) :
    ‖T2 a w p‖ ≤ K ^ 2 * (nm p : ℝ) ^ (-(θ + σ)) := by
  unfold T2
  have h1 := bd_sh hq ha hw p
  have h2 := bd_sh hq ha hw (bar p)
  rw [norm_conj_eq] at h2
  have hn := one_le_primeNorm_cast hq p
  have hx : (nm p : ℝ) ^ (-(θ + σ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have hx0 : 0 ≤ (nm p : ℝ) ^ (-(θ + σ)) := Real.rpow_nonneg (by linarith) _
  have h0 : 0 ≤ K * (nm p : ℝ) ^ (-(θ + σ)) := le_trans (norm_nonneg _) h1
  rw [norm_mul]
  calc ‖sh a w p‖ * ‖sh a w (bar p)‖ ≤ (K * (nm p : ℝ) ^ (-(θ + σ))) * (K * (nm p : ℝ) ^ (-(θ + σ))) :=
        mul_le_mul h1 h2 (norm_nonneg _) h0
    _ ≤ K ^ 2 * (nm p : ℝ) ^ (-(θ + σ)) := by
        have : (K * (nm p : ℝ) ^ (-(θ + σ))) * (K * (nm p : ℝ) ^ (-(θ + σ))) =
          K ^ 2 * (nm p : ℝ) ^ (-(θ + σ)) * (nm p : ℝ) ^ (-(θ + σ)) := by ring
        rw [this]
        have hK2 : 0 ≤ K ^ 2 * (nm p : ℝ) ^ (-(θ + σ)) := by positivity
        nlinarith

theorem diff_T1 (a : B.P → ℂ) (p : B.P) : Differentiable ℂ (fun w => T1 a w p) := by
  have hn : (nm p : ℂ) ≠ 0 := by have := one_le_primeNorm_cast hq p; exact_mod_cast (show nm p ≠ 0 by intro h; rw [h] at this; norm_num at this)
  unfold T1 sh
  exact ((differentiable_const _).mul ((differentiable_const _).mul (differentiable_neg.const_cpow (Or.inl hn)))).div_const _

theorem diff_T2 (a : B.P → ℂ) (p : B.P) : Differentiable ℂ (fun w => T2 a w p) := by
  have hn : ∀ p : B.P, (nm p : ℂ) ≠ 0 := fun p => by
    have := one_le_primeNorm_cast hq p; exact_mod_cast (show nm p ≠ 0 by intro h; rw [h] at this; norm_num at this)
  unfold T2 sh
  exact ((differentiable_const _).mul (differentiable_neg.const_cpow (Or.inl (hn p)))).mul
    ((differentiable_const _).mul (differentiable_neg.const_cpow (Or.inl (hn (bar p)))))

omit hq in
theorem units_norm (c : ℤˣ) : ‖((c : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or c with h | h <;> simp [h]

end ser
end ArtinGaloisProofs.a12_s3a
