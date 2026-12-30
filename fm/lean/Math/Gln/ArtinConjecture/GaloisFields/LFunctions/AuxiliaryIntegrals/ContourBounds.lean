import Gln.ArtinConjecture.GaloisFields.LFunctions.AuxiliaryIntegrals.BiasFiniteSum
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Aux
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

def OnC (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (cf : List (Ptc B)) : Prop :=
  ∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = W.ι i

def PoolNormSum (ax : W.Ax c) (i : W.Fam) (p : B.P) : ℝ :=
  ∑ π ∈ (ArtinGaloisProofs.ConfigMeasureFubini.pool_finite ax i).toFinset, (‖W.dat (B.star π) p‖ + ‖W.dat π p‖)

section
variable (hMo : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (i : W.Fam)
include hMo ax

theorem one_le_nm_cast (p : B.P) : (1 : ℝ) ≤ nm p := by
  exact_mod_cast ArtinGaloisProofs.A6Wick.placeNorm_pos₇ hMo ax.pl p

theorem sh_norm (f : B.P → ℂ) (u : ℂ) (p : B.P) : ‖sh f u p‖ = ‖f p‖ * (nm p : ℝ) ^ (-u.re) := by
  simp only [sh, norm_mul, Complex.norm_natCast_cpow_of_pos (ArtinGaloisProofs.A6Wick.placeNorm_pos₇ hMo ax.pl p), Complex.neg_re]

omit hMo in
theorem contourMajorant_nonneg (p : B.P) : 0 ≤ PoolNormSum ax i p :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem chg_bd {ξ : Ptc B} (hξ : W.Pool c i ξ.1 ∧ ξ.2.re = W.ι i) (hι : 0 ≤ W.ι i) (u : ℂ) (p : B.P) :
    ‖W.chg ξ p * (nm p : ℂ) ^ (-u)‖ ≤ PoolNormSum ax i p * (nm p : ℝ) ^ (W.ι i - u.re) := by
  have h1 := one_le_nm_cast hMo ax p
  have hn : (0 : ℝ) < nm p := by linarith
  have hm : ‖W.hm ξ p‖ = ‖W.dat (B.star ξ.1) p‖ * (nm p : ℝ) ^ (W.ι i) := by
    rw [TowerWithFamilies.hm, sh_norm hMo ax]; simp [hξ.2]
  have hp : ‖W.hp ξ p‖ ≤ ‖W.dat ξ.1 p‖ * (nm p : ℝ) ^ (W.ι i) := by
    rw [TowerWithFamilies.hp, sh_norm hMo ax, hξ.2]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (norm_nonneg _)
  have hE : ‖W.dat (B.star ξ.1) p‖ + ‖W.dat ξ.1 p‖ ≤ PoolNormSum ax i p :=
    Finset.single_le_sum (f := fun π => ‖W.dat (B.star π) p‖ + ‖W.dat π p‖) (fun _ _ => by positivity)
      ((ArtinGaloisProofs.ConfigMeasureFubini.pool_finite ax i).mem_toFinset.2 hξ.1)
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (ArtinGaloisProofs.A6Wick.placeNorm_pos₇ hMo ax.pl p), Complex.neg_re,
    sub_eq_add_neg, Real.rpow_add hn, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc ‖W.chg ξ p‖ ≤ ‖W.hm ξ p‖ + ‖W.hp ξ p‖ := norm_sub_le _ _
    _ ≤ (‖W.dat (B.star ξ.1) p‖ + ‖W.dat ξ.1 p‖) * (nm p : ℝ) ^ (W.ι i) := by rw [hm]; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hE (by positivity)

theorem Jsh_bd (hι : 0 ≤ W.ι i) (u : ℂ) (p : B.P) : ∀ cf : List (Ptc B), OnC W c i cf →
    ‖sh (W.J cf) u p‖ ≤ cf.length * (PoolNormSum ax i p * (nm p : ℝ) ^ (W.ι i - u.re)) := by
  intro cf
  induction cf with
  | nil => intro _; simp [sh, ArtinGaloisProofs.BiasLengthSymmetrySize.J_nil]
  | cons ξ l ih =>
    intro h
    have h1 := chg_bd hMo ax i (h ξ List.mem_cons_self) hι u p
    have h2 := ih fun η hη => h η (List.mem_cons_of_mem _ hη)
    show ‖W.J (ξ :: l) p * _‖ ≤ _
    rw [ArtinGaloisProofs.BiasLengthSymmetrySize.J_cons, add_mul, List.length_cons, Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    have : ‖W.J l p * (nm p : ℂ) ^ (-u)‖ ≤ l.length * (PoolNormSum ax i p * (nm p : ℝ) ^ (W.ι i - u.re)) := h2
    linarith

omit hMo ax in
theorem dat_le (π : B.Form) (p : B.P) : ‖W.dat π p‖ ≤ ‖B.dat π p‖ := by
  unfold TowerWithFamilies.dat off
  split_ifs <;> simp

omit hMo in
theorem exists_contourMajorant_le_rpow : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ p, PoolNormSum ax i p ≤ Cb * (nm p : ℝ) ^ (-c.ϑ) := by
  obtain ⟨Kb, hKb, -⟩ := ax.a4.b41
  set PF := (ArtinGaloisProofs.ConfigMeasureFubini.pool_finite ax i).toFinset
  refine ⟨PF.card * (2 * max Kb 0), by positivity, fun p => ?_⟩
  have hb : ∀ π ∈ PF, ‖W.dat (B.star π) p‖ + ‖W.dat π p‖ ≤ 2 * max Kb 0 * (nm p : ℝ) ^ (-c.ϑ) := by
    intro π hπ
    have hR : B.rank π ≤ c.R := ((ArtinGaloisProofs.ConfigMeasureFubini.pool_finite ax i).mem_toFinset.1 hπ).1
    have hR' : B.rank (B.star π) ≤ c.R := (ax.a4.star π).2.1.le.trans hR
    have h1 := (dat_le (W := W) π p).trans (hKb π hR p)
    have h2 := (dat_le (W := W) (B.star π) p).trans (hKb (B.star π) hR' p)
    have h3 : Kb * (nm p : ℝ) ^ (-c.ϑ) ≤ max Kb 0 * (nm p : ℝ) ^ (-c.ϑ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  calc PoolNormSum ax i p ≤ PF.card • (2 * max Kb 0 * (nm p : ℝ) ^ (-c.ϑ)) := Finset.sum_le_card_nsmul _ _ _ hb
    _ = _ := by rw [nsmul_eq_mul]; ring

theorem summable_contourMajorant_sq (hι : 0 < W.ι i) : Summable fun p => (PoolNormSum ax i p * (nm p : ℝ) ^ (-W.ι i)) ^ 2 := by
  set PF := (ArtinGaloisProofs.ConfigMeasureFubini.pool_finite ax i).toFinset
  have e : ∀ p, PoolNormSum ax i p * (nm p : ℝ) ^ (-W.ι i) =
      ∑ π ∈ PF, (‖sh (W.dat (B.star π)) (W.ι i : ℝ) p‖ + ‖sh (W.dat π) (W.ι i : ℝ) p‖) := by
    intro p
    rw [PoolNormSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [sh_norm hMo ax, sh_norm hMo ax, Complex.ofReal_re]
    ring
  have hs : ∀ π ∈ PF, Summable fun p => (‖sh (W.dat (B.star π)) (W.ι i : ℝ) p‖ + ‖sh (W.dat π) (W.ι i : ℝ) p‖) ^ 2 := by
    intro π hπ
    have hR : B.rank π ≤ c.R := ((ArtinGaloisProofs.ConfigMeasureFubini.pool_finite ax i).mem_toFinset.1 hπ).1
    have hR' : B.rank (B.star π) ≤ c.R := (ax.a4.star π).2.1.le.trans hR
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_)
      (((ax.a4.summ _ hR' _ hι).mul_left 2).add ((ax.a4.summ _ hR _ hι).mul_left 2))
    nlinarith [sq_nonneg (‖sh (W.dat (B.star π)) (W.ι i : ℝ) p‖ - ‖sh (W.dat π) (W.ι i : ℝ) p‖)]
  simp only [e]
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => sq_sum_le_card_mul_sum_sq)
    ((summable_sum hs).mul_left _)

end

end ArtinGaloisProofs.A6Aux
