import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncatedMean.GaussianDifferences
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.MeanCutContour
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

variable {B : Base} (W : TowerWithFamilies B) {m : ℕ} (π : Fin m → B.Form)

def wtG (x : Fin m → ℂ) (ep : Fin m → ℂ → ℂ) (u : Fin m → ℂ) : ℂ :=
  g0 x u * EqualIndexDifferenceProduct π u * (∏ a, ep a (u a))⁻¹ * Apm 1 (∑ a, sh (W.dat (π a)) (u a))

def Psi (x : Fin m → ℂ) (ep : Fin m → ℂ → ℂ) (e : ℂ) (μ : B.P →₀ ℕ) (u : Fin m → ℂ) : ℂ :=
  wtG W π x ep u * (e * mono (∑ a, sh (W.dat (π a)) (u a)) μ)

theorem differentiable_sum_shift_apply (p : B.P) (hp : (nm p : ℂ) ≠ 0) :
    Differentiable ℂ fun u : Fin m → ℂ => (∑ a, sh (W.dat (π a)) (u a)) p := by
  simp only [Finset.sum_apply, sh]
  exact Differentiable.fun_sum fun a _ =>
    ((differentiable_apply a).neg.const_cpow (Or.inl hp)).const_mul _

theorem mono_diff (hnm : ∀ p : B.P, 1 ≤ nm p) (μ : B.P →₀ ℕ) :
    Differentiable ℂ fun u : Fin m → ℂ => mono (∑ a, sh (W.dat (π a)) (u a)) μ := by
  unfold mono Finsupp.prod
  refine fprod_diff _ (fun p u => (∑ a, sh (W.dat (π a)) (u a)) p ^ μ p) fun p _ => ?_
  have hp : (nm p : ℂ) ≠ 0 := by have := hnm p; exact_mod_cast (show nm p ≠ 0 by omega)
  exact (differentiable_sum_shift_apply W π p hp).pow _

theorem norm_sum_shift_apply_le (hnm : ∀ p : B.P, 1 ≤ nm p) (p : B.P) (u : Fin m → ℂ) (hu : ∀ a, 0 ≤ (u a).re) :
    ‖(∑ a, sh (W.dat (π a)) (u a)) p‖ ≤ ∑ a, ‖B.dat (π a) p‖ := by
  rw [Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have h1 : (1 : ℝ) ≤ nm p := by exact_mod_cast hnm p
  unfold sh
  rw [norm_mul, norm_natCast_cpow_of_pos (by have := hnm p; omega), neg_re]
  have h2 : (nm p : ℝ) ^ (-(u a).re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [hu a])
  calc ‖W.dat (π a) p‖ * (nm p : ℝ) ^ (-(u a).re) ≤ ‖W.dat (π a) p‖ * 1 :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact dat_le W (π a) p

theorem mono_le (hnm : ∀ p : B.P, 1 ≤ nm p) (μ : B.P →₀ ℕ) (u : Fin m → ℂ) (hu : ∀ a, 0 ≤ (u a).re) :
    ‖mono (∑ a, sh (W.dat (π a)) (u a)) μ‖ ≤ ∏ p ∈ μ.support, (∑ a, ‖B.dat (π a) p‖) ^ μ p := by
  unfold mono Finsupp.prod
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_shift_apply_le W π hnm p u hu) _

theorem differentiableOn_inv_prod (ep : Fin m → ℂ → ℂ) (hep : ∀ a, Differentiable ℂ (ep a)) (S : Set (Fin m → ℂ))
    (hne : ∀ u ∈ S, ∀ a, ep a (u a) ≠ 0) :
    DifferentiableOn ℂ (fun u : Fin m → ℂ => (∏ a, ep a (u a))⁻¹) S := by
  refine DifferentiableOn.inv ?_ fun u hu => Finset.prod_ne_zero_iff.2 fun a _ => hne u hu a
  exact (fprod_diff _ (fun a u => ep a (u a)) fun a _ => (hep a).comp (differentiable_apply a)).differentiableOn

theorem norm_inv_prod_le_prod_inv (ep : Fin m → ℂ → ℂ) (c₀ : Fin m → ℝ) (hc₀ : ∀ a, 0 < c₀ a) (u : Fin m → ℂ)
    (hl : ∀ a, c₀ a ≤ ‖ep a (u a)‖) : ‖(∏ a, ep a (u a))⁻¹‖ ≤ ∏ a, (c₀ a)⁻¹ := by
  rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
  exact Finset.prod_le_prod₀ (fun a _ => inv_nonneg.2 (norm_nonneg _)) fun a _ =>
    inv_anti₀ (hc₀ a) (hl a)

variable {W π}

theorem psi_diff {θ Kd : ℝ} (hC : Cv W π θ Kd) (x : Fin m → ℂ) (ep : Fin m → ℂ → ℂ)
    (hep : ∀ a, Differentiable ℂ (ep a)) (S : Set (Fin m → ℂ)) (hS : S ⊆ {u | ∀ a, 1 - θ / 2 < (u a).re})
    (hne : ∀ u ∈ S, ∀ a, ep a (u a) ≠ 0) (e : ℂ) (μ : B.P →₀ ℕ) :
    DifferentiableOn ℂ (Psi W π x ep e μ) S := by
  unfold Psi wtG
  refine DifferentiableOn.mul ?_ ((mono_diff W π hC.nm1 μ).const_mul e).differentiableOn
  refine DifferentiableOn.mul (DifferentiableOn.mul (differentiable_gaussian_mul_differenceProduct x π).differentiableOn (differentiableOn_inv_prod ep hep S hne))
    ((differentiableOn_asaiProduct_sum_shift hC).mono hS)

theorem psi_le {θ Kd : ℝ} (hC : Cv W π θ Kd) (x : Fin m → ℂ) (ep : Fin m → ℂ → ℂ) {κ : ℝ} (hκ : 0 ≤ κ)
    (c₀ : Fin m → ℝ) (hc₀ : ∀ a, 0 < c₀ a) (e : ℂ) (μ : B.P →₀ ℕ) :
    ∃ A : ℝ, ∀ u : Fin m → ℂ, (∀ a, 1 - θ / 2 ≤ (u a).re ∧ 0 ≤ (u a).re ∧ (u a).re ≤ κ) →
      (∀ a, c₀ a ≤ ‖ep a (u a)‖) → ‖Psi W π x ep e μ u‖ ≤ A * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ) := by
  obtain ⟨A, hA0, hA⟩ := norm_gaussian_mul_differenceProduct_le x π hκ
  set Ap := Real.exp (m * ∑' p : B.P, Kd * (nm p : ℝ) ^ (-(1 + θ / 2)) +
        m * m * (∑' p : B.P, Kd ^ 2 * (nm p : ℝ) ^ (-(1 + θ / 2))) / 2)
  set Mo := ∏ p ∈ μ.support, (∑ a, ‖B.dat (π a) p‖) ^ μ p
  set E := ∏ a, (c₀ a)⁻¹
  have hE : 0 ≤ E := Finset.prod_nonneg fun a _ => inv_nonneg.2 (hc₀ a).le
  refine ⟨A * E * Ap * (‖e‖ * Mo), fun u hu hl => ?_⟩
  have hre : ∀ a, |(u a).re| ≤ κ := fun a => abs_le.2 ⟨by linarith [(hu a).2.1], (hu a).2.2⟩
  have h1 := hA u hre
  have h2 := norm_inv_prod_le_prod_inv ep c₀ hc₀ u hl
  have h3 := norm_asaiProduct_sum_shift_le_exp hC u fun a => (hu a).1
  have h4 := mono_le W π hC.nm1 μ u fun a => (hu a).2.1
  have hP : 0 ≤ ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ) := Finset.prod_nonneg fun a _ => by positivity
  unfold Psi wtG
  rw [norm_mul (g0 x u * EqualIndexDifferenceProduct π u * _ * _), norm_mul (g0 x u * EqualIndexDifferenceProduct π u * _), norm_mul (g0 x u * EqualIndexDifferenceProduct π u),
    norm_mul e]
  calc ‖g0 x u * EqualIndexDifferenceProduct π u‖ * ‖(∏ a, ep a (u a))⁻¹‖ * ‖Apm 1 (∑ a, sh (W.dat (π a)) (u a))‖ *
        (‖e‖ * ‖mono (∑ a, sh (W.dat (π a)) (u a)) μ‖)
      ≤ (A * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ)) * E * Ap * (‖e‖ * Mo) := by
        gcongr
    _ = _ := by ring

end ArtinGaloisProofs.MeanCutContour
