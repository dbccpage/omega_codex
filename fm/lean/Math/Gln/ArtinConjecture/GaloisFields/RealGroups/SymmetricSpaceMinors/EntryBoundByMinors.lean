import Gln.ArtinConjecture.GaloisFields.RealGroups.SymmetricSpaceMinors.JacobiComplementaryMinor
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.SymmetricSpaceMinors.QuadraticConjugation
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ka3

variable {N : ℕ}

theorem dMin_eq (p : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) (hj : j ≤ N) :
    ArtinGalois.KA.dMin p j hj = pm p (fun k : Fin N => j ≤ k.val) := by
  unfold ArtinGalois.KA.dMin pm
  exact det_sub_congr p (fun a : Fin (N - j) => (⟨j + a.val, by omega⟩ : Fin N)) _
    ⟨fun a => ⟨⟨j + a.val, by omega⟩, by simp⟩, fun k => ⟨k.1.val - j, by have := k.1.isLt; omega⟩,
      fun a => by ext; simp, fun k => by ext; simp; have := k.2; omega⟩ (fun _ => rfl)

theorem principalMinor_single (p : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    pm p (fun k : Fin N => k.val = i.val) = p i i := by
  unfold pm
  refine (det_sub_congr p _ (fun _ : Unit => i)
    ⟨fun _ => (), fun _ => ⟨i, rfl⟩, fun k => Subtype.ext (Fin.ext k.2.symm), fun _ => rfl⟩
      (fun k => Fin.ext k.2.symm)).trans ?_
  rw [det_unique]
  rfl

theorem re_mul_of_pos {z w : ℂ} (hz : 0 < z) : (z * w).re = z.re * w.re := by
  rw [Complex.mul_re, ← (Complex.pos_iff.1 hz).2]; simp

theorem pm_empty_eq_one (p : Matrix (Fin N) (Fin N) ℂ) : pm p (fun k : Fin N => N ≤ k.val) = 1 := by
  unfold pm
  have : IsEmpty {k : Fin N // N ≤ k.val} := ⟨fun k => by have := k.1.isLt; have := k.2; omega⟩
  exact det_isEmpty

theorem prod_sub_le {s : Finset (Fin N)} (f : Fin N → ℝ) (hf : ∀ j, 1 ≤ f j) :
    ∏ j ∈ s, f j ≤ ∏ j, f j := by
  rw [← Finset.prod_sdiff (Finset.subset_univ s)]
  have h0 : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg (fun j _ => by linarith [hf j])
  have h1 : 1 ≤ ∏ j ∈ Finset.univ \ s, f j := by
    calc (1:ℝ) = ∏ _j ∈ Finset.univ \ s, (1:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun j _ => hf j)
  nlinarith

variable (p : Matrix (Fin N) (Fin N) ℂ) (hp : p.PosDef) (hq : p * p.map (starRingEnd ℂ) = 1)
  (hd : p.det = 1)
include hp hq hd

theorem diag_le (i : Fin N) : (p i i).re ≤
    (pm p (fun k : Fin N => i.val ≤ k.val)).re * (pm p (fun k : Fin N => i.val + 1 ≤ k.val)).re := by
  have h1 := principalMinor_single p i
  have h2 := pm_compl_eq_of_det_eq_one (fun k : Fin N => k.val = i.val) p hp hq hd
  have h3 : pm p (fun k : Fin N => ¬ k.val = i.val) =
      pm p (fun k : Fin N => k.val < i.val ∨ i.val + 1 ≤ k.val) :=
    principalMinor_congr p _ _ (fun k => by omega)
  have h4 := fischer_inequality_disjoint (fun k : Fin N => k.val < i.val) (fun k : Fin N => i.val + 1 ≤ k.val)
    (fun k h h' => by omega) p hp
  have h5 : pm p (fun k : Fin N => k.val < i.val) = pm p (fun k : Fin N => i.val ≤ k.val) := by
    rw [principalMinor_congr p (fun k : Fin N => k.val < i.val) (fun k => ¬ (i.val ≤ k.val)) (fun k => by omega)]
    exact pm_compl_eq_of_det_eq_one _ p hp hq hd
  rw [← h3, h2, h1, h5] at h4
  have := (Complex.le_def.1 h4).1
  rwa [re_mul_of_pos (pm_pos_of_posDef _ p hp)] at this

theorem principalMinor_univ_eq_one : pm p (fun k : Fin N => 0 ≤ k.val) = 1 := by
  rw [principalMinor_congr p _ (fun _ => True) (fun k => by simp)]
  unfold pm
  refine (det_sub_congr p _ (fun i : Fin N => i)
    (Equiv.subtypeUnivEquiv (fun _ => trivial)) (fun _ => rfl)).trans ?_
  exact hd


theorem one_le_f (j : ℕ) : 1 ≤ (pm p (fun k : Fin N => j ≤ k.val)).re := one_le_re_principalMinor _ p hp hq hd

def PrincipalMinorProduct : ℝ := ∏ j : Fin N, (pm p (fun k : Fin N => j.val ≤ k.val)).re


theorem diag_le_D (i : Fin N) : (p i i).re ≤ PrincipalMinorProduct p := by
  have hdl := diag_le p hp hq hd i
  have hf : ∀ j : Fin N, 1 ≤ (pm p (fun k : Fin N => j.val ≤ k.val)).re := fun j => one_le_f p hp hq hd _
  unfold PrincipalMinorProduct
  by_cases hi : i.val + 1 < N
  · have hne : i ≠ ⟨i.val + 1, hi⟩ := by rw [Ne, Fin.ext_iff]; simp
    have := prod_sub_le (s := {i, ⟨i.val + 1, hi⟩})
      (fun j : Fin N => (pm p (fun k : Fin N => j.val ≤ k.val)).re) hf
    rw [Finset.prod_pair hne] at this
    exact hdl.trans this
  · have htop : pm p (fun k : Fin N => i.val + 1 ≤ k.val) = 1 := by
      rw [principalMinor_congr p _ (fun k : Fin N => N ≤ k.val) (fun k => by have := k.isLt; omega)]
      exact pm_empty_eq_one p
    rw [htop, Complex.one_re, mul_one] at hdl
    have := prod_sub_le (s := {i}) (fun j : Fin N => (pm p (fun k : Fin N => j.val ≤ k.val)).re) hf
    rw [Finset.prod_singleton] at this
    exact hdl.trans this

theorem one_le_D : 1 ≤ PrincipalMinorProduct p := by
  unfold PrincipalMinorProduct
  calc (1:ℝ) = ∏ _j : Fin N, (1:ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun j _ => one_le_f p hp hq hd _)

theorem entry_le (i k : Fin N) : ‖p i k‖ ≤ PrincipalMinorProduct p := by
  have hi := diag_le_D p hp hq hd i
  have hk := diag_le_D p hp hq hd k
  have hpi := Complex.pos_iff.1 (hp.diag_pos (i := i))
  have hpk := Complex.pos_iff.1 (hp.diag_pos (i := k))
  have hD := one_le_D p hp hq hd
  by_cases hik : i = k
  · subst hik
    have : ‖p i i‖ = (p i i).re := by
      rw [← Complex.re_eq_norm.mpr]; exact Complex.le_def.2 ⟨by simpa using hpi.1.le, by simpa using hpi.2⟩
    rw [this]; exact hi
  · have hs := (hp.posSemidef.submatrix ![i, k]).det_nonneg
    rw [det_fin_two] at hs
    simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
    have hki : p k i = starRingEnd ℂ (p i k) := (hp.1.apply k i).symm.trans (by simp) 
    rw [hki, Complex.mul_conj] at hs
    have hre := (Complex.le_def.1 hs).1
    simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, ← hpi.2, ← hpk.2, Complex.ofReal_re,
      mul_zero, sub_zero] at hre
    have hn : ‖p i k‖ ^ 2 = Complex.normSq (p i k) := (Complex.sq_norm _)
    have h0 : 0 ≤ ‖p i k‖ := norm_nonneg _
    nlinarith [hpi.1, hpk.1]

end ArtinGaloisProofs.ka3
