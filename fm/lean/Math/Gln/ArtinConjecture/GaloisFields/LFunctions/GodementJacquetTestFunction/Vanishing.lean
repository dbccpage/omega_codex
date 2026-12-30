import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetTestFunction.Reduction
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetBox
variable {x : LF}

def uM (n : ℕ) (z : x.K) : Matrix (Fin n) (Fin n) x.K :=
  of fun a b => if a = b then 1 else if a.val = 0 ∧ b.val = 1 then z else 0

theorem uM_blockTriangular (n : ℕ) (z : x.K) : (uM n z).BlockTriangular id := by
  intro i j h
  simp only [id] at h
  simp only [uM, of_apply]
  rw [if_neg (fun e => by subst e; exact lt_irrefl _ h), if_neg (fun e => by
    have := Fin.lt_def.1 h; omega)]

theorem det_uM_ne_zero (n : ℕ) (z : x.K) : (uM n z).det ≠ 0 := by
  rw [det_of_isUpperTriangular (uM_blockTriangular n z)]
  simp [uM]

def uG (n : ℕ) (z : x.K) : x.G n := GeneralLinearGroup.mkOfDetNeZero (uM n z) (det_uM_ne_zero n z)

theorem testElementGL_val (n : ℕ) (z : x.K) : (uG n z).val = uM n z := rfl

theorem firstDiagonalGL_mul_uG (n : ℕ) (t : x.Kˣ) (z : x.K) : dgG n t * uG n z = uG n ((t : x.K) * z) * dgG n t := by
  ext i j
  simp only [Units.val_mul, testElementGL_val, dgG, diagonal_mul, mul_diagonal, uM, of_apply]
  by_cases e : i = j
  · subst e; simp
  · rw [if_neg e, if_neg e]
    by_cases h : i.val = 0 ∧ j.val = 1
    · rw [if_pos h, if_pos h, if_pos h.1, if_neg (by omega)]; ring
    · rw [if_neg h, if_neg h]; simp

theorem boxVanishing_holds : WhittakerDiagonalVanishing := by
  intro x n σ D Λ a m d h2 hm1 hΛ hJ hy k hk
  obtain ⟨y, hy, hψ⟩ := hy
  set r := ‖(D.ϖ : x.K)‖ with hrdef
  have hr : r = (SymplecticTransfer.qv x.v)⁻¹ := norm_ϖ D
  have hq : 1 < SymplecticTransfer.qv x.v := SymplecticTransfer.one_lt_residueCard₇ x.v
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr]; exact (inv_lt_one_of_one_lt₀ hq).le
  set t : x.Kˣ := D.ϖ ^ k with ht
  have htn : ‖(t : x.K)‖ = r ^ k := by rw [ht, Units.val_zpow_eq_zpow_val, norm_zpow]
  set z : x.K := ((t⁻¹ : x.Kˣ) : x.K) * y with hz
  have hzn : ‖z‖ ≤ r ^ (m : ℤ) := by
    rw [hz, norm_mul, Units.val_inv_eq_inv_val, norm_inv, htn, ← _root_.zpow_neg]
    calc r ^ (-k) * ‖y‖ ≤ r ^ (-k) * r ^ (d - 1) := mul_le_mul_of_nonneg_left hy (zpow_pos hr0 _).le
      _ = r ^ (d - 1 - k) := by rw [← zpow_add₀ hr0.ne']; ring_nf
      _ ≤ r ^ (m : ℤ) := zpow_le_zpow_right_of_le_one₀ hr0 hr1 (by omega)
  have hu : uG n z ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m := by
    refine (SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos (by omega)).2 fun i j => ?_
    simp only [testElementGL_val, uM, Matrix.sub_apply, of_apply, one_apply]
    rw [← hr, ← zpow_natCast]
    by_cases e : i = j
    · simp [e]; positivity
    · rw [if_neg e, if_neg e, sub_zero]
      split_ifs
      · exact hzn
      · simp; positivity
  have htz : (t : x.K) * z = y := by rw [hz, ← mul_assoc, Units.mul_inv, one_mul]
  have hsd : (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then (uG n y).val i j else 0) = y := by
    have e : ∀ i j : Fin n, (if i.val + 1 = j.val then (uG n y).val i j else 0) =
        if i = ⟨0, by omega⟩ then (if j = ⟨1, by omega⟩ then y else 0) else 0 := by
      intro i j
      simp only [testElementGL_val, uM, of_apply, Fin.ext_iff]
      by_cases h1 : i.val = 0 <;> by_cases h2 : j.val = 1 <;> simp [h1, h2] <;> omega
    simp [e]
  have hW := hΛ (uG n y) (by rw [testElementGL_val]; exact uM_blockTriangular n y) (fun i => by simp [testElementGL_val, uM])
    (σ.π (dgG n t) a)
  rw [hsd, ← Module.End.mul_apply, ← map_mul, ← htz, ← firstDiagonalGL_mul_uG, map_mul, Module.End.mul_apply, hJ _ hu, htz] at hW
  have h1 : ((D.ψ y : ℂ) - 1) * Λ (σ.π (dgG n t) a) = 0 := by linear_combination -hW
  have h2 : (D.ψ y : ℂ) - 1 ≠ 0 := fun h => hψ (Circle.ext (by simpa [sub_eq_zero] using h))
  exact (mul_eq_zero.1 h1).resolve_left h2

end ArtinGaloisProofs.GodementJacquetBox
