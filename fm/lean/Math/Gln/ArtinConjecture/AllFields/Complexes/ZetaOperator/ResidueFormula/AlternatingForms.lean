import Mathlib
noncomputable section
namespace ArtinAllFields.Zeta.ResidueFormula
open Function Matrix
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {r : ℕ}

theorem form_entry (F : V [⋀^Fin (r + 1)]→ₗ[R] R) {x : V} (h : F.curryLeft x = 0) (v) (i) (e : v i = x) : F v = 0 := by
  have : F (v ∘ Equiv.swap 0 i) = 0 := by
    rw [← Matrix.cons_head_tail (v ∘ _), ← AlternatingMap.curryLeft_apply_apply]; simp [vecHead, e, h]
  rwa [F.map_perm, smul_eq_zero_iff_eq] at this

variable (R r) in
def dual : (Fin (r + 1) → R) →ₗ[R] (Fin (r + 1) → R) [⋀^Fin r]→ₗ[R] R := detRowAlternating.curryLeft

theorem dual_apply (x : Fin (r + 1) → R) (v) : dual R r x v = det (of (vecCons x v)) := rfl

theorem dual_single (σ : Fin (r + 1)) (v) : dual R r (Pi.single σ 1) v = (-1) ^ σ.1 * det (of fun i j => v i (σ.succAbove j)) := by
  rw [dual_apply, det_succ_row_zero, Finset.sum_eq_single σ (fun _ _ h => by simp [h]) (by simp)]
  simp [submatrix]

def others (R : Type) [CommRing R] (σ : Fin (r + 1)) (i : Fin r) : Fin (r + 1) → R := Pi.single (σ.succAbove i) 1

theorem others_eq (σ : Fin (r + 1)) : (of fun i j => others R σ i (σ.succAbove j)) = 1 := by
  ext i j; simp [others, Pi.single_apply, one_apply, eq_comm]

theorem form_eq (σ : Fin (r + 2)) (F : (Fin (r + 2) → R) [⋀^Fin (r + 1)]→ₗ[R] R) (h : F.curryLeft (Pi.single σ 1) = 0) :
    F = ((-1) ^ σ.1 * F (others R σ)) • dual R _ (Pi.single σ 1) := by
  refine (Pi.basisFun R _).ext_alternating fun v hv => ?_
  simp only [Pi.basisFun_apply]
  by_cases k : ∃ i, v i = σ
  · obtain ⟨i, rfl⟩ := k
    rw [form_entry F h _ i rfl, AlternatingMap.smul_apply, 
      form_entry (dual R _ (Pi.single (v i) 1)) (AlternatingMap.curryLeft_same _ _) (fun i => Pi.single (v i) 1) i rfl, smul_zero]
  · choose w hw using fun i => Fin.exists_succAbove_eq (not_exists.1 k i)
    let π := Equiv.ofBijective w (Injective.bijective_of_finite fun i j e => hv (by rw [← hw, e, hw]))
    rw [show (fun i => Pi.single (v i) (1 : R)) = others R σ ∘ π from funext fun i => by simp [others, π, hw],
      AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    rw [AlternatingMap.smul_apply, dual_single, others_eq, det_one, smul_eq_mul, mul_one, mul_right_comm, ← mul_pow]; simp

theorem form_solve (σ : Fin (r + 2)) (L T : (Fin (r + 2) → R) [⋀^Fin (r + 1)]→ₗ[R] R) (e : Fin (r + 2) → R) (k J : R)
    (he : ∃ a ≠ σ, IsUnit (e a)) (hT : T.curryLeft (Pi.single σ 1) = 0) (h₁ : L.curryLeft e = k • T.curryLeft e)
    (h₂ : L.curryLeft (Pi.single σ 1) = J • T.curryLeft e) :
    L = ((-1) ^ σ.1 * T (others R σ)) • dual R _ (k • Pi.single σ 1 - J • e) := by
  have hT := form_eq σ T hT
  generalize (-1) ^ σ.1 * T (others R σ) = c at hT ⊢
  subst hT
  have same (x v) : dual R (r + 1) x (vecCons x v) = 0 := DFunLike.congr_fun (AlternatingMap.curryLeft_same detRowAlternating x) v
  have swap (v) : dual R (r + 1) e (vecCons (Pi.single σ 1) v) = -dual R _ (Pi.single σ 1) (vecCons e v) := by
    have := same (e + Pi.single σ 1) v
    simp only [_root_.map_add, AlternatingMap.add_apply, AlternatingMap.map_vecCons_add, same] at this
    linear_combination this
  obtain ⟨F, hF⟩ : ∃ F, F = L - c • dual R _ (k • Pi.single σ 1 - J • e) := ⟨_, rfl⟩
  have f1 : F.curryLeft (Pi.single σ 1) = 0 := AlternatingMap.ext fun v => by
    have := DFunLike.congr_fun h₂ v
    simp [hF, same, swap] at this ⊢; linear_combination this
  have f2 : F.curryLeft e = 0 := AlternatingMap.ext fun v => by
    have := DFunLike.congr_fun h₁ v
    simp [hF, same] at this ⊢; linear_combination this
  obtain ⟨b, hb⟩ : ∃ b : R, F = b • dual R _ (Pi.single σ 1) := ⟨_, form_eq σ F f1⟩
  obtain ⟨a, ha, he⟩ := he
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ha
  have := form_entry F f2 (update (others R σ) a e) a (by simp)
  have hd : det (of fun i j => update (others R σ) a e i (σ.succAbove j)) = e (σ.succAbove a) := by
    have := cramer_transpose_apply (1 : Matrix _ _ R) (e ∘ σ.succAbove) a
    rw [transpose_one, cramer_one, ← others_eq σ] at this
    refine Eq.trans (congrArg _ ?_) this.symm
    ext i j; by_cases h : i = a <;> simp [h]
  rw [hb, AlternatingMap.smul_apply, dual_single, hd, smul_eq_mul, ((isUnit_neg_one.pow _).mul he).mul_left_eq_zero] at this
  rw [← sub_eq_zero, ← hF, hb, this, zero_smul]

end ArtinAllFields.Zeta.ResidueFormula
