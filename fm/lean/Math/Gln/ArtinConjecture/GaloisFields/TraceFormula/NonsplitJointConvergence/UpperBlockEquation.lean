import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitJointConvergence.Vanishing
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalJointIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

open ArtinGaloisProofs.InertUnramifiedVector (det_deltaUnitriangular)
variable {n r j : ℕ}

theorem pU_apply_eq_zero_of_lt {l : ℕ} (U : Tri l → Q.y.K) (i c : Fin l) (h : c < i) : Q.unipotentQuotientRepresentative U i c = 0 := by
  simp only [QL.unipotentQuotientRepresentative, Matrix.of_apply]
  rw [if_neg (fun e => by subst e; exact lt_irrefl _ h), dif_neg (fun e => lt_asymm e h)]

theorem ul_upperLeftEmbed_apply_eq_zero_of_lt {l : ℕ} (hl : l ≤ r) (U : Tri l → Q.y.K) (i c : Fin n) (h : c.val < i.val) :
    Q.ul n (Q.upperLeftEmbed l r (Q.unipotentQuotientRepresentative U)) i c = 0 := by
  have hne : i ≠ c := fun e => by subst e; omega
  by_cases hi : i.val < r ∧ c.val < r
  · rw [ul_entry_upper_left Q _ i c hi.1 hi.2]; simp only [QL.upperLeftEmbed, Matrix.of_apply]
    by_cases hl' : i.val < l ∧ c.val < l
    · rw [dif_pos hl']; exact pU_apply_eq_zero_of_lt Q U _ _ (by simp only [Fin.lt_def]; omega)
    · rw [dif_neg hl', if_neg (fun e => by have := congrArg Fin.val e; simp only [Fin.val_mk] at this; omega)]
  · simp only [QL.ul, Matrix.of_apply]; rw [dif_neg hi, if_neg hne]

theorem ul_upperLeftEmbed_diag_eq_one {l : ℕ} (U : Tri l → Q.y.K) (i : Fin n) : Q.ul n (Q.upperLeftEmbed l r (Q.unipotentQuotientRepresentative U)) i i = 1 := by
  simp only [QL.ul, QL.upperLeftEmbed, Matrix.of_apply]
  split_ifs <;> simp [QL.unipotentQuotientRepresentative]

theorem det_ul_upperLeftEmbed_eq_one {l : ℕ} (hl : l ≤ r) (U : Tri l → Q.y.K) : (Q.ul n (Q.upperLeftEmbed l r (Q.unipotentQuotientRepresentative U))).det = 1 := by
  rw [Matrix.det_of_upperTriangular (fun i c (h : c < i) => ul_upperLeftEmbed_apply_eq_zero_of_lt Q hl U i c h)]
  simp [ul_upperLeftEmbed_diag_eq_one]

theorem pU_add_barM_pU_eq_two_smul {l : ℕ} (U : Tri l → Q.y.K) : Q.unipotentQuotientRepresentative U + Q.entrywiseConjugate (Q.unipotentQuotientRepresentative U) = (2 : Q.x.K) • (1 : Matrix (Fin l) (Fin l) Q.x.K) := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.unipotentQuotientRepresentative, QL.entrywiseConjugate, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases h : i = c
  · simp only [if_pos h, map_one]; norm_num
  · simp only [if_neg h, mul_zero]
    split_ifs
    · rw [map_mul, sig_d, sig_e]; ring
    · rw [map_zero, add_zero]

theorem block_eq (hr : r ≤ n) (h2r : 2 * r ≤ n) (hrj : r ≤ j) (hjn : j < n) (hl : n < j + r)
    (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) (U : Tri (j + r - n + 1) → Q.y.K) (S : Matrix (Fin n) (Fin n) Q.x.K)
    (hS : (Q.stabiliserQuotientSection n r j X yd yk z * Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U))) * S =
       Q.sX n r (Q.eJ n r j) * Q.entrywiseConjugate (Q.stabiliserQuotientSection n r j X yd yk z * Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U)))) :
    Q.unipotentQuotientRepresentative U * S.submatrix (Fin.castLE (by omega : j + r - n + 1 ≤ n)) (Fin.castLE (by omega : j + r - n + 1 ≤ n)) =
      Q.entrywiseConjugate (Q.unipotentQuotientRepresentative U) := by
  have hl1n : j + r - n + 1 ≤ n := by omega
  have hP : ∀ b c : Fin r, j + r - n + 1 ≤ b.val → c.val < j + r - n + 1 →
      Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U) b c = 0 := by
    intro b c hb hc
    simp only [QL.upperLeftEmbed, Matrix.of_apply]
    rw [dif_neg (by omega), if_neg (fun e => by subst e; omega)]
  have hP' : ∀ b c : Fin r, b.val < j + r - n + 1 → j + r - n + 1 ≤ c.val →
      Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U) b c = 0 := by
    intro b c hb hc
    simp only [QL.upperLeftEmbed, Matrix.of_apply]
    rw [dif_neg (by omega), if_neg (fun e => by subst e; omega)]
  have hv := vanish Q hr h2r hrj hl X yd yk z _ hP S hS
  have hE : ∀ i c : Fin (j + r - n + 1), (Q.stabiliserQuotientSection n r j X yd yk z * Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U)))
      (Fin.castLE hl1n i) (Fin.castLE hl1n c) = Q.unipotentQuotientRepresentative U i c := by
    intro i c
    rw [hM_top Q hrj X yd yk z _ _ _ (by simp only [Fin.coe_castLE]; omega) (by simp only [Fin.coe_castLE]; omega),
      ul_entry_upper_left Q _ _ _ (by simp only [Fin.coe_castLE]; omega) (by simp only [Fin.coe_castLE]; omega)]
    simp only [QL.upperLeftEmbed, Matrix.of_apply, Fin.coe_castLE, Fin.val_mk]
    rw [dif_pos ⟨i.isLt, c.isLt⟩]
  refine Matrix.ext fun i c => ?_
  have e := congrFun (congrFun hS (Fin.castLE hl1n i)) (Fin.castLE hl1n c)
  rw [Matrix.mul_apply, Matrix.mul_apply] at e
  have eR : ∑ b, Q.sX n r (Q.eJ n r j) (Fin.castLE hl1n i) b * Q.entrywiseConjugate (Q.stabiliserQuotientSection n r j X yd yk z * Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U))) b (Fin.castLE hl1n c) =
      Q.σ (Q.unipotentQuotientRepresentative U i c) := by
    rw [Finset.sum_eq_single (Fin.castLE hl1n i)]
    · rw [sX_apply_eq_ite_of_row_lt₂ Q _ (Fin.castLE hl1n i) (Fin.castLE hl1n i) (by simp only [Fin.coe_castLE]; omega), if_pos rfl,
        one_mul]
      simp only [QL.entrywiseConjugate, Matrix.map_apply]; rw [hE]
    · intro b _ hb
      rw [sX_apply_eq_ite_of_row_lt₂ Q _ (Fin.castLE hl1n i) b (by simp only [Fin.coe_castLE]; omega), if_neg (Ne.symm hb), zero_mul]
    · simp
  have eL : ∑ b, (Q.stabiliserQuotientSection n r j X yd yk z * Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U))) (Fin.castLE hl1n i) b * S b (Fin.castLE hl1n c) =
      ∑ b : Fin (j + r - n + 1), Q.unipotentQuotientRepresentative U i b * S (Fin.castLE hl1n b) (Fin.castLE hl1n c) := by
    rw [sum_cast hl1n]
    · exact Finset.sum_congr rfl (fun b _ => by rw [hE])
    · intro b hb
      by_cases hbj : j + 1 ≤ b.val
      · rw [hv (Fin.castLE hl1n c) (by simp only [Fin.coe_castLE]; omega) b hbj, mul_zero]
      · rw [hM_top Q hrj X yd yk z _ (Fin.castLE hl1n i) b (by simp only [Fin.coe_castLE]; omega) (by omega)]
        by_cases hbr : b.val < r
        · rw [ul_entry_upper_left Q _ (Fin.castLE hl1n i) b (by simp only [Fin.coe_castLE]; omega) hbr,
            hP' ⟨(Fin.castLE hl1n i).val, by simp only [Fin.coe_castLE]; omega⟩ ⟨b.val, hbr⟩
            (by simp only [Fin.val_mk, Fin.coe_castLE]; omega) (by simp only [Fin.val_mk]; omega), zero_mul]
        · rw [ul_entry_of_le_col Q _ (Fin.castLE hl1n i) b (by omega),
            if_neg (fun e => by subst e; simp only [Fin.coe_castLE] at hb; omega), zero_mul]
  rw [eL, eR] at e
  rw [Matrix.mul_apply]; simp only [Matrix.submatrix_apply, QL.entrywiseConjugate, Matrix.map_apply]; exact e

end ArtinGaloisProofs.InertOrbitalJointIntegrability
