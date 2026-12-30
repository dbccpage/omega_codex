import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionIntegrabilityPositive.Corner
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.CoreIntegrabilityPositiveCase
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL ArtinGaloisProofs.CoreIntegrability
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

section Bds
variable (S : Set (Q.SectionCoordinates n r j × (Fin r → Q.x.K)))
  (hH : ∀ a b, Bd S (fun q => TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 a b))
include hH

theorem bounded_sectionLowerRightCornerCodim (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) (hjn : j < n) (d d' : Fin (n - j)) :
    Bd S (fun q => SectionLowerRightCornerCodim Q n r j q.1.1 q.1.2.1 q.1.2.2.1 (by omega) d d') := by
  refine Bd_congr (fun q _ => by
    rw [Cc_eq1 Q q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 h2 hrj hL hjn, Matrix.smul_apply, smul_eq_mul]) ?_
  refine Bd_cont (fun A : Matrix (Fin (n - j)) (Fin (n - j)) Q.x.K => 2 * Q.δv * ((2 * Q.δv) ^ (n - j))⁻¹ * A.adjugate d d')
    (continuous_const.mul ((continuous_id.matrix_adjugate).matrix_elem d d')) _ (fun a c => ?_)
  exact hH _ _

theorem bounded_U0_lower_row_of_lt_add (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) (hjn : j < n) (d : Fin (n - j)) (k : Fin n) :
    Bd S (fun q => U0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 ⟨j + d.val, by have := d.isLt; omega⟩ k) := by
  by_cases hk : k.val < j
  · exact Bd_congr (fun q _ => U_zero Q _ _ _ _ k (by simp only; omega) (by simp only; omega)
      (Or.inr (by simp only; omega))) Bd_zero
  · have ek : k = ⟨j + (k.val - j), by have := k.isLt; omega⟩ := Fin.ext (by simp only; omega)
    refine Bd_congr (fun q _ => by rw [ek]) ?_
    exact bounded_sectionLowerRightCornerCodim Q S hH h2 hrj hL hjn d ⟨k.val - j, by have := k.isLt; omega⟩

theorem bounded_NN_upper_right (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) (hjn : j < n) (i : Fin n) (hi : i.val < r)
    (d0 : Fin (n - j)) : Bd S (fun q => NN Q n r j q.1.2.2.2 q.2 i ⟨j + d0.val, by have := d0.isLt; omega⟩) := by
  have h0 : (2 * Q.δv) ≠ 0 := mul_ne_zero two_ne_zero (delta_ne_zero₂ Q)
  have hw : ∀ c' : Fin (n - j), Bd S (fun q => ∑ d : Fin (n - j), NN Q n r j q.1.2.2.2 q.2 i
      ⟨j + d.val, by have := d.isLt; omega⟩ * PointCornerBlockCodim Q n r j (TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) (by omega) (by omega) d c') := by
    intro c'
    have e : ∀ q : Q.SectionCoordinates n r j × (Fin r → Q.x.K), (∑ d : Fin (n - j), NN Q n r j q.1.2.2.2 q.2 i
        ⟨j + d.val, by have := d.isLt; omega⟩ * PointCornerBlockCodim Q n r j (TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) (by omega) (by omega) d c') =
        Q.σ (NN Q n r j q.1.2.2.2 q.2 i ⟨j + c'.val - (n - r), by have := c'.isLt; omega⟩) -
        ∑ k : Fin n, (if k.val < j then NN Q n r j q.1.2.2.2 q.2 i k *
          TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 k ⟨j + c'.val - (n - r), by have := c'.isLt; omega⟩ else 0) := by
      intro q
      have e1 := rowEq1 Q q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 h2 hrj hL i ⟨j + c'.val - (n - r), by have := c'.isLt; omega⟩
      rw [Finset.sum_congr rfl (fun k _ => by rw [h_top Q _ _ _ _ _ hrj i k hi]), h_top Q _ _ _ _ _ hrj i _ hi,
        dif_neg (by omega), add_zero, sumSplit (t := j) (by omega)] at e1
      rw [← e1]; simp only [PointCornerBlockCodim]; ring
    refine Bd_congr (fun q _ => e q) (Bd_sub ?_ (Bd_sum _ _ fun k _ => ?_))
    · exact Bd_congr (fun q _ => by rw [NN_apply_of_col_lt Q _ _ hrj i _ (by simp only; have := c'.isLt; omega)]) (Bd_const _)
    · by_cases hk : k.val < j
      · exact Bd_congr (fun q _ => by rw [if_pos hk, NN_apply_of_col_lt Q _ _ hrj i k hk]) (Bd_mul (Bd_const _) (hH _ _))
      · exact Bd_congr (fun q _ => by rw [if_neg hk]) Bd_zero
  have key : ∀ q : Q.SectionCoordinates n r j × (Fin r → Q.x.K),
      NN Q n r j q.1.2.2.2 q.2 i ⟨j + d0.val, by have := d0.isLt; omega⟩ = (2 * Q.δv)⁻¹ *
        ∑ c' : Fin (n - j), (∑ d : Fin (n - j), NN Q n r j q.1.2.2.2 q.2 i ⟨j + d.val, by have := d.isLt; omega⟩ *
          PointCornerBlockCodim Q n r j (TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) (by omega) (by omega) d c') *
            SectionLowerRightCornerCodim Q n r j q.1.1 q.1.2.1 q.1.2.2.1 (by omega) c' d0 := by
    intro q
    have hc3 := HL1_mul_Cc1 Q q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 h2 hrj hL hjn
    have e1 := congrFun (show Matrix.vecMul (Matrix.vecMul (fun d : Fin (n - j) => NN Q n r j q.1.2.2.2 q.2 i
        ⟨j + d.val, by have := d.isLt; omega⟩) (PointCornerBlockCodim Q n r j (TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) (by omega) (by omega)))
        (SectionLowerRightCornerCodim Q n r j q.1.1 q.1.2.1 q.1.2.2.1 (by omega)) = (2 * Q.δv) • (fun d : Fin (n - j) => NN Q n r j q.1.2.2.2 q.2 i
        ⟨j + d.val, by have := d.isLt; omega⟩) by
      rw [Matrix.vecMul_vecMul, hc3, Matrix.vecMul_smul, Matrix.vecMul_one]) d0
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at e1
    rw [e1, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  refine Bd_congr (fun q _ => key q) (Bd_mul (Bd_const _) (Bd_sum _ _ fun c' _ => Bd_mul (hw c') ?_))
  exact bounded_sectionLowerRightCornerCodim Q S hH h2 hrj hL hjn c' d0

theorem bounded_NN_apply (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) (hjn : j < n) (i c : Fin n) :
    Bd S (fun q => NN Q n r j q.1.2.2.2 q.2 i c) := by
  by_cases hi : r ≤ i.val
  · exact Bd_congr (fun q _ => N_low Q _ _ hrj i c hi) (Bd_const _)
  by_cases hc : c.val < j
  · exact Bd_congr (fun q _ => NN_apply_of_col_lt Q _ _ hrj i c hc) (Bd_const _)
  have ec : c = ⟨j + (c.val - j), by have := c.isLt; omega⟩ := Fin.ext (by simp only; omega)
  refine Bd_congr (fun q _ => by rw [ec]) ?_
  exact bounded_NN_upper_right Q S hH h2 hrj hL hjn i (by omega) ⟨c.val - j, by have := c.isLt; omega⟩

theorem bounded_H0_apply (h2 : 2 * r < n) (hrj : r < j) (hL : n < j + r) (hjn : j < n) (i c : Fin n) :
    Bd S (fun q => H0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 i c) := by
  have e : ∀ q : Q.SectionCoordinates n r j × (Fin r → Q.x.K), H0 Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 i c =
      ∑ k, (∑ l, NN Q n r j q.1.2.2.2 q.2 i l * TriangularityOrbitPoint Q n r j q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 l k) *
        Q.σ ((1 : Matrix (Fin n) (Fin n) Q.x.K) k c - (NN Q n r j q.1.2.2.2 q.2 k c - (1 : Matrix (Fin n) (Fin n) Q.x.K) k c)) := by
    intro q; simp only [H0, Matrix.mul_apply]; rfl
  refine Bd_congr (fun q _ => e q) ?_
  refine Bd_sum _ _ fun k _ => Bd_mul (Bd_sum _ _ fun l _ => Bd_mul (bounded_NN_apply Q S hH h2 hrj hL hjn i l) (hH l k)) ?_
  exact Bd_map Q.σ Q.cont (Bd_sub (Bd_const _) (Bd_sub (bounded_NN_apply Q S hH h2 hrj hL hjn k c) (Bd_const _)))
end Bds
end ArtinGaloisProofs.CoreIntegrabilityPositiveCase
