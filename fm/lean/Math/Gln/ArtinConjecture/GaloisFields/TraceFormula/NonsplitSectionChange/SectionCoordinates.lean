import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.PointShape
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

def Psi (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : Q.SectionCoordinates n r (j - 1) :=
  (fun p => if h : r + p.1.val < n ∧ p.2.val < n then im Q (V0 Q x q ⟨r + p.1.val, h.1⟩ ⟨p.2.val, h.2⟩) else 0,
   fun p => im Q (V0 Q x q ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩),
   fun p => V0 Q x q ⟨r + p.1.1.val, by omega⟩ ⟨r + p.1.2.val, by omega⟩,
   z0 Q q)

theorem changedPoint_apply_mk (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) (i c : Fin n) (a b : ℕ) (ha : a < n) (hb : b < n)
    (h1 : a = i.val) (h2 : b = c.val) : V0 Q x q ⟨a, ha⟩ ⟨b, hb⟩ = V0 Q x q i c := by
  subst h1 h2; rfl

theorem delta_mul_embedding_im_of_re_eq_zero {z : Q.x.K} (h : re Q z = 0) : Q.δv * Q.e.f (im Q z) = z := by
  have := re_im Q z; rw [h, map_zero, zero_add] at this; exact this

theorem changedPoint_apply_pred_row_eq_zero (h2r : 2 * r < n) (hrj : r < j) (hjn : j + r ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K))
    (i c : Fin n) (hi : i.val + 1 = j) (hc : c.val < r) : V0 Q x q i c = 0 := by
  rw [changedPoint_apply_lowerLeft Q h2r hrj (by omega) x q i c (by omega) (by omega) hc]
  have e1 : L1 Q q.1 i ⟨j - 1, by omega⟩ = 1 := by
    have : i = ⟨j - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [← this, L1_diag]
  have e2 : qq Q x q i ⟨n - r + c.val, by omega⟩ = q.1.1 (⟨i.val - r, by omega⟩, ⟨c.val, hc⟩) - im Q (x ⟨c.val, hc⟩) := by
    simp only [qq]
    rw [if_neg (by simp; omega), dif_pos ⟨hi, by omega⟩, dif_neg (by simp)]
    simp only [show n - r + c.val - (n - r) = c.val by omega]
  rw [e1, e2, one_mul]
  simp

theorem changedPoint_apply_self (h2r : 2 * r < n) (hrj : r < j) (hjn : j + r ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K))
    (i : Fin n) : V0 Q x q i i = 1 := by
  by_cases h1 : i.val < r
  · rw [changedPoint_apply_of_row_lt Q h2r hrj (by omega) x q i i h1, if_pos rfl]
  · by_cases h2 : i.val < j
    · rw [changedPoint_apply_of_col_between Q h2r hrj (by omega) x q i i (by omega) h2, L1_diag]
    · rw [changedPoint_apply_of_le_row Q h2r hrj (by omega) x q i i (by omega), L1_diag]

theorem V0_apply_eq_zero_of_below_diag (h2r : 2 * r < n) (hrj : r < j) (hjn : j + r ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K))
    (i c : Fin n) (hc : r ≤ c.val) (hci : c.val < i.val) : V0 Q x q i c = 0 := by
  by_cases h2 : c.val < j
  · rw [changedPoint_apply_of_col_between Q h2r hrj (by omega) x q i c hc h2, L1_below Q q.1 i c hci hc]
  · rw [changedPoint_apply_of_le_row Q h2r hrj (by omega) x q i c (by omega), L1_below Q q.1 i c hci hc]

theorem re_V0_apply_eq_zero (h2r : 2 * r < n) (hrj : r < j) (hjn : j + r ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K))
    (i c : Fin n) (hi : r ≤ i.val) (hic : i.val < c.val) (hk : ¬(j - 1 ≤ i.val ∧ n - r ≤ c.val)) :
    re Q (V0 Q x q i c) = 0 := by
  by_cases h2 : c.val < j
  · rw [changedPoint_apply_of_col_between Q h2r hrj (by omega) x q i c (by omega) h2, L1_lr Q q.1 i c hi hic, dif_neg (by omega), re_delta_mul_embedding]
  · by_cases h3 : j ≤ i.val
    · rw [changedPoint_apply_of_le_row Q h2r hrj (by omega) x q i c h3, L1_lr Q q.1 i c hi hic, dif_neg (by omega), re_delta_mul_embedding]
    · exact re_changedPoint_apply_eq_zero Q h2r hrj (by omega) x q i c hi (by omega) (by omega) (by omega)

theorem shape (h2r : 2 * r < n) (hrj : r < j) (hjn : j + r ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    Q.uJ n r (j - 1) (Psi Q x q).1 (Psi Q x q).2.1 (Psi Q x q).2.2.1 (fun _ => 0) = V0 Q x q := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.uJ, of_apply, Psi]
  by_cases hic : i = c
  · rw [if_pos hic]; subst hic; rw [changedPoint_apply_self Q h2r hrj hjn]
  · rw [if_neg hic]
    by_cases hlr : r ≤ i.val ∧ r ≤ c.val ∧ i.val < c.val
    · rw [dif_pos hlr]
      split_ifs with hk
      · exact changedPoint_apply_mk Q x q i c _ _ _ _ (by omega) (by omega)
      · rw [changedPoint_apply_mk Q x q i c (r + (i.val - r)) (r + (c.val - r)) (by omega) (by omega) (by omega) (by omega)]
        exact delta_mul_embedding_im_of_re_eq_zero Q (re_V0_apply_eq_zero Q h2r hrj hjn x q i c hlr.1 hlr.2.2 (fun h => hk ⟨by omega, by omega⟩))
    · rw [dif_neg hlr]
      by_cases hll : r ≤ i.val ∧ i.val < j - 1 ∧ c.val < r
      · rw [dif_pos hll, dif_pos ⟨by omega, by omega⟩,
          changedPoint_apply_mk Q x q i c (r + (i.val - r)) c.val (by omega) (by omega) (by omega) rfl]
        refine delta_mul_embedding_im_of_re_eq_zero Q ?_
        rw [changedPoint_apply_lowerLeft Q h2r hrj (by omega) x q i c hll.1 (by omega) hll.2.2, re_delta_mul_embedding]
      · rw [dif_neg hll]
        by_cases hur : i.val < r ∧ j - 1 + 1 ≤ c.val
        · rw [dif_pos hur, changedPoint_apply_of_row_lt Q h2r hrj (by omega) x q i c hur.1, if_neg hic]
        · rw [dif_neg hur]
          by_cases h1 : i.val < r
          · rw [changedPoint_apply_of_row_lt Q h2r hrj (by omega) x q i c h1, if_neg hic]
          · by_cases h2 : c.val < r
            · by_cases h3 : j ≤ i.val
              · rw [changedPoint_apply_of_le_row Q h2r hrj (by omega) x q i c h3, sectionPart_apply_lowerLeft Q q.1 i c (by omega) h2, dif_neg (by omega)]
              · exact (changedPoint_apply_pred_row_eq_zero Q h2r hrj hjn x q i c (by omega) h2).symm
            · exact (V0_apply_eq_zero_of_below_diag Q h2r hrj hjn x q i c (by omega)
                (lt_of_le_of_ne (by omega) (fun h => hic (Fin.ext h.symm)))).symm

end ArtinGaloisProofs.QuadraticExtensionCoordinates
