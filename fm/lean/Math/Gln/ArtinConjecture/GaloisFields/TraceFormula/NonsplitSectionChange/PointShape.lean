import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.PointEntries
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

theorem changedPoint_apply_of_col_between (h2r : 2 * r < n) (hrj : r < j) (hjn : j ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K))
    (i c : Fin n) (hc : r ≤ c.val) (hcj : c.val < j) : V0 Q x q i c = L1 Q q.1 i c := by
  rw [changedPoint_apply_lowerRight Q h2r hrj hjn x q i c hc, Lr_a0 Q hrj hjn, dif_neg (by omega)]
  have h1 : vv Q x q c = 0 := vv_eq_zero_of_lt Q x q c hcj
  have h2 : ∑ s, Q.e.f (qq Q x q i s) * L1 Q q.1 s c = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : s.val < j
    · rw [qq_eq_zero_outside_block Q x q i s (Or.inr (Or.inl hs)), map_zero, zero_mul]
    · rw [L1_below Q q.1 s c (by omega) hc, mul_zero]
  rw [h1, mul_zero, add_zero, h2, add_zero]

theorem re_changedPoint_apply_eq_zero (h2r : 2 * r < n) (hrj : r < j) (hjn : j ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K))
    (i c : Fin n) (hi : r ≤ i.val) (hij : i.val < j) (hc : j ≤ c.val) (hk : ¬(i.val + 1 = j ∧ n - r ≤ c.val)) :
    re Q (V0 Q x q i c) = 0 := by
  rw [changedPoint_apply_lowerRight Q h2r hrj hjn x q i c (by omega), Lr_a0 Q hrj hjn, dif_neg (by omega), re_add, re_add, re_sum]
  have hL : re Q (L1 Q q.1 i c) = 0 := by
    rw [L1_lr Q q.1 i c hi (by omega), dif_neg (by omega), re_delta_mul_embedding]
  have hs : ∀ s : Fin n, re Q (Q.e.f (qq Q x q i s) * L1 Q q.1 s c) = qq Q x q i s * SectionRealPartRows Q q.1 s c := by
    intro s
    rw [re_embedding_mul]
    by_cases hsj : s.val < j
    · rw [qq_eq_zero_outside_block Q x q i s (Or.inr (Or.inl hsj)), zero_mul, zero_mul]
    · simp only [SectionRealPartRows, of_apply]; rw [if_pos ⟨by omega, hc⟩]
  simp only [hs, hL, zero_add]
  by_cases ha : i.val + 1 = j
  ·
    have hcn : c.val < n - r := by omega
    have e1 : L1 Q q.1 i ⟨j - 1, by omega⟩ = 1 := by
      have : i = ⟨j - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [← this, L1_diag]
    rw [e1, one_mul, Finset.sum_eq_single c]
    · simp only [SectionRealPartRows, of_apply]
      rw [if_pos ⟨hc, hc⟩, L1_diag, re_one, mul_one]
      simp only [qq]
      rw [if_neg (by omega), dif_pos ⟨ha, hi⟩, dif_pos hcn]
      ring
    · intro s _ hsc
      by_cases hsj : s.val < j
      · rw [qq_eq_zero_outside_block Q x q i s (Or.inr (Or.inl hsj)), zero_mul]
      · simp only [SectionRealPartRows, of_apply]
        rw [if_pos ⟨by omega, hc⟩]
        rcases lt_or_gt_of_ne (fun h : s.val = c.val => hsc (Fin.ext h)) with h | h
        · rw [L1_lr Q q.1 s c (by omega) h, dif_neg (by omega), re_delta_mul_embedding, mul_zero]
        · rw [L1_below Q q.1 s c h (by omega), re_zero, mul_zero]
    · simp
  ·
    have hlt : i.val + 1 < j := by omega
    obtain ⟨d, hd⟩ : ∃ d, L1 Q q.1 i ⟨j - 1, by omega⟩ = Q.δv * Q.e.f d := by
      rw [L1_lr Q q.1 i _ hi (by simp; omega), dif_neg (by simp; omega)]
      exact ⟨_, rfl⟩
    have him : im Q (L1 Q q.1 i ⟨j - 1, by omega⟩) = d := by rw [hd, im_delta_mul_embedding]
    have e2 : ∀ s : Fin n, qq Q x q i s * SectionRealPartRows Q q.1 s c = -(d2 Q * d) * (w2 Q x q s * SectionRealPartRows Q q.1 s c) := by
      intro s
      by_cases hsj : s.val < j
      · rw [qq_eq_zero_outside_block Q x q i s (Or.inr (Or.inl hsj))]
        simp only [SectionRealPartRows, of_apply]
        rw [if_neg (by omega), if_neg (fun h => by rw [h] at hsj; omega)]
        ring
      · simp only [qq]
        rw [if_neg hsj, dif_neg (fun h => ha h.1), dif_pos ⟨hi, hlt, hjn⟩, him]
        ring
    rw [Finset.sum_congr rfl fun s _ => e2 s, ← Finset.mul_sum]
    have e3 : ∑ s, w2 Q x q s * SectionRealPartRows Q q.1 s c = im Q (vv Q x q c) := by
      have := congrFun (vecMul_sectionBlock_eq_im Q hrj x q) c
      rw [Matrix.vecMul, dotProduct] at this
      exact this
    rw [e3, hd, mul_assoc, re_delta_mul, im_embedding_mul]
    ring

end ArtinGaloisProofs.QuadraticExtensionCoordinates
