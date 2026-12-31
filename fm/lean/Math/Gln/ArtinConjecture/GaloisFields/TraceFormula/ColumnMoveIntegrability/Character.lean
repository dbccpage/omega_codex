import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMoveIntegrability.MovedBlock
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMoveIntegrability
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

section
variable {n r j : ℕ} (h2r : 2 * r < n) (hr0 : 0 < r) (hrj : r < j) (hjn : j < n) (hnj : n < j + r)
include h2r hr0 hrj hjn hnj

theorem ps_entry (c : Fin (j - 1 + r - n + 1) → Q.x.K) (q : MixedParameterSpace Q n r j) (i k : Fin n) (hik : i.val + 1 = k.val) :
    Q.splitBlockSectionMatrix n r j (Tm Q c q).1 (Tm Q c q).2.1 q.2.2.1.1 (fun _ => 0) i k =
      Q.splitBlockSectionMatrix n r j q.1 q.2.1 q.2.2.1.1 (fun _ => 0) i k +
        (if i.val + 1 = j then ∑ s, lastRow Q q.1 s * cHat Q r c s else 0) := by
  rw [u_eq, u_eq, I1 Q h2r hr0 hrj hjn hnj, I3 Q h2r hr0 hrj hjn hnj]
  simp only [Matrix.add_apply, Matrix.sub_apply]
  rw [Lx_mul Q h2r hr0 hrj hjn hnj, Lx_mul Q h2r hr0 hrj hjn hnj, Lx_mul Q h2r hr0 hrj hjn hnj]
  simp only [nilpotentColumn_mul_apply Q h2r hr0 hrj hjn hnj, Fin.coe_castLE, Fin.is_lt, dite_true]
  simp only [CornerNilpotentPart, NCm, SectionStrictUpperPart, lastRow, Matrix.of_apply, Fin.coe_castLE, Fin.is_lt, and_true, Pi.neg_apply,
    mul_neg, neg_mul, Finset.sum_neg_distrib, Fin.eta]
  split_ifs <;> first | (exfalso; omega) | skip
  all_goals simp only [mul_zero, Finset.sum_const_zero, sub_zero, neg_zero, sub_neg_eq_add, add_zero, zero_add]
  all_goals simp only [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  all_goals rw [show (⟨(i : ℕ) - r, by omega⟩ : Fin (j - r)) = ⟨j - r - 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
  all_goals ring1

theorem ps (c : Fin (j - 1 + r - n + 1) → Q.x.K) (q : MixedParameterSpace Q n r j) :
    Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix n r j (Tm Q c q).1 (Tm Q c q).2.1 q.2.2.1.1 (fun _ => 0)) =
      Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix n r j q.1 q.2.1 q.2.2.1.1 (fun _ => 0)) * (Q.D.ψ (∑ i, lastRow Q q.1 i * cHat Q r c i) : ℂ) := by
  set L := ∑ i, lastRow Q q.1 i * cHat Q r c i with hL
  have hs : (∑ i : Fin n, ∑ k : Fin n, if i.val + 1 = k.val then
        Q.splitBlockSectionMatrix n r j (Tm Q c q).1 (Tm Q c q).2.1 q.2.2.1.1 (fun _ => 0) i k else 0) =
      (∑ i : Fin n, ∑ k : Fin n, if i.val + 1 = k.val then Q.splitBlockSectionMatrix n r j q.1 q.2.1 q.2.2.1.1 (fun _ => 0) i k else 0) + L := by
    have e1 : ∀ i k : Fin n, (if i.val + 1 = k.val then
        Q.splitBlockSectionMatrix n r j (Tm Q c q).1 (Tm Q c q).2.1 q.2.2.1.1 (fun _ => 0) i k else 0) =
        (if i.val + 1 = k.val then Q.splitBlockSectionMatrix n r j q.1 q.2.1 q.2.2.1.1 (fun _ => 0) i k else 0) +
          (if i.val + 1 = k.val ∧ k.val = j then L else 0) := by
      intro i k
      by_cases hik : i.val + 1 = k.val
      · rw [if_pos hik, if_pos hik, ps_entry Q h2r hr0 hrj hjn hnj c q i k hik]
        by_cases hkj : k.val = j
        · rw [if_pos (by omega), if_pos ⟨hik, hkj⟩]
        · rw [if_neg (by omega), if_neg (fun h => hkj h.2)]
      · rw [if_neg hik, if_neg hik, if_neg (fun h => hik h.1), add_zero]
    simp only [e1, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨j - 1, by omega⟩]
    · rw [Finset.sum_eq_single ⟨j, hjn⟩]
      · rw [if_pos ⟨by dsimp only; omega, rfl⟩]
      · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext h.2))]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg (fun h => hb (Fin.ext (by dsimp only; omega)))]
    · simp
  unfold QS.splitOrbitalSuperdiagonalCharacter
  rw [hs, AddChar.map_add_eq_mul, Circle.coe_mul]
end

end ArtinGaloisProofs.ColumnMoveIntegrability
