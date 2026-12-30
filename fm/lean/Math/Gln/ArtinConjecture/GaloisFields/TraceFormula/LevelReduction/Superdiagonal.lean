import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.MatrixIdentity
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} {Q : QS G}

theorem factoredUnipotentSection_super' (n r j : ℕ) (hrj : r ≤ j) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K)
    (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K) (i c : Fin n) (hic : i.val + 1 = c.val) :
    Q.factoredUnipotentSection n r j X yd yk z i c = Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) i c := by
  unfold QS.factoredUnipotentSection
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · simp [QS.nZS]
  · intro b _ hb
    simp only [QS.nZS, Matrix.of_apply, if_neg hb]
    by_cases h : b.val < r ∧ j + 1 ≤ c.val
    · rw [dif_pos h]
      simp only [QS.splitBlockSectionMatrix, Matrix.of_apply]
      rw [if_neg (fun e => by rw [e] at hic; omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), zero_mul]
    · rw [dif_neg h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem superdiagChar_factoredUnipotentSection (n r j : ℕ) (hrj : r ≤ j) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K)
    (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K) :
    Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j X yd yk z) = Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0)) := by
  unfold QS.splitOrbitalSuperdiagonalCharacter
  have e : (∑ i : Fin n, ∑ c : Fin n, if i.val + 1 = c.val then Q.factoredUnipotentSection n r j X yd yk z i c else 0) =
      ∑ i : Fin n, ∑ c : Fin n, if i.val + 1 = c.val then Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) i c else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by
      split_ifs with hic
      · exact factoredUnipotentSection_super' n r j hrj X yd yk z i c hic
      · rfl
  rw [e]

section Ch
variable {n r j : ℕ} (H : IsLevelReductionRange n r j)

set_option maxHeartbeats 800000 in
theorem sup_key (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (y : Fin r → Q.x.K) (s u : Fin (n - j) → Q.x.K) (i c : Fin n) :
    (if i.val + 1 = c.val then Q.splitBlockSectionMatrix n r (j - 1) (LowerLevelSectionBlock H X yd y) (LowerLevelOffRowCoords H yd s) (LowerLevelRowCoords H yd yk (s + u)) (fun _ => 0) i c else 0) =
      (if i.val + 1 = c.val then Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) i c else 0) +
        (if i.val + 1 = j ∧ c.val = j then s ⟨0, by have := H.2.2.1; omega⟩ + u ⟨0, by have := H.2.2.1; omega⟩ else 0) := by
  have H' := H
  obtain ⟨h2r, hrj, hjn, hl⟩ := H'
  rw [hA_gen H X yd yk y s u]
  by_cases hic : i.val + 1 = c.val
  · rw [if_pos hic, if_pos hic]
    have hsub : ∀ a : ℕ, a - r - (j - r) = a - j := fun a => by omega
    simp only [Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Pi.sub_apply, mulVec_ev_apply,
      show j - 1 < n by omega, dite_true, ev, extendByZeroFin, tE, QS.splitBlockSectionMatrix, Matrix.of_apply, Pi.add_apply, Fin.ext_iff,
      Fin.val_mk]
    rcases Nat.lt_or_ge i.val r with hi1 | hi1 <;> rcases Nat.lt_or_ge i.val (j - 1) with hi2 | hi2 <;>
      rcases Nat.lt_or_ge i.val j with hi3 | hi3 <;>
      simp (disch := omega) only [dif_pos, dif_neg, if_pos, if_neg, mul_zero, zero_mul, sub_zero, add_zero, zero_add,
        mul_one, one_mul, sub_self, dite_eq_ite, ite_self, hsub, and_true, true_and] <;>
      first | (exfalso; omega) | rfl | ring1 | (congr 1; ring1) |
        (simp only [show c.val - j = 0 by omega]; ring1) | (simp only [show c.val - j = 0 by omega]; congr 1; ring1)
  · rw [if_neg hic, if_neg hic, if_neg (fun h => hic (by omega)), add_zero]

theorem vecMul_unipotent_apply_zero₂ (t : Fin (n - j) → Q.x.K) (yk : QL.TYk n r j → Q.x.K) (h0 : 0 < n - j) :
    (t ᵥ* (uniM H yk).val) ⟨0, h0⟩ = t ⟨0, h0⟩ := by
  simp only [vecMul, dotProduct, oneAddBaseCoordUnit_val, Matrix.add_apply, Matrix.one_apply, YkM]
  rw [Finset.sum_eq_single ⟨0, h0⟩]
  · simp
  · intro b _ hb
    rw [if_neg hb, dif_neg (by simp), add_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end Ch
end ArtinGaloisProofs.StepLeftSideReduction
