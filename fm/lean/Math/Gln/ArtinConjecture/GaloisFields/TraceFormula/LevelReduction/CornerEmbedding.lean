import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.Superdiagonal
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} {Q : QS G}

section U
variable {n r j : ℕ} (H : IsLevelReductionRange n r j)

theorem superdiagChar_splitBlockSectionMatrix_pred_eq_mul (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (y : Fin r → Q.x.K) (s u : Fin (n - j) → Q.x.K) :
    Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix n r (j - 1) (LowerLevelSectionBlock H X yd y) (LowerLevelOffRowCoords H yd s) (LowerLevelRowCoords H yd yk (s + u)) (fun _ => 0)) =
      Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0)) *
        (Q.D.ψ (s ⟨0, by have := H.2.2.1; omega⟩ + u ⟨0, by have := H.2.2.1; omega⟩) : ℂ) := by
  have H' := H
  obtain ⟨h2r, hrj, hjn, hl⟩ := H'
  unfold QS.splitOrbitalSuperdiagonalCharacter
  have hsum : (∑ i : Fin n, ∑ c : Fin n, if i.val + 1 = c.val then
        Q.splitBlockSectionMatrix n r (j - 1) (LowerLevelSectionBlock H X yd y) (LowerLevelOffRowCoords H yd s) (LowerLevelRowCoords H yd yk (s + u)) (fun _ => 0) i c else 0) =
      (∑ i : Fin n, ∑ c : Fin n, if i.val + 1 = c.val then Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) i c else 0) +
        (s ⟨0, by omega⟩ + u ⟨0, by omega⟩) := by
    simp only [sup_key H X yd yk y s u, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨j - 1, by omega⟩, Finset.sum_eq_single ⟨j, by omega⟩]
    · rw [if_pos ⟨by simp; omega, rfl⟩]
    · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext h.2))]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg (fun h => hb (Fin.ext (by simp; omega)))]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem upperLeftEmbedSplit_extU (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K) :
    Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT (extendByZeroColumn Q h U)) = Q.upperLeftEmbedSplit (j - 1 + r - n + 1) r (Q.uT U) := by
  ext a b
  simp only [QS.upperLeftEmbedSplit, QS.uT, extendByZeroColumn, Matrix.of_apply, Fin.ext_iff, Fin.lt_def, Fin.val_mk]
  rcases Nat.lt_or_ge a.val (j - 1 + r - n + 1) with h1 | h1 <;>
    rcases Nat.lt_or_ge b.val (j - 1 + r - n + 1) with h2 | h2 <;>
    rcases Nat.lt_or_ge a.val (j + r - n + 1) with h3 | h3 <;>
    rcases Nat.lt_or_ge b.val (j + r - n + 1) with h4 | h4 <;>
    rcases Nat.lt_or_ge a.val b.val with h5 | h5 <;> rcases Nat.lt_or_ge b.val a.val with h6 | h6 <;>
    simp (disch := omega) only [dif_pos, dif_neg, if_pos, if_neg] <;>
    first | (exfalso; omega) | rfl

end U
end ArtinGaloisProofs.StepLeftSideReduction
