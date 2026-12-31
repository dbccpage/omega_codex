import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.RowCommutation
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

theorem mulVec_ev_apply {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (i : ℕ) (a : Fin n) :
    (M *ᵥ ev n i) a = if h : i < n then M a ⟨i, h⟩ else 0 := by
  simp only [mulVec, dotProduct, ev]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb; rw [if_neg (fun e => hb (Fin.ext e)), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · exact Finset.sum_eq_zero fun b _ => by rw [if_neg (by omega), mul_zero]

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} {Q : QS G}

section L
variable {n r j : ℕ} (H : IsLevelReductionRange n r j)

def LowerLevelSectionBlock (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (y : Fin r → Q.x.K) :
    Fin (j - 1 - r) × Fin r → Q.x.K := fun q =>
  X (⟨q.1.val, by have := q.1.isLt; omega⟩, q.2) -
    yd ⟨(⟨q.1.val, by have := q.1.isLt; omega⟩, ⟨j - 1 - r, by omega⟩), by
      have := q.1.isLt; simp only [Fin.lt_def]; omega⟩ * y q.2
def LowerLevelOffRowCoords (yd : QL.TYd n r j → Q.x.K) (s : Fin (n - j) → Q.x.K) : QL.TYd n r (j - 1) → Q.x.K := fun p =>
  yd ⟨p.1, by have := p.2; simp only [Fin.lt_def] at this ⊢; omega⟩ +
    (if h : j - r ≤ p.1.2.val then yd ⟨(p.1.1, ⟨j - 1 - r, by omega⟩), by
      have := p.2; simp only [Fin.lt_def] at this ⊢; omega⟩ * s ⟨p.1.2.val - (j - r), by have := p.1.2.isLt; omega⟩
    else 0)
def LowerLevelRowCoords (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K) (u : Fin (n - j) → Q.x.K) :
    QL.TYk n r (j - 1) → Q.x.K := fun p =>
  if h : p.1.1.val = j - 1 - r then yd ⟨p.1, by have := p.2; simp only [Fin.lt_def] at this ⊢; omega⟩ +
      u ⟨p.1.2.val - (j - r), by have := p.2; have := p.1.2.isLt; simp only [Fin.lt_def] at *; omega⟩
  else yk ⟨p.1, by have := p.2; simp only [Fin.lt_def] at this ⊢; omega⟩

set_option maxHeartbeats 800000 in
theorem hA_gen (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (y : Fin r → Q.x.K) (s u : Fin (n - j) → Q.x.K) :
    Q.splitBlockSectionMatrix n r (j - 1) (LowerLevelSectionBlock H X yd y) (LowerLevelOffRowCoords H yd s) (LowerLevelRowCoords H yd yk (s + u)) (fun _ => 0) =
      Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) -
        vecMulVec (Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) *ᵥ ev n (j - 1) - ev n (j - 1)) (extendByZeroFin n y) -
        vecMulVec (ev n (j - 1)) (extendByZeroFin n (fun c => X (⟨j - 1 - r, by omega⟩, c))) +
        vecMulVec (Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) *ᵥ ev n (j - 1)) (tE n j s) +
        vecMulVec (ev n (j - 1)) (tE n j u) := by
  have H' := H
  obtain ⟨h2r, hrj, hjn, hl⟩ := H'
  have hsub : ∀ a : ℕ, a - r - (j - r) = a - j := fun a => by omega
  ext i c
  simp only [Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Pi.sub_apply, mulVec_ev_apply,
    show j - 1 < n by omega, dite_true, ev, extendByZeroFin, tE, QS.splitBlockSectionMatrix, Matrix.of_apply, LowerLevelSectionBlock, LowerLevelOffRowCoords, LowerLevelRowCoords, Pi.add_apply, Fin.ext_iff,
    Fin.val_mk]
  rcases Nat.lt_or_ge i.val r with hi1 | hi1 <;> rcases Nat.lt_or_ge i.val (j - 1) with hi2 | hi2 <;>
    rcases Nat.lt_or_ge c.val r with hc1 | hc1 <;> rcases Nat.lt_or_ge c.val j with hc2 | hc2 <;>
    rcases Nat.lt_or_ge i.val c.val with hic | hic <;> rcases Nat.lt_or_ge c.val i.val with hci | hci <;>
    rcases Nat.lt_or_ge i.val j with hi3 | hi3 <;>
    simp (disch := omega) only [dif_pos, dif_neg, if_pos, if_neg, mul_zero, zero_mul, sub_zero, add_zero, zero_add,
      mul_one, one_mul, sub_self, dite_eq_ite, ite_self, hsub] <;>
    first | (exfalso; omega) | rfl | ring1 | (congr 1; ring1) |
      (congr 1; refine (sub_eq_zero.2 ?_).symm; congr 2; ext; simp; omega)

end L
end ArtinGaloisProofs.StepLeftSideReduction
