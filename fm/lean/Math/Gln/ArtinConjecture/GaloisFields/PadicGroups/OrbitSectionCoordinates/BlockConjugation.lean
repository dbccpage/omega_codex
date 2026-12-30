import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitChange.Blocks
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ThetaBlockAlgebra
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r : ℕ} (h : r ≤ n)

theorem uJ_upper_left_block_eq_one (j' : ℕ) (X : Fin (j' - r) × Fin r → Q.y.K) (yd : TYd n r j' → Q.y.K) (yk : TYk n r j' → Q.x.K) :
    b11 h (Q.uJ n r j' X yd yk (fun _ => 0)) = 1 := by
  ext a b; simp only [b11, QL.uJ, of_apply, Matrix.one_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
theorem uJ_upper_right_block_eq_zero (j' : ℕ) (X : Fin (j' - r) × Fin r → Q.y.K) (yd : TYd n r j' → Q.y.K) (yk : TYk n r j' → Q.x.K) :
    b12 h (Q.uJ n r j' X yd yk (fun _ => 0)) = 0 := by
  ext a b; simp only [b12, QL.uJ, of_apply, Matrix.zero_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
theorem uJ_lower_left_block_apply (j' : ℕ) (X : Fin (j' - r) × Fin r → Q.y.K) (yd : TYd n r j' → Q.y.K) (yk : TYk n r j' → Q.x.K)
    (a : Fin (n - r)) (c : Fin r) : b21 h (Q.uJ n r j' X yd yk (fun _ => 0)) a c =
      if ha : a.val < j' - r then Q.δv * Q.e.f (X (⟨a.val, ha⟩, c)) else 0 := by
  simp only [b21, QL.uJ, of_apply, Fin.ext_iff, Nat.add_sub_cancel]; split_ifs <;> first | rfl | omega
theorem lowerRightBlock_section_apply (j' : ℕ) (X : Fin (j' - r) × Fin r → Q.y.K) (yd : TYd n r j' → Q.y.K) (yk : TYk n r j' → Q.x.K)
    (a b : Fin (n - r)) : b22 h (Q.uJ n r j' X yd yk (fun _ => 0)) a b =
      if a = b then 1 else if hab : a < b then
        (if h2 : j' - r ≤ a.val ∧ n - 2 * r + (j' + r - n) ≤ b.val then yk ⟨(a, b), hab, h2.1, h2.2⟩
          else Q.δv * Q.e.f (yd ⟨(a, b), hab, h2⟩)) else 0 := by
  simp only [b22, QL.uJ, of_apply, Fin.ext_iff, Nat.add_sub_cancel, Fin.lt_def]; split_ifs <;> first | rfl | omega

theorem upperLeftBlock_upperRightUnipotent (j' : ℕ) (hj : r ≤ j') (z : Fin r × Fin (n - j' - 1) → Q.x.K) : b11 h (Q.nZ n r j' z) = 1 := by
  ext a b; simp only [b11, QL.nZ, of_apply, Matrix.one_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
theorem lowerLeftBlock_upperRightUnipotent (j' : ℕ) (z : Fin r × Fin (n - j' - 1) → Q.x.K) : b21 h (Q.nZ n r j' z) = 0 := by
  ext a b; simp only [b21, QL.nZ, of_apply, Matrix.zero_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
theorem lowerRightBlock_upperRightUnipotent (j' : ℕ) (z : Fin r × Fin (n - j' - 1) → Q.x.K) : b22 h (Q.nZ n r j' z) = 1 := by
  ext a b; simp only [b22, QL.nZ, of_apply, Matrix.one_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
theorem upperRightBlock_upperRightUnipotent_apply (j' : ℕ) (z : Fin r × Fin (n - j' - 1) → Q.x.K) (i : Fin r) (b : Fin (n - r)) :
    b12 h (Q.nZ n r j' z) i b = if hb : j' + 1 ≤ b.val + r then z (i, ⟨b.val + r - j' - 1, by omega⟩) else 0 := by
  simp only [b12, QL.nZ, of_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega

def BasePointLowerLeftBlock (n r j : ℕ) : Matrix (Fin (n - r)) (Fin r) Q.x.K := of fun a c =>
  if a.val = n - 2 * r + c.val ∧ j + r - n ≤ c.val then 1 else 0

theorem sX_eJ_eq_bl (j : ℕ) : Q.sX n r (Q.eJ n r j) = bl h 1 0 ((2 * Q.δv) • BasePointLowerLeftBlock Q n r j) 1 := by
  refine eq_blockMatrix_of_blocks h _ ?_ ?_ ?_ ?_
  · ext a b; simp only [b11, QL.sX, of_apply, Matrix.one_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
  · ext a b; simp only [b12, QL.sX, of_apply, Matrix.zero_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
  · ext a b; simp only [b21, QL.sX, QL.eJ, BasePointLowerLeftBlock, of_apply, Matrix.smul_apply, smul_eq_mul, Fin.ext_iff, Nat.add_sub_cancel]
    split_ifs <;> first | omega | simp
  · ext a b; simp only [b22, QL.sX, of_apply, Matrix.one_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega

theorem conjMatrix_blockMatrix (A : Matrix (Fin r) (Fin r) Q.x.K) (B : Matrix (Fin r) (Fin (n - r)) Q.x.K)
    (C : Matrix (Fin (n - r)) (Fin r) Q.x.K) (D : Matrix (Fin (n - r)) (Fin (n - r)) Q.x.K) :
    Q.entrywiseConjugate (bl h A B C D) = bl h (Q.entrywiseConjugate A) (Q.entrywiseConjugate B) (Q.entrywiseConjugate C) (Q.entrywiseConjugate D) := by
  unfold QL.entrywiseConjugate; exact blockMatrix_map₂ h _ _ _ _ _

end ArtinGaloisProofs.ThetaBlockAlgebra
