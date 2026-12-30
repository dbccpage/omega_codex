import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.SectionCoordinates
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

theorem uP_Psi (h2r : 2 * r < n) (hrj : r < j) (hjn : j + r ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    Q.uP n r (j - 1) (Psi Q x q) = V0 Q x q * Q.nZ n r (j - 1) (z0 Q q) := by
  simp only [QL.uP, QL.stabiliserQuotientSection]
  rw [shape Q h2r hrj hjn]
  rfl

theorem uP_j (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) : Q.uP n r j q.1 = L1 Q q.1 * Q.nZ n r j q.1.2.2.2 := rfl

theorem key_mat (h2r : 2 * r < n) (hrj : r < j) (hjn : j + r ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K)) :
    Q.uP n r (j - 1) (Psi Q x q) * Q.nRow n r j x = SectionChangeMatrix₂ Q x q * (Q.uP n r j q.1 * Q.nCol n r j q.2) := by
  have lk := unipotentIdentity_key Q hrj (by omega) x q
  rw [Matrix.mul_assoc] at lk
  rw [uP_Psi Q h2r hrj hjn, uP_j, V0]
  simp only [Matrix.mul_assoc]
  rw [lk]

theorem key_act (h2r : 2 * r < n) (hrj : r < j) (hjn : j + r ≤ n) (x : Fin r → Q.x.K) (q : Q.SectionCoordinates n r j × (Fin r → Q.x.K))
    (M : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.act (Q.sX n r (Q.eJ n r (j - 1))) (Q.uP n r (j - 1) (Psi Q x q) * Q.nRow n r j x * M) =
      Q.act (Q.sX n r (Q.eJ n r j)) (Q.uP n r j q.1 * Q.nCol n r j q.2 * M) := by
  rw [key_mat Q h2r hrj hjn, Matrix.mul_assoc, ← act_act, act_orbitPoint_stabiliserMatrix Q h2r hrj (j - 1) (by omega), sX_eJ_eq_one_add_smul_Ef Q h2r (j - 1) (by omega),
    sX_eJ_eq_one_add_smul_Ef Q h2r j hjn, Matrix.mul_assoc]

def sd (M : Matrix (Fin n) (Fin n) Q.x.K) : Q.x.K := ∑ i, ∑ c, if i.val + 1 = c.val then M i c else 0

theorem psiM_eq_psi_superdiag (M : Matrix (Fin n) (Fin n) Q.x.K) : Q.inertSuperdiagonalCharacter M = (Q.Dx.ψ (sd Q M) : ℂ) := rfl

theorem sd_add (A B : Matrix (Fin n) (Fin n) Q.x.K) : sd Q (A + B) = sd Q A + sd Q B := by
  simp only [sd, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

theorem sd_eq_zero (A : Matrix (Fin n) (Fin n) Q.x.K) (h : ∀ i c : Fin n, i.val + 1 = c.val → A i c = 0) : sd Q A = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun c _ => ?_
  split_ifs with h1
  · exact h i c h1
  · rfl

theorem sd_single (A : Matrix (Fin n) (Fin n) Q.x.K) (i0 c0 : Fin n) (h0 : i0.val + 1 = c0.val)
    (h : ∀ i c : Fin n, i.val + 1 = c.val → i ≠ i0 → A i c = 0) : sd Q A = A i0 c0 := by
  simp only [sd]
  rw [Finset.sum_eq_single i0, Finset.sum_eq_single c0, if_pos h0]
  · intro c _ hc; rw [if_neg (fun h1 => hc (Fin.ext (by omega)))]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs with h1
    · exact h i c h1 hi
    · rfl
  · simp

theorem nZ_eq_one_add_Z1f (J : ℕ) (hJ : r ≤ J) (z : Fin r × Fin (n - J - 1) → Q.x.K) :
    Q.nZ n r J z = 1 + Z1f Q (n := n) (j := J) z := by
  refine Matrix.ext fun i c => ?_
  simp only [QL.nZ, Z1f, of_apply, Matrix.add_apply, Matrix.one_apply]
  by_cases h : i = c
  · subst h; rw [if_pos rfl, if_pos rfl, dif_neg (by omega), add_zero]
  · rw [if_neg h, if_neg h, zero_add]

theorem superdiag_stabiliserQuotientSection_eq (J : ℕ) (hJ : r ≤ J) (X : Fin (J - r) × Fin r → Q.y.K) (yd : QL.TYd n r J → Q.y.K)
    (yk : QL.TYk n r J → Q.x.K) (z : Fin r × Fin (n - J - 1) → Q.x.K) :
    sd Q (Q.stabiliserQuotientSection n r J X yd yk z) = sd Q (Q.uJ n r J X yd yk (fun _ => 0)) := by
  rw [QL.stabiliserQuotientSection, nZ_eq_one_add_Z1f Q J hJ, Matrix.mul_add, Matrix.mul_one, sd_add]
  rw [sd_eq_zero Q (Q.uJ n r J X yd yk (fun _ => 0) * Z1f Q (n := n) (j := J) z) (fun i c hic => ?_), add_zero]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : t.val < r ∧ J + 1 ≤ c.val
  · have : Q.uJ n r J X yd yk (fun _ => 0) i t = 0 := by
      simp only [QL.uJ, of_apply]
      split_ifs with h1 h2 h3 h4 <;> first | rfl | (exfalso; omega) | (subst h1; exfalso; omega)
    rw [this, zero_mul]
  · simp only [Z1f, of_apply]
    rw [dif_neg ht, mul_zero]

end ArtinGaloisProofs.QuadraticExtensionCoordinates
