import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitSectionCoordinates.BlockFactorisation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ThetaBlockAlgebra
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.QuadraticExtensionCoordinates (re im)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r : ℕ}

def sd (M : Matrix (Fin n) (Fin n) Q.x.K) : Q.x.K := ∑ i, ∑ c, if i.val + 1 = c.val then M i c else 0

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

theorem sd_range (A : Matrix (Fin n) (Fin n) Q.x.K) (h : ∀ i c : Fin n, i.val + 1 = c.val → A i c ∈ Q.e.f.range) :
    sd Q A ∈ Q.e.f.range := by
  refine Subring.sum_mem _ fun i _ => Subring.sum_mem _ fun c _ => ?_
  split_ifs with h1
  · exact h i c h1
  · exact Subring.zero_mem _

theorem character_eq_psi_superdiagonalSum (M : Matrix (Fin n) (Fin n) Q.x.K) : Q.inertSuperdiagonalCharacter M = (Q.Dx.ψ (sd Q M) : ℂ) := rfl

end ArtinGaloisProofs.ThetaBlockAlgebra
