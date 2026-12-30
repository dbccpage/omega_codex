import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.Semi

noncomputable section

namespace PadicSections
namespace G
namespace PsiLinearMap

open Polynomial StableImageTrace

variable {R : Type} [CommRing R] {Y : Finset R} {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem si_algebraMap_eq_comp_X_pow (D : PsiSemilinearData.Dat (A0 R Y) q) (h1 : D.si (yA R Y) = yA R Y ^ q)
    (h2 : ∀ r : R, D.si (algebraMap R[X] (A0 R Y) (C r)) = algebraMap R[X] (A0 R Y) (C r))
    (P : R[X]) : D.si (algebraMap R[X] (A0 R Y) P) = algebraMap R[X] (A0 R Y) (P.comp (X ^ q)) := by
  have : D.si.comp (algebraMap R[X] (A0 R Y)) =
      (algebraMap R[X] (A0 R Y)).comp (Polynomial.compRingHom (X ^ q)) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [h2]
    · simp [h1]
  exact congrArg (fun g : R[X] →+* A0 R Y => g P) this

theorem psi_mono (D : PsiSemilinearData.Dat (A0 R Y) q) (c : A0 R Y) (i : ℕ) (hi : i < q) :
    PsiSemilinearData.psi D (D.si c * D.y ^ i) = if i = 0 then c else 0 := by
  unfold PsiSemilinearData.psi
  have : (Equiv.ofBijective _ D.dec).symm (D.si c * D.y ^ i) = Pi.single (⟨i, hi⟩ : Fin q) c := by
    rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply]
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin q)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [this, Pi.single_apply]
  by_cases h : i = 0
  · subst h; simp
  · simp only [h, if_false]
    rw [if_neg]
    intro he; apply h; exact (congrArg Fin.val he).symm

theorem psi_pow (D : PsiSemilinearData.Dat (A0 R Y) q) (h1 : D.si (yA R Y) = yA R Y ^ q) (hy : D.y = yA R Y)
    (j : ℕ) : PsiSemilinearData.psi D (yA R Y ^ j) = if j % q = 0 then yA R Y ^ (j / q) else 0 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have e : yA R Y ^ j = D.si (yA R Y ^ (j / q)) * D.y ^ (j % q) := by
    rw [map_pow, h1, hy, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e, psi_mono D _ _ (Nat.mod_lt _ hq)]

def psiL (D : PsiSemilinearData.Dat (A0 R Y) q)
    (h2 : ∀ r : R, D.si (algebraMap R[X] (A0 R Y) (C r)) = algebraMap R[X] (A0 R Y) (C r)) :
    A0 R Y →ₗ[R] A0 R Y where
  toFun := PsiSemilinearData.psi D
  map_add' a b := (SemilinearSection.semi_holds _ q D a b 0).1
  map_smul' r a := by
    have hs : ∀ x : A0 R Y, r • x = algebraMap R[X] (A0 R Y) (C r) * x := by
      intro x
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R R[X] (A0 R Y), Polynomial.algebraMap_apply]
      simp
    rw [RingHom.id_apply, hs, hs]
    conv_lhs => rw [← h2]
    exact (SemilinearSection.semi_holds _ q D a a _).2

end PsiLinearMap
end G
end PadicSections
