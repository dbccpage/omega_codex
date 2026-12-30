import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open PsiSemilinearData

theorem psi_map_comm_of_ringHom {A : Type} [CommRing A] {q : ℕ} [NeZero q] (D : Dat A q) (f : A →+* A)
    (hsi : ∀ a, f (D.si a) = D.si (f a)) (hy : f D.y = D.y) (a : A) :
    psi D (f a) = f (psi D a) := by
  set e := Equiv.ofBijective _ D.dec with he
  have h1 : e (e.symm a) = a := e.apply_symm_apply a
  have h2 : e (fun i => f (e.symm a i)) = f a := by
    conv_rhs => rw [← h1]
    simp only [e, Equiv.ofBijective_apply, map_sum, map_mul, map_pow, hsi, hy]
  have h3 : e.symm (f a) = fun i => f (e.symm a i) := by
    rw [← h2, Equiv.symm_apply_apply]
  unfold psi
  rw [← he, h3]

end Hzk
end G
end PadicSections
