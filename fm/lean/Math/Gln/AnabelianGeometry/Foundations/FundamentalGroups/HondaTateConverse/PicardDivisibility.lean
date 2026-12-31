import Gln.AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.DivisorResiduesStatement
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

namespace PadicSections
namespace G

open Classical B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ordAt_eq_divisor_apply [IsAlgClosed k] (hF : B.IsFunField k F) {f : F} {D : HDiv k F}
    (hD : IsDivOf k F f D) (V : HPlace k F) : PadicSections.K.HyperellipticPrincipalDivisors.ordAt f V = D V := by
  obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF V
  have h1 := PadicSections.K.HyperellipticPrincipalDivisors.ordAt_spec ht (hD V t ht) t ht
  exact PadicSections.K.HyperellipticPrincipalDivisors.unif_zpow_inj V ht (h1.symm.trans (hD V t ht))

theorem deg_eq_sum_of_isAlgClosed [IsAlgClosed k] (hF : B.IsFunField k F) (D : HDiv k F) :
    D.deg = D.sum fun _ m => m := by
  unfold HDiv.deg
  refine Finsupp.sum_congr fun V _ => ?_
  rw [PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF V]; simp

theorem picHyp_of_isFunField (p : ℕ) (hp : p.Prime) [CharP k p] [IsAlgClosed k]
    (hF : B.IsFunField k F) : PicHyp k F := by
  obtain ⟨g, hg⟩ := exists_nat_isGenus hF
  obtain ⟨l, hl1, hl⟩ := Nat.exists_infinite_primes (p + 1)
  exact (PicardTorsionClosedField.picAll PicardCountableClosedField.picAny k F p l g inferInstance hp inferInstance hl
    (by omega) hF hg).1

end G
end PadicSections
