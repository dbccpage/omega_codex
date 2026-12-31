import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums

noncomputable section
namespace PadicSections
namespace G
namespace UltralimitFunctionField
open PadicSections.B

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

theorem exists_divLim_divAt_reindex {S : IntermediateField (UP U k) (UP U L)}
    (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S) {ι : Type} [Fintype ι]
    (P : ι → ∀ i, B.HPlace (k i) (L i)) (n : ι → ℤ) :
    ∃ (r : ℕ) (P' : Fin r → ∀ i, B.HPlace (k i) (L i)) (n' : Fin r → ℤ),
      divLim pl P' n' = ∑ j, Finsupp.single (pl (P j)) (n j) ∧
      (∀ i, divAt P' n' i = ∑ j, Finsupp.single (P j i) (n j)) ∧ ∑ j, n' j = ∑ j, n j := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun a => P (e.symm a), fun a => n (e.symm a), ?_, fun i => ?_, ?_⟩
  · exact Equiv.sum_comp e.symm (fun j => Finsupp.single (pl (P j)) (n j))
  · exact Equiv.sum_comp e.symm (fun j => Finsupp.single (P j i) (n j))
  · exact Equiv.sum_comp e.symm n

theorem exists_divLim_eq {S : IntermediateField (UP U k) (UP U L)}
    {pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S} (hpl : Function.Surjective pl)
    (D : HDiv (UP U k) S) :
    ∃ (r : ℕ) (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ), divLim pl P n = D := by
  obtain ⟨r, P', n', h1, -, -⟩ := exists_divLim_divAt_reindex pl (fun v : D.support => Function.surjInv hpl v)
    (fun v => D v)
  refine ⟨r, P', n', ?_⟩
  rw [h1]
  conv_rhs => rw [RiemannRochSpaceMul.eq_sum_support D]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Function.surjInv_eq hpl]

end UltralimitFunctionField
end G
end PadicSections
