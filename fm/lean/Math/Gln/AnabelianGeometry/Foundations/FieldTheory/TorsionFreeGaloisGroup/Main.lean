import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.TorsionFreeGaloisGroup.KummerCase

namespace PadicSections
namespace G

theorem closure_aut_torsion_free (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (hS : IsFiniteFunctionFieldSetting p ka E A) : GaloisGroupTorsionFree E A := by
  obtain ⟨hp, -, hchar, -, hcl⟩ := hS
  have : Fact p.Prime := ⟨hp⟩
  have : CharP E p := charP_of_injective_algebraMap (algebraMap ka E).injective p
  have : CharP A p := charP_of_injective_algebraMap (algebraMap E A).injective p
  have : IsAlgClosed A := hcl.isAlgClosed
  intro g n hn hgn
  by_contra hg1
  have hfin : orderOf g ≠ 0 :=
    (orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hgn⟩)).ne'
  have hm1 : orderOf g ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.1 h)
  have hqp : (orderOf g).minFac.Prime := Nat.minFac_prime hm1
  have hσ : orderOf (g ^ (orderOf g / (orderOf g).minFac)) = (orderOf g).minFac :=
    orderOf_pow_orderOf_div hfin (Nat.minFac_dvd _)
  by_cases hqe : (orderOf g).minFac = p
  · rw [hqe] at hσ
    exact not_AS p _ hσ
  · exact not_Kummer p hqp hqe _ hσ

end G
end PadicSections
