import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.NormDivisor
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.DivisorValuation

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open B PadicSections.H

theorem divisor_norm_apply_eq_sum_above {k F' F : Type} [Field k] [IsAlgClosed k] [Field F'] [Field F]
    [Algebra k F'] [Algebra k F] [Algebra F' F] [IsScalarTower k F' F] [FiniteDimensional F' F]
    [Algebra.IsSeparable F' F] (hF' : IsFunField k F') (hF : IsFunField k F) (b : F) (hb : b ≠ 0)
    (Db : HDiv k F) (Da : HDiv k F') (hDb : IsDivOf k F b Db)
    (hDa : IsDivOf k F' (Algebra.norm F' b) Da) (P : HPlace k F') :
    Da P = ∑ Q ∈ Db.support.filter (fun Q => Q.1.comap (algebraMap F' F) = P.1), Db Q := by
  have h1 := isDivOf_norm hF' hF b hb Db hDb
  have hEq := eq_of_isDivOf_of_isDivOf (fun V => HR.exists_uniformizer_of_isFunField hF' V) hDa h1
  rw [hEq, Finset.sum_filter]
  simp only [DivisorRestrictionPushforward, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.single_apply]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro Q _
  have : (LNormA_res (F' := F') Q = P) ↔ Q.1.comap (algebraMap F' F) = P.1 := by
    constructor
    · intro h; rw [← h]; rfl
    · intro h; exact Subtype.ext h
  show (if LNormA_res (F' := F') Q = P then Db Q else 0) = _
  exact if_congr this rfl rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections
