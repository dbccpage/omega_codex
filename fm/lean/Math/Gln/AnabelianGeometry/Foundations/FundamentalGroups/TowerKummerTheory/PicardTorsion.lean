import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DivisorFromOrders
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isDivOf_one₂ : IsDivOf k F (1 : F) 0 := fun V t _ => by simp

theorem isDivOf_pow_nsmul₇ {h : F} {D : HDiv k F} (hD : IsDivOf k F h D) (n : ℕ) :
    IsDivOf k F (h ^ n) (n • D) := by
  induction n with
  | zero => simpa using (isDivOf_one₂ (k := k) (F := F))
  | succ n ih => rw [pow_succ, succ_nsmul]; exact PadicSections.K.HyperellipticPrincipalDivisors.div_mul ih hD

theorem divisor_nsmul_injective {l : ℕ} (hl : 0 < l) {D E : HDiv k F} (h : l • D = l • E) : D = E := by
  ext V
  have := congrArg (fun X : HDiv k F => X V) h
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast hl.ne') this

def divisibleDivisorUnits (k F : Type) [Field k] [Field F] [Algebra k F] (l : ℕ) : Subgroup Fˣ where
  carrier := {f | ∃ E : HDiv k F, IsDivOf k F (f : F) (l • E)}
  one_mem' := ⟨0, by simpa using (isDivOf_one₂ (k := k) (F := F))⟩
  mul_mem' := by
    rintro f g ⟨E, hE⟩ ⟨E', hE'⟩
    refine ⟨E + E', ?_⟩
    rw [Units.val_mul, smul_add]; exact PadicSections.K.HyperellipticPrincipalDivisors.div_mul hE hE'
  inv_mem' := by
    rintro f ⟨E, hE⟩
    refine ⟨-E, ?_⟩
    rw [Units.val_inv_eq_inv_val, smul_neg]; exact PadicSections.K.HyperellipticPrincipalDivisors.div_inv hE

variable [IsAlgClosed k]

theorem exists_const_of_isDivOf_zero (hB : PadicSections.V.CurveBasicProperties.{0}) (hF : IsFunField k F) {f : F}
    (hf : IsDivOf k F f 0) : ∃ c : k, algebraMap k F c = f := by
  have h1 : Module.finrank k (LSp (0 : HDiv k F)) = 1 := (hB k F hF).2.2.2.1
  have m1 : (1 : F) ∈ LSp (0 : HDiv k F) :=
    Submodule.subset_span (show InL (0 : HDiv k F) (1 : F) from fun V t _ => by simp)
  have mf : f ∈ LSp (0 : HDiv k F) :=
    Submodule.subset_span (show InL (0 : HDiv k F) f from fun V t ht => by
      rw [hf V t ht]; simp)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, m1⟩ : LSp (0 : HDiv k F))
    (fun h => one_ne_zero (congrArg Subtype.val h))).1 h1 ⟨f, mf⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  exact ⟨c, by rw [← this, Algebra.smul_def, mul_one]⟩

end G
end PadicSections

end
