import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.OneLevelStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DivisorFromOrders
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.InvolutionIsMinusOne
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.FrobeniusRelationLemmas
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

namespace PadicSections
namespace G
open B

theorem A1CoreH2_rel {F F' : Type} [Field F] [Field F'] {n : ℕ} {R : F → F' → Prop}
    (hR : KummerRelation n R) {a b : F} {a' b' : F'} (ha : R a a') (hb : R b b') {z : F}
    (hz : a = b * z ^ n) (hn : 0 < n) : ∃ w : F', w ≠ 0 ∧ a' = b' * w ^ n := by
  have hb0 := (hR.ne _ _ hb).1
  have ha0' := (hR.ne _ _ ha).2
  have hb0' := (hR.ne _ _ hb).2
  obtain ⟨c, hc⟩ := hR.tot b⁻¹ (inv_ne_zero hb0)
  have hc0 := (hR.ne _ _ hc).2
  obtain ⟨w1, hw1⟩ := (hR.pow _ _ (hR.mul _ _ _ _ ha hc)).1 ⟨z, by rw [hz]; field_simp⟩
  obtain ⟨w2, hw2⟩ := (hR.pow _ _ (hR.mul _ _ _ _ hb hc)).1 ⟨1, by rw [mul_inv_cancel₀ hb0, one_pow]⟩
  have hw2' : w2 ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hw2; exact mul_ne_zero hb0' hc0 hw2
  have hw1' : w1 ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hw1; exact mul_ne_zero ha0' hc0 hw1
  refine ⟨w1 / w2, div_ne_zero hw1' hw2', ?_⟩
  rw [div_pow, ← hw1, ← hw2]
  field_simp

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem A1CoreH2_divInv {f : F} {D : HDiv k F} (hD : IsDivOf k F f D) : IsDivOf k F f⁻¹ (-D) := by
  have := K.S3FrobA.isDivOf_zpow hD (-1)
  simpa using this

theorem A1CoreH2_divPow {f : F} {D : HDiv k F} (hD : IsDivOf k F f D) (n : ℕ) :
    IsDivOf k F (f ^ n) ((n : ℤ) • D) := by
  have := K.S3FrobA.isDivOf_zpow hD (n : ℤ)
  simpa using this

theorem A1CoreH2_unique [IsAlgClosed k] (h : IsFunField k F) {f : F} {D E : HDiv k F} (hD : IsDivOf k F f D)
    (hE : IsDivOf k F f E) : D = E :=
  K.HyperellipticPrincipalDivisors.div_unique (K.exists_isUnif_of_isFunField₄ h) hD hE

theorem exists_eq_pow_of_isDivOf_zero [IsAlgClosed k] (h : IsFunField k F) {u : F} (hu0 : u ≠ 0) (hu : IsDivOf k F u 0)
    {n : ℕ} (hn : 0 < n) : ∃ d : F, d ≠ 0 ∧ u = d ^ n := by
  obtain ⟨-, -, -, hL, -⟩ := V.CBaseT_base k F h
  obtain ⟨c, rfl⟩ := V.exists_eq_const_of_isDivOf_zero hL hu
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  refine ⟨algebraMap k F e, ?_, by rw [← map_pow, he]⟩
  rintro h0
  apply hu0
  rw [← he, map_pow, h0, zero_pow hn.ne']

end G
end PadicSections
