import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantAutomorphismLimits.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantAutomorphismLimits.FrobeniusFixedPoints
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantAutomorphismLimits.Part02
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantAutomorphismLimits.Limit
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantAutomorphismLimits.PolynomialNonvanishing
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantAutomorphismLimits.Part01

noncomputable section

namespace PadicSections
namespace G

theorem apply_mapJ_eval_eq_of_fixed {K : Type} [Field K] (D : HE.Datum K) (j : D.Om → HE.Cl K)
    (P : Polynomial D.Om) (g : HE.GK K) (y : HE.Cl K) (hy : g y = y)
    (hj : ∀ n, g (j (P.coeff n)) = j (P.coeff n)) :
    g ((HE.mapCoefficients₂ D j P).eval y) = (HE.mapCoefficients₂ D j P).eval y := by
  unfold HE.mapCoefficients₂
  rw [Polynomial.eval_finset_sum, map_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Polynomial.eval_monomial, map_mul, map_pow, hy, hj n]

theorem outer_map_depends_on_roots_of_unity : OuterMapDependsOnRootsOfUnity := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m y hF hQ si si' ta ta' ro ro' hsi hta hro
    hyp496 m' hm' t g hd hE P Q hk hm hP hQ0 hh b hb hgb w hw
  rw [hE P Q hk hm hP hQ0 hh b hb hgb w hw]
  have hgy : g y = y := hF m' hm' g hd
  have hgk : ∀ x ∈ HE.kSet (K := K) p, g x = x := hd.1.2
  have hj : ∀ R : Polynomial D.Om, (∀ n, R.coeff n ∈ HE.algebraicConstants p D) →
      g ((HE.mapCoefficients₂ D (ro' ∘ io) R).eval y) = (HE.mapCoefficients₂ D (ro' ∘ io) R).eval y := by
    intro R hR
    refine apply_mapJ_eval_eq_of_fixed D _ R g y hgy (fun n => hgk _ ?_)
    exact hro.2.1 (hKo.1.2.1 (hR n))
  have h0k : (0 : HE.Cl K) ∈ HE.kSet (K := K) p :=
    ⟨1, le_rfl, by simp [(Fact.out : p.Prime).ne_zero]⟩
  have hz0 : ∀ s s' : HE.Cl K → HE.Cl K, HE.IsInverseConstantAutPair (K := K) p s s' → s 0 = 0 := by
    intro s s' hs
    have := (hs.2.2.2.2 0 h0k 0 h0k).1
    rw [add_zero] at this
    exact add_eq_left.mp this.symm
  by_cases hw0 : w = 0
  · subst hw0
    simp only [map_zero, div_zero]
    rw [hz0 si si' hsi, hz0 ta ta' hta]
  have hz : (g w / w) ^ (HE.Qb l D b - 1) = 1 := by
    rw [div_pow, ← map_pow, hw, map_div₀, hj P (fun n => (hk n).1), hj Q (fun n => (hk n).2),
      ← hw]
    exact div_self (pow_ne_zero _ hw0)
  exact rootsOfUnityAgreementExtends_holds p l hl hpl ka K hK D hR si si' ta ta' hsi hta hyp496 b _ hz

theorem uniform_automorphism_by_compactness : PadicSections.G.UniformAutomorphismByCompactness :=
  uniformAutomorphismByCompactness_of outer_map_depends_on_roots_of_unity finitely_many_constants_at_level near_one_equality_descends constant_automorphism_compactness field_size_ge_two

end G
end PadicSections
