import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.DiscretePlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.CutoffIndependence

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem add_isCut_of_approx (V : Place k F) {f e : F}
    (h1 : (e - 1) * f ∈ V.1 ∧ ∀ W : Place k F, W ≠ V →
      W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F) →
        e * f ∈ W.1)
    (h2 : (e - 1) * (algebraMap (RatFunc k) F RatFunc.X ^ 2 * f) ∈ V.1 ∧
      ∀ W : Place k F, W ≠ V →
        W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F) →
          e * (algebraMap (RatFunc k) F RatFunc.X ^ 2 * f) ∈ W.1) :
    IsCut V f e := by
  refine ⟨⟨h1.1, ?_⟩, fun W hW hc => ⟨h1.2 W hW hc, ?_⟩⟩
  · convert h2.1 using 1; ring
  · convert h2.2 W hW hc using 1; ring

theorem add_isCut_add (V : Place k F) {f g e : F} (hf : IsCut V f e) (hg : IsCut V g e) :
    IsCut V (f + g) e := by
  refine ⟨⟨?_, ?_⟩, fun W hW hc => ⟨?_, ?_⟩⟩
  · rw [mul_add]; exact add_mem hf.1.1 hg.1.1
  · rw [mul_add, mul_add]; exact add_mem hf.1.2 hg.1.2
  · rw [mul_add]; exact add_mem (hf.2 W hW hc).1 (hg.2 W hW hc).1
  · rw [mul_add, mul_add]; exact add_mem (hf.2 W hW hc).2 (hg.2 W hW hc).2

theorem add_exists_common_cut (V : Place k F) (f g : F) :
    ∃ e : F, IsCut V f e ∧ IsCut V g e := by
  set x2 := algebraMap (RatFunc k) F RatFunc.X ^ 2
  obtain ⟨e, he⟩ := approx_finset V {f, x2 * f, g, x2 * g}
  exact ⟨e, add_isCut_of_approx V (he f (by simp)) (he (x2 * f) (by simp)),
    add_isCut_of_approx V (he g (by simp)) (he (x2 * g) (by simp))⟩

theorem add_baseRes_add (V : Place k F) (a b : RatFunc k) :
    baseRes V (a + b) = baseRes V a + baseRes V b := by
  by_cases hinf : LiesOverInfty V
  · rw [baseRes_of_liesOverInfty hinf, baseRes_of_liesOverInfty hinf,
      baseRes_of_liesOverInfty hinf, principal_resInfty_add]
  · obtain ⟨p, hp, hirr, hV⟩ := not_not.mp ((not_congr (liesOverInfty_iff_thm V)).mp hinf)
    rw [baseRes_of_liesOver hp hirr hV, baseRes_of_liesOver hp hirr hV,
      baseRes_of_liesOver hp hirr hV, principal_res_add hp hirr]

theorem resF_add_eq (V : Place k F) (f g : F) : placeResidue V (f + g) = placeResidue V f + placeResidue V g := by
  obtain ⟨e, hf, hg⟩ := add_exists_common_cut V f g
  rw [resF_eq_baseRes_trace_of_isCut V (add_isCut_add V hf hg), resF_eq_baseRes_trace_of_isCut V hf,
    resF_eq_baseRes_trace_of_isCut V hg, mul_add, map_add, add_baseRes_add]

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
