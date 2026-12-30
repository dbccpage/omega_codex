import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.UniformiserResidue
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.NormOrderAtInfinity

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem uniff_liesOverInfty_of_comap {V W : Place k F} (hV : LiesOverInfty V)
    (h : W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F)) :
    LiesOverInfty W := by
  by_contra hW
  obtain ⟨q, hq, hqi, hWq⟩ := not_not.mp ((not_congr (liesOverInfty_iff_thm W)).mp hW)
  exact (liesOverInfty_iff_thm V).mp hV ⟨q, hq, hqi, liesOver_of_comap_eq hWq h.symm⟩

theorem uniff_exists (V : Place k F) :
    ∃ t : F, IsUnif V t ∧ ∀ W : Place k F, W.1.comap (algebraMap (RatFunc k) F) =
      V.1.comap (algebraMap (RatFunc k) F) → W ≠ V → W.1.valuation t = 1 := by
  by_cases hV : LiesOverInfty V
  · refine unif_exists_aux V (π := algebraMap (RatFunc k) F RatFunc.X⁻¹) ?_ ?_
    · rw [Ne, map_eq_zero]; exact inv_ne_zero RatFunc.X_ne_zero
    · intro W hW
      have hWi : LiesOverInfty W := uniff_liesOverInfty_of_comap hV hW
      unfold LiesOverInfty at hWi
      rw [map_inv₀, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hWi
  · obtain ⟨p, hp, hirr, hVp⟩ := not_not.mp ((not_congr (liesOverInfty_iff_thm V)).mp hV)
    refine unif_exists_aux V (π := algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) ?_ ?_
    · rw [Ne, map_eq_zero]
      exact RatFunc.algebraMap_ne_zero hirr.ne_zero
    · intro W hW
      exact liesOver_of_comap_eq hVp hW

theorem placeResidue_dlog_unif_eq_one [IsAlgClosed k] (V : Place k F) {t : F} (ht : IsUnif V t) :
    placeResidue V (dx k F t / t) = 1 := by
  obtain ⟨t1, ht1, hgood⟩ := uniff_exists V
  have h1 : placeResidue V (dx k F t1 / t1) = 1 := by
    refine placeResidue_dx_div_self_eq_one_of_integral V ht1 hgood ?_ ?_
    · intro p hp hirr hVp
      exact ord_norm_eq V hp hirr hVp ht1 (fun W hW hWV =>
        hgood W (comap_eq_of_liesOver hp hirr hW hVp) hWV)
    · intro hV
      exact ord_norm_eq_infty V hV ht1 (fun W hW hWV =>
        hgood W (comap_eq_of_liesOverInfty hW hV) hWV)
  have ht0 : t ≠ 0 := ht.1
  have ht10 : t1 ≠ 0 := ht1.1
  have hv : V.1.valuation t = V.1.valuation t1 :=
    le_antisymm (ht1.2.2 t ht.2.1) (ht.2.2 t1 ht1.2.1)
  set u := t / t1 with hu
  have hu0 : u ≠ 0 := div_ne_zero ht0 ht10
  have hu1 : V.1.valuation u = 1 := by
    rw [hu, map_div₀, hv, div_self]
    rw [Ne, map_eq_zero]; exact ht10
  have htu : t = t1 * u := by rw [hu]; field_simp
  have hsplit : dx k F t / t = dx k F t1 / t1 + dx k F u / u := by
    rw [htu, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [hsplit, resF_add_eq, h1, resF_dlog_unit_eq_zero V hu1, add_zero]

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
