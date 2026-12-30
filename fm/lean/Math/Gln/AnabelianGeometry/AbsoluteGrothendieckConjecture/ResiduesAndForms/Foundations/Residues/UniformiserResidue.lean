import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.CutoffIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.DiscretePlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ResidueTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Additivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ExactForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.NormLogarithmicDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.UniformiserDerivativeDlog

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem unif_exists_aux (V : Place k F) {π : F} (hπ0 : π ≠ 0)
    (hπ : ∀ W : Place k F, W.1.comap (algebraMap (RatFunc k) F) =
      V.1.comap (algebraMap (RatFunc k) F) → W.1.valuation π < 1) :
    ∃ t : F, IsUnif V t ∧ ∀ W : Place k F, W.1.comap (algebraMap (RatFunc k) F) =
      V.1.comap (algebraMap (RatFunc k) F) → W ≠ V → W.1.valuation t = 1 := by
  obtain ⟨t0, ht0⟩ := exists_isUnif_thm V
  have ht00 : t0 ≠ 0 := ht0.1
  set f1 := (t0 - 1) / (t0 ^ 2 * π) with hf1
  set f2 := (t0 - 1) / π with hf2
  obtain ⟨ε, hε⟩ := exists_isCut_finset V {f1, f2}
  have c1 := hε f1 (by simp)
  have c2 := hε f2 (by simp)
  refine ⟨1 + ε * (t0 - 1), ?_, ?_⟩
  ·
    have hdiff : 1 + ε * (t0 - 1) = t0 + ((ε - 1) * f1) * (t0 ^ 2 * π) := by
      rw [hf1]; field_simp; ring
    have hv1 : V.1.valuation ((ε - 1) * f1) ≤ 1 := (V.1.valuation_le_one_iff _).mpr c1.1.1
    have hπV : V.1.valuation π < 1 := hπ V rfl
    have ht0v : V.1.valuation t0 < 1 := ht0.2.1
    have ht0pos : 0 < V.1.valuation t0 := by
      rw [zero_lt_iff, Ne, map_eq_zero]; exact ht00
    have hlt : V.1.valuation (((ε - 1) * f1) * (t0 ^ 2 * π)) < V.1.valuation t0 := by
      rw [(V.1.valuation).map_mul ((ε - 1) * f1) (t0 ^ 2 * π), (V.1.valuation).map_mul (t0 ^ 2) π,
        (V.1.valuation).map_pow]
      calc V.1.valuation ((ε - 1) * f1) * (V.1.valuation t0 ^ 2 * V.1.valuation π)
          ≤ 1 * (V.1.valuation t0 ^ 2 * V.1.valuation π) := by gcongr
        _ = V.1.valuation t0 * (V.1.valuation t0 * V.1.valuation π) := by
          rw [one_mul, sq, mul_assoc]
        _ < V.1.valuation t0 * 1 := by
          gcongr
          calc V.1.valuation t0 * V.1.valuation π ≤ 1 * V.1.valuation π := by gcongr
            _ < 1 := by rw [one_mul]; exact hπV
        _ = V.1.valuation t0 := mul_one _
    have hv : V.1.valuation (1 + ε * (t0 - 1)) = V.1.valuation t0 := by
      rw [hdiff]; exact Valuation.map_add_eq_of_lt_left _ hlt
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      rw [h0, map_zero] at hv
      exact (ne_of_gt ht0pos) hv.symm
    · rw [hv]; exact ht0v
    · intro a ha
      rw [hv]; exact ht0.2.2 a ha
  · intro W hW hWV
    have hw := (c2.2 W hWV hW).1
    have hv2 : W.1.valuation (ε * f2) ≤ 1 := (W.1.valuation_le_one_iff _).mpr hw
    have he : ε * (t0 - 1) = (ε * f2) * π := by rw [hf2]; field_simp
    have hlt : W.1.valuation (ε * (t0 - 1)) < 1 := by
      rw [he, (W.1.valuation).map_mul (ε * f2) π]
      calc W.1.valuation (ε * f2) * W.1.valuation π ≤ 1 * W.1.valuation π := by gcongr
        _ < 1 := by rw [one_mul]; exact hπ W hW
    exact Valuation.map_one_add_of_lt _ hlt

theorem placeResidue_eq_zero_of_mem_of_X_sq_mul_mem (W : Place k F) {f : F} (hf : f ∈ W.1)
    (hfx : algebraMap (RatFunc k) F RatFunc.X ^ 2 * f ∈ W.1) : placeResidue W f = 0 := by
  obtain ⟨ε, hε⟩ := exists_isCut_thm W f
  rw [resF_eq_baseRes_trace_of_isCut W hε]
  have hW1 : ε * f ∈ W.1 := by
    have : ε * f = (ε - 1) * f + f := by ring
    rw [this]; exact add_mem hε.1.1 hf
  have hW2 : algebraMap (RatFunc k) F RatFunc.X ^ 2 * (ε * f) ∈ W.1 := by
    have : algebraMap (RatFunc k) F RatFunc.X ^ 2 * (ε * f) =
        algebraMap (RatFunc k) F RatFunc.X ^ 2 * ((ε - 1) * f) +
          algebraMap (RatFunc k) F RatFunc.X ^ 2 * f := by ring
    rw [this]; exact add_mem hε.1.2 hfx
  have hall : ∀ W' : Place k F, W'.1.comap (algebraMap (RatFunc k) F) =
      W.1.comap (algebraMap (RatFunc k) F) →
        ε * f ∈ W'.1 ∧ algebraMap (RatFunc k) F RatFunc.X ^ 2 * (ε * f) ∈ W'.1 := by
    intro W' hW'
    by_cases h : W' = W
    · subst h; exact ⟨hW1, hW2⟩
    · exact hε.2 W' h hW'
  by_cases hinf : LiesOverInfty W
  · rw [baseRes_of_liesOverInfty hinf]
    exact resInfty_trace_eq_zero_of_forall_mem
      (fun W' hW' => hall W' (comap_eq_of_liesOverInfty hW' hinf))
  · obtain ⟨p, hp, hirr, hWp⟩ := not_not.mp ((not_congr (liesOverInfty_iff_thm W)).mp hinf)
    rw [baseRes_of_liesOver hp hirr hWp]
    exact res_trace_eq_zero_of_forall_mem hp hirr
      (fun W' hW' => (hall W' (comap_eq_of_liesOver hp hirr hW' hWp)).1)

theorem placeResidue_dx_div_self_eq_one_of_integral [IsAlgClosed k] (V : Place k F) {t : F} (ht : IsUnif V t)
    (hgood : ∀ W : Place k F, W.1.comap (algebraMap (RatFunc k) F) =
      V.1.comap (algebraMap (RatFunc k) F) → W ≠ V → W.1.valuation t = 1)
    (hfin : ∀ p : k[X], p.Monic → Irreducible p → LiesOver V p →
      ordAt p (Algebra.norm (RatFunc k) t) = 1)
    (hinf : LiesOverInfty V → ((Algebra.norm (RatFunc k) t).denom.natDegree : ℤ) -
      (Algebra.norm (RatFunc k) t).num.natDegree = 1) :
    placeResidue V (dx k F t / t) = 1 := by
  have ht0 : t ≠ 0 := ht.1
  have hN0 : Algebra.norm (RatFunc k) t ≠ 0 := Algebra.norm_ne_zero_iff.mpr ht0
  by_cases hV : LiesOverInfty V
  · have hsum := sum_placeResidue_liesOverInfty (k := k) (F := F) (dx k F t / t)
    rw [norm_trace_logDeriv t ht0, resInfty_dlog_thm hN0, hinf hV, Int.cast_one] at hsum
    rw [Finset.sum_eq_single_of_mem V (by rw [Set.Finite.mem_toFinset]; exact hV)] at hsum
    · exact hsum
    · intro W hW hWV
      have hW' : LiesOverInfty W := by rw [Set.Finite.mem_toFinset] at hW; exact hW
      exact resF_dlog_unit_eq_zero W (hgood W (comap_eq_of_liesOverInfty hW' hV) hWV)
  · obtain ⟨p, hp, hirr, hVp⟩ := not_not.mp ((not_congr (liesOverInfty_iff_thm V)).mp hV)
    have hsum := sum_placeResidue_liesOver hp hirr (dx k F t / t)
    have hdeg : p.natDegree = 1 :=
      Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible k hirr)
    rw [norm_trace_logDeriv t ht0, res_dlog_thm hp hirr hN0, hfin p hp hirr hVp, hdeg] at hsum
    rw [Finset.sum_eq_single_of_mem V (by rw [Set.Finite.mem_toFinset]; exact hVp)] at hsum
    · rw [hsum]; simp
    · intro W hW hWV
      have hW' : LiesOver W p := by rw [Set.Finite.mem_toFinset] at hW; exact hW
      exact resF_dlog_unit_eq_zero W (hgood W (comap_eq_of_liesOver hp hirr hW' hVp) hWV)

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
