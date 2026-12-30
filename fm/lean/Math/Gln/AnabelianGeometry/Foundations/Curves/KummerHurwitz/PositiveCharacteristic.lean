import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.CanonicalDegree
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.LocalDifferentials
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.KernelAndOrders
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.CoefficientOrder
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.ComponentRegularity

namespace PadicSections
namespace G

open B PadicSections.O

section
variable {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field E] [Algebra F E]
  [Algebra k E] [IsScalarTower k F E]

theorem one_le_kummerRamificationIdx {l : ℕ} (hl : l.Prime) (hlk : (l : k) ≠ 0) {f : F} {y : E}
    (hy : y ^ l = algebraMap F E f) (hadj : IntermediateField.adjoin F {y} = ⊤) {D : HDiv k F}
    (W : HPlace k E) :
    1 ≤ KummerRamificationIdx hl hy hadj (D := D) W ∧ ((KummerRamificationIdx hl hy hadj (D := D) W : ℕ) : k) ≠ 0 := by
  unfold KummerRamificationIdx
  split_ifs
  · simp
  · exact ⟨hl.one_lt.le, hlk⟩

variable (hF : IsFunField k F) (hE : IsFunField k E) {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) {f : F} (hf : ∀ b : F, b ^ l ≠ f) {y : E} (hy : y ^ l = algebraMap F E f)
    (hadj : IntermediateField.adjoin F {y} = ⊤) {D : HDiv k F} (hD : IsDivOf k F f D)

include hF hE hl hlk hf hy hadj hD

theorem kummer_hurwitz_formula_charP (p : ℕ) [CharP k p] (hp : p.Prime) (s : Finset (HPlace k F))
    (hs : ∀ P, P ∈ s ↔ ¬ (l : ℤ) ∣ D P) (g0 gE : ℕ) (hg0 : IsGenus k F (g0 : ℤ))
    (hgE : IsGenus k E (gE : ℤ)) :
    2 * (gE : ℤ) - 2 = l * (2 * (g0 : ℤ) - 2) + ((l : ℤ) - 1) * s.card := by
  obtain ⟨-, hUF, hDF, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, hUE, hDE, -, hinf, -, -⟩ := PadicSections.V.CBaseT_base k E hE
  have hDIF : PadicSections.Z.DerivIntegralOfIntegralOn k F := PadicSections.Y.derivIntegralOfIntegral_holds p k F hp hF
  have hDIE : PadicSections.Z.DerivIntegralOfIntegralOn k E := PadicSections.Y.derivIntegralOfIntegral_holds p k E hp hE
  have hDtF : PadicSections.Z.DUniformizerNeZeroOn k F := PadicSections.Y.uniformizer_differential_ne_zero_universe_zero p k F hp hF
  have hDtE : PadicSections.Z.DUniformizerNeZeroOn k E := PadicSections.Y.uniformizer_differential_ne_zero_universe_zero p k E hp hE
  have hSpF : PadicSections.Z.FormsSpannedByDUniformizerOn k F := PadicSections.Z.formsSpannedByDUniformizerImplication_holds.{0} p (PadicSections.K.frobenius_uniformizerPowersSpan_holds p) k F hp hF
  have hSpE : PadicSections.Z.FormsSpannedByDUniformizerOn k E := PadicSections.Z.formsSpannedByDUniformizerImplication_holds.{0} p (PadicSections.K.frobenius_uniformizerPowersSpan_holds p) k E hp hE
  obtain ⟨KF, ωF, hωF0, hωF, hdegF, -⟩ := PadicSections.V.riemannRoch_form_divisor k F hF g0 hg0
  obtain ⟨KE, ωE, hωE0, hωE, hdegE, -⟩ := PadicSections.V.riemannRoch_form_divisor k E hE gE hgE
  have hZF : FormDivIs ωF KF := fun E' => (hωF E').trans neg_le_iff_add_nonneg'
  have hZE : FormDivIs ωE KE := fun E' => (hωE E').trans neg_le_iff_add_nonneg'
  obtain ⟨c, hc⟩ := PadicSections.G.formsOneDimensional_holds p k E hp hE ωE hωE0 (pull E ωF)
  have key : ∀ W : HPlace k E, c ≠ 0 ∧ PadicSections.V.PlaceOrder₂ W c =
      (KummerRamificationIdx hl hy hadj (D := D) W : ℤ) * KF (KummerPlaceBelow hl.pos hy hadj W) +
        ((KummerRamificationIdx hl hy hadj (D := D) W : ℤ) - 1) - KE W := by
    intro W
    set V := KummerPlaceBelow hl.pos hy hadj W
    set e := KummerRamificationIdx hl hy hadj (D := D) W
    obtain ⟨he1, hek⟩ := one_le_kummerRamificationIdx hl hlk hy hadj (D := D) W
    obtain ⟨t, ht⟩ := hUF V
    obtain ⟨s0, hs0⟩ := hUE W
    obtain ⟨u, hu⟩ := hSpF V t ht ωF
    have hu0 : u ≠ 0 := by rintro rfl; exact hωF0 (by rw [hu, zero_smul])
    have huo := BOrdRegOutB_ord hUF hDF hDIF hDtF hZF ht hu hu0
    obtain ⟨w, hw⟩ := hSpE W s0 hs0 ωE
    have hw0 : w ≠ 0 := by rintro rfl; exact hωE0 (by rw [hw, zero_smul])
    have hwo := BOrdRegOutB_ord hUE hDE hDIE hDtE hZE hs0 hw hw0
    have ht0 : t ≠ 0 := PadicSections.V.ne_zero_of_isUnif₁₄ ht
    have htE0 : algebraMap F E t ≠ 0 := (map_ne_zero _).2 ht0
    have hte : PadicSections.V.PlaceOrder₂ W (algebraMap F E t) = (e : ℤ) := by
      rw [ord_algebraMap_eq_kummerRamificationIdx_mul hF hE hl hlk hf hy hadj hD W ht0, PadicSections.V.placeOrder_of_isUnif hUF hDF ht, mul_one]
    obtain ⟨h, hh0, hdt, hho⟩ := exists_differential_eq_smul_ord_eq hUE hDE hDIE hs0 htE0 he1 hte hek
    have hpull : pull E ωF = (algebraMap F E u * h) • dd (k := k) s0 := by
      rw [hu, LinearMap.map_smul]
      change u • KaehlerDifferential.map k k F E (KaehlerDifferential.D k F t) = _
      rw [KaehlerDifferential.map_D, ← algebraMap_smul E u]
      change algebraMap F E u • dd (k := k) (algebraMap F E t) = _
      rw [hdt, smul_smul]
    have hcw : pull E ωF = (c * w) • dd (k := k) s0 := by rw [hc, hw, smul_smul]
    have heq := BOrdRegOutA_coef (hDtE W s0 hs0) hcw hpull
    have huE0 : algebraMap F E u ≠ 0 := (map_ne_zero _).2 hu0
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [zero_mul] at heq; exact mul_ne_zero huE0 hh0 heq.symm
    refine ⟨hc0, ?_⟩
    have h1 := congrArg (PadicSections.V.PlaceOrder₂ W) heq
    rw [PadicSections.V.placeOrder_mul₂ hUE hDE hc0 hw0, PadicSections.V.placeOrder_mul₂ hUE hDE huE0 hh0,
      ord_algebraMap_eq_kummerRamificationIdx_mul hF hE hl hlk hf hy hadj hD W hu0, hho, hwo, huo] at h1
    linarith
  obtain ⟨W1⟩ := (inferInstance : Nonempty (HPlace k E))
  have hdeg := kummer_canonical_degree_of_ord_eq hF hE hl hlk hf hy hadj hD KF KE s hs (key W1).1 (fun W => (key W).2)
  rw [hdegF, hdegE] at hdeg
  exact hdeg

end

end G
end PadicSections
