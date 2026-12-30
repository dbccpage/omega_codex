import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.FunctionFieldComparison.Divisors
import Gln.AnabelianGeometry.Foundations.Curves.Curves.FunctionFieldComparison.CurveStructure
import Gln.AnabelianGeometry.Foundations.Curves.Curves.FunctionFieldComparison.KaehlerDifferentials

namespace PadicSections
namespace K
namespace FunctionFieldComparison

open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

section

variable {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem place_uniformizer_valuation_pos {V : Place k F} {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht.1)

theorem place_ord_mul (V : Place k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord V (f * g) = ord V f + ord V g := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have h := (w63_Ord k F).1
  have e1 := (h V t f ht hf).1
  have e2 := (h V t g ht hg).1
  have e3 := (h V t (f * g) ht (mul_ne_zero hf hg)).1
  rw [map_mul, e1, e2, ← zpow_add₀ (place_uniformizer_valuation_pos ht).ne'] at e3
  exact (zpow_right_injective₀ (place_uniformizer_valuation_pos ht) ht.2.1.ne e3).symm

theorem ordw_eq_ord_add_ordw_one₂ (V : Place k F) {f : F} (hf : f ≠ 0) : formOrder₂ V f = ord V f + formOrder₂ V (1 : F) := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have h := (w63_Ord k F).1
  have hd := dx_ne_zero_of_uniformiser V ht
  rw [(h V t f ht hf).2, (h V t 1 ht one_ne_zero).2, div_eq_mul_one_div f]
  exact place_ord_mul V hf (one_div_ne_zero hd)

variable (k F) in
noncomputable def DivisorOfDx : Dv k F :=
  Finsupp.ofSupportFinite (fun V => formOrder₂ V (1 : F)) ((w63_Ord k F).2.1 1).2

theorem divisorOfDx_apply (V : Place k F) : DivisorOfDx k F V = formOrder₂ V (1 : F) := rfl

theorem divisorOfDx_deg : deg (DivisorOfDx k F) = 2 * (gen k F : ℤ) - 2 := by
  rw [← ((riemannRochTheorem_holds k F 0).2.2.2 1 one_ne_zero).2]
  have hs : (Function.support fun V : Place k F => formOrder₂ V (1 : F)) ⊆
      ((DivisorOfDx k F).support : Set (Place k F)) := by
    intro V hV
    rw [Finset.mem_coe, Finsupp.mem_support_iff, divisorOfDx_apply]
    exact hV
  rw [finsum_eq_finset_sum_of_support_subset _ hs]
  simp only [deg, Finsupp.sum, divisorOfDx_apply]

theorem WW_eq_LL_divisorOfDx_sub (D : Dv k F) : WW D = LL (DivisorOfDx k F - D) := by
  ext f
  by_cases hf : f = 0
  · simp [WW, LL, hf]
  · simp only [WW, LL, Set.mem_setOf_eq, hf, false_or, Finsupp.coe_sub, Pi.sub_apply, divisorOfDx_apply]
    refine forall_congr' fun V => ?_
    rw [ordw_eq_ord_add_ordw_one₂ V hf]
    omega

end

section

variable {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem genus_eq_of_isGenus {g : ℕ} (hd : HasDiscreteRationalPlaces k F) (hg : B.IsGenus k F g) : gen k F = g := by
  have := eq_genus_of_isRiemannGenus (isGenus_comparison hd hg)
  omega

theorem riemannRoch_divisorOfDx (D : Dv k F) :
    (dm k (LL D) : ℤ) - dm k (LL (DivisorOfDx k F - D)) = deg D + 1 - gen k F := by
  rw [← WW_eq_LL_divisorOfDx_sub]
  exact (riemannRochTheorem_holds k F D).2.2.1

theorem formIn_dx_iff_neg_divisorOfDx_le (hΩ : Module.finrank F Ω[F⁄k] = 1) (hd : HasDiscreteRationalPlaces k F) (E : Dv k F) :
    O.FormIn E (KaehlerDifferential.D k F (RatFuncVariable k F)) ↔ -(DivisorOfDx k F) ≤ E := by
  have hO := (w63_Ord k F).1
  constructor
  · intro h
    intro V
    obtain ⟨t, ht⟩ := hd.1 V
    have ht3 : IsUnif (V : Place k F) t :=
      ⟨fun h0 => B.Voc_unif_ne_zero V ht (by rw [h0, map_zero]), ht.1, ht.2⟩
    obtain ⟨c, hc, hv⟩ := h V t ht
    change _ = c • KaehlerDifferential.D k F t at hc
    have hdx := dx_ne_zero_of_uniformiser (V : Place k F) ht3
    have hc1 : c * dx k F t = 1 := by
      have := congrArg (DifferentialDivDx k F) hc
      rw [differentialDivDx_D, dx_ratFuncVariable, map_smul, differentialDivDx_D, smul_eq_mul] at this
      exact this.symm
    have hc' : c = 1 / dx k F t := eq_one_div_of_mul_eq_one_left hc1
    have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hc1
    have e1 := (hO V t c ht3 hc0).1
    have e2 : ord V c = DivisorOfDx k F V := by
      rw [divisorOfDx_apply, (hO V t 1 ht3 one_ne_zero).2, hc']
    rw [e1, e2] at hv
    have := (zpow_le_zpow_iff_right_of_lt_one₀ (place_uniformizer_valuation_pos ht3) ht3.2.1).1 hv
    rw [Finsupp.neg_apply]
    omega
  · intro h
    have h2 : ∀ W : Place k F, -E W ≤ formOrder₂ W (1 : F) := fun W => by
      have := h W
      rw [Finsupp.neg_apply, divisorOfDx_apply] at this
      omega
    intro V t ht
    have ht3 : IsUnif (V : Place k F) t :=
      ⟨fun h0 => B.Voc_unif_ne_zero V ht (by rw [h0, map_zero]), ht.1, ht.2⟩
    have hdx := dx_ne_zero_of_uniformiser (V : Place k F) ht3
    refine ⟨1 / dx k F t, ?_, ?_⟩
    · show _ = (1 / dx k F t) • KaehlerDifferential.D k F t
      rw [kaehlerD_eq_dx_smul hΩ t, smul_smul, one_div_mul_cancel hdx, one_smul]
    · rw [(hO V t _ ht3 (one_div_ne_zero hdx)).1, ← (hO V t 1 ht3 one_ne_zero).2]
      apply (zpow_le_zpow_iff_right_of_lt_one₀ (place_uniformizer_valuation_pos ht3) ht3.2.1).2
      exact h2 V

end

def RiemannRochCanonicalCharZero : Prop := ∀ (k F : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F],
  B.IsFunField k F → ∀ g : ℕ, B.IsGenus k F g → ∃ (K : B.HDiv k F) (ω : KaehlerDifferential k F),
    ω ≠ 0 ∧ (∀ E : B.HDiv k F, O.FormIn E ω ↔ -K ≤ E) ∧ B.HDiv.deg K = 2 * (g : ℤ) - 2 ∧
    ∀ D : B.HDiv k F,
      (Module.finrank k (B.LSp D) : ℤ) - Module.finrank k (B.LSp (K - D)) = B.HDiv.deg D + 1 - g

theorem riemann_roch_canonical_charZero (hB : PadicSections.V.CurveBasicProperties.{0}) : RiemannRochCanonicalCharZero := by
  intro k F _ _ _ _ _ h g hg
  have hd := hasDiscreteRationalPlaces_of_isAlgClosed hB h
  have hΩ := (hB k F h).2.2.2.2.2.2
  let _ := RatFuncAlgebra₃ k F h
  have _ := ratFuncAlgebra_finiteDimensional k F h
  have _ := ratFuncAlgebra_isScalarTower k F h
  have hgen := genus_eq_of_isGenus hd hg
  refine ⟨DivisorOfDx k F, KaehlerDifferential.D k F (RatFuncVariable k F), kaehlerD_ratFuncVariable_ne_zero, fun E => formIn_dx_iff_neg_divisorOfDx_le hΩ hd E, ?_,
    fun D => ?_⟩
  · exact (deg_eq_deg_of_rationalPlaces hd _).trans (by rw [divisorOfDx_deg, hgen])
  · rw [riemannRochSpace_finrank_comparison hd, riemannRochSpace_finrank_comparison hd, deg_eq_deg_of_rationalPlaces hd, ← hgen]
    exact riemannRoch_divisorOfDx D

end FunctionFieldComparison
end K
end PadicSections
