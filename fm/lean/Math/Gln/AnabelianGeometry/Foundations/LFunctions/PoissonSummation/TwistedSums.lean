import Gln.AnabelianGeometry.Foundations.LFunctions.PoissonSummation.RiemannRochSpace
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.PrimitiveMultiplicativeCharacter
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.PrincipalDivisorValues

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def uniformizerScaledFamily (pi : B.HPlace ka K → Kˣ) (E : B.HDiv ka K) (a : K) : B.HPlace ka K → K :=
  fun V => a * (pi V : K) ^ (E V)

theorem isIntegralOnSupport_uniformizerScaledFamily {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) (f E : B.HDiv ka K)
    {a : K} (ha : B.InL E a) : isIntegralOnSupport f (uniformizerScaledFamily pi E a) := by
  intro V _
  rw [← V.1.valuation_le_one_iff]
  have h := ha V _ (hpi V)
  have hv0 := B.Voc_unif_ne_zero V (hpi V)
  simp only [uniformizerScaledFamily, map_mul, map_zpow₀]
  calc V.1.valuation a * V.1.valuation (pi V : K) ^ (E V)
      ≤ V.1.valuation (pi V : K) ^ (-(E V)) * V.1.valuation (pi V : K) ^ (E V) := mul_le_mul_left h _
    _ = 1 := by rw [← zpow_add₀ hv0, neg_add_cancel, zpow_zero]

theorem valuation_uniformizerScaledFamily_eq_one_iff {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) (E : B.HDiv ka K) {a : K} (ha0 : a ≠ 0)
    (V : B.HPlace ka K) :
    V.1.valuation (uniformizerScaledFamily pi E a V) = 1 ↔ chosenDivisor (ka := ka) a V = -(E V) := by
  have hv0 := B.Voc_unif_ne_zero V (hpi V)
  have hdiv := isDivOf_chosenDivisor hd ha0 V _ (hpi V)
  simp only [uniformizerScaledFamily, map_mul, map_zpow₀, hdiv, ← zpow_add₀ hv0]
  rw [← zpow_zero (V.1.valuation (pi V : K)), valuation_unif_zpow_inj₃ (hpi V)]
  omega

theorem isUnit_reduce_uniformizerScaledFamily_iff {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) {f : B.HDiv ka K} (hf : 0 ≤ f)
    (hf0 : f ≠ 0) (E : B.HDiv ka K) {a : K} (ha : B.InL E a) :
    IsUnit (reduceModDivisor f (uniformizerScaledFamily pi E a)) ↔ a ≠ 0 ∧ ∀ V ∈ f.support, chosenDivisor (ka := ka) a V = -(E V) := by
  have hint := isIntegralOnSupport_uniformizerScaledFamily hpi f E ha
  have hloc : ∀ w : f.support, IsUnit (reduceModDivisor f (uniformizerScaledFamily pi E a) w) ↔
      w.1.1.valuation (uniformizerScaledFamily pi E a w.1) = 1 := by
    intro w
    have h1 : 1 ≤ (f w.1).toNat := by
      have h2 := hf w.1; have h3 := Finsupp.mem_support_iff.1 w.2
      rw [Finsupp.zero_apply] at h2; omega
    simp only [reduceModDivisor, dif_pos (hint w.1 w.2)]
    exact ⟨fun h => (ValuationSubring.valuation_eq_one_iff _ _).1 (isUnit_of_isUnit_mk_maximalIdeal_pow h1 _ h),
      fun h => ((ValuationSubring.valuation_eq_one_iff _ ⟨_, hint w.1 w.2⟩).2 h).map _⟩
  rw [Pi.isUnit_iff]
  constructor
  · intro h
    have ha0 : a ≠ 0 := by
      intro h0
      obtain ⟨V, hV⟩ := Finsupp.support_nonempty_iff.2 hf0
      have := (hloc ⟨V, hV⟩).1 (h ⟨V, hV⟩)
      simp [uniformizerScaledFamily, h0] at this
    exact ⟨ha0, fun V hV => (valuation_uniformizerScaledFamily_eq_one_iff hpi hd E ha0 V).1 ((hloc ⟨V, hV⟩).1 (h ⟨V, hV⟩))⟩
  · rintro ⟨ha0, hx⟩ w
    exact (hloc w).2 ((valuation_uniformizerScaledFamily_eq_one_iff hpi hd E ha0 w.1).2 (hx w.1 w.2))

theorem character_constantIdele_eq_one {Rm : Type} [CommMonoid Rm] {f : B.HDiv ka K} {ch : Ide ka K →* Rmˣ}
    (hP : PrD f ch) (a : Kˣ) : ch (constantIdele a) = 1 := by
  unfold constantIdele
  split_ifs with h
  · exact hP.1.2.2.1 _ ⟨a, fun _ => rfl⟩
  · exact map_one ch

theorem divisorQuotientUnitChar_uniformizerScaledFamily {Rm : Type} [CommGroup Rm] {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) {f : B.HDiv ka K} (hf0 : f ≠ 0)
    {ch : Ide ka K →* Rmˣ} (hP : PrD f ch) (E : B.HDiv ka K) {a : K} (ha : B.InL E a)
    (hx : IsUnit (reduceModDivisor f (uniformizerScaledFamily pi E a))) :
    divisorQuotientUnitChar hP.1.1 (fun V => ⟨_, hpi V⟩) ch hP.1.2.2.2 hx.unit = (ch (piE pi (chosenDivisor (ka := ka) a)))⁻¹ := by
  have hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t := fun V => ⟨_, hpi V⟩
  obtain ⟨ha0, hex⟩ := (isUnit_reduce_uniformizerScaledFamily_iff hpi hd hP.1.1 hf0 E ha).1 hx
  set a' : Kˣ := Units.mk0 a ha0
  have hdiv : B.IsDivOf ka K (a' : K) (chosenDivisor (ka := ka) a) := isDivOf_chosenDivisor hd ha0
  set x := unitPartIdele pi a' (chosenDivisor (ka := ka) a) with hxdef
  have hxU : x ∈ UnitIdelesOneModDivisor (0 : B.HDiv ka K) := by
    refine mem_UD_iff.2 ⟨fun v => valuation_unitPartIdele hpi hdiv hu v, fun v => ?_⟩
    rw [Finsupp.zero_apply]
    exact og_zero_of_mem (sub_mem ((v.1.valuation_le_one_iff _).1
      (le_of_eq (valuation_unitPartIdele hpi hdiv hu v))) v.1.one_mem)
  have he : hx.unit = unitIdeleReduction f ⟨x, hxU⟩ := by
    ext1
    rw [IsUnit.unit_spec, unitIdeleReduction_val₂]
    refine reduceModDivisor_congr fun V hV => ?_
    simp only [ideleComponentFamily, hxdef, unitPartIdele_apply hdiv hu, uniformizerScaledFamily, hex V hV, Units.val_mul, a',
      Units.val_mk0, Units.val_zpow_eq_zpow_val, zpow_neg, inv_inv]
  rw [he, divisorQuotientUnitChar_U]
  have h1 : ch (piE pi (chosenDivisor (ka := ka) a)) = (ch x)⁻¹ := by
    rw [hxdef]; unfold unitPartIdele
    rw [map_mul, character_constantIdele_eq_one hP, one_mul, map_inv, inv_inv]
  rw [h1, inv_inv]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
