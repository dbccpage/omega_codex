import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.ValuationLemmas
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.ClassRules

noncomputable section

namespace PadicSections
namespace G

open UltralimitFunctionField

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

theorem intermediateField_ultraproduct_coe_zpow {S : IntermediateField (UP U k) (UP U L)} (x : S) (m : ℤ) :
    ((x ^ m : S) : UP U L) = (x : UP U L) ^ m := by
  rw [← IntermediateField.algebraMap_apply, map_zpow₀, IntermediateField.algebraMap_apply]

theorem mk_mem_limit_place_iff {P : ∀ i, B.HPlace (k i) (L i)} {h : ∀ i, L i}
    (hy : mk U h ∈ BoundedDegreeClasses (k := k) U) :
    mk U h ∈ limitPlaceSet (U := U) P ↔ ∀ᶠ i in (U : Filter ℕ), h i ∈ (P i).1 := by
  constructor
  · rintro ⟨f, hf, -, hP⟩
    filter_upwards [ultraproduct_mk_eq_mk_iff₂.1 hf, hP] with i h1 h2
    rwa [← h1]
  · intro hP
    obtain ⟨f, hf, N, hN⟩ := hy
    refine ⟨f, hf, ⟨N, hN⟩, ?_⟩
    filter_upwards [ultraproduct_mk_eq_mk_iff₂.1 hf, hP] with i h1 h2
    rwa [h1]

variable {S : IntermediateField (UP U k) (UP U L)}
  {pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S}

theorem mem_limitPlace_iff (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (hA : A3 S pl)
    (Q : ∀ i, B.HPlace (k i) (L i)) (x : S) {h : ∀ i, L i} (hx : mk U h = (x : UP U L)) :
    x ∈ (pl Q).1 ↔ ∀ᶠ i in (U : Filter ℕ), h i ∈ (Q i).1 := by
  rw [hA.1 Q x, ← hx]
  refine mk_mem_limit_place_iff ?_
  rw [hx, ← hS]; exact x.2

theorem ultraproduct_mk_ne_zero {R : ℕ → Type} [∀ i, Field (R i)] {f : ∀ i, R i}
    (hf : ∀ᶠ i in (U : Filter ℕ), f i ≠ 0) : mk U f ≠ 0 := by
  intro h0
  rw [← map_zero (Ideal.Quotient.mk (eventuallyZeroIdeal U R))] at h0
  obtain ⟨i, h1, h2⟩ := ((ultraproduct_mk_eq_mk_iff₂.1 h0).and hf).exists
  exact h2 h1

def boundedDegreeSeqElement (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (f : ∀ i, L i) (N : ℕ)
    (hN : ∀ i, functionDegree₂ (k i) (L i) (f i) ≤ N) : S :=
  ⟨mk U f, by rw [← SetLike.mem_coe, hS]; exact ⟨f, rfl, N, Filter.Eventually.of_forall hN⟩⟩

theorem mul_zpow_iff (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (hA : A3 S pl)
    (Q : ∀ i, B.HPlace (k i) (L i)) (x t : S) {h u : ∀ i, L i}
    (hx : mk U h = (x : UP U L)) (ht : mk U u = (t : UP U L)) (m : ℤ) :
    x * t ^ m ∈ (pl Q).1 ↔ ∀ᶠ i in (U : Filter ℕ), h i * u i ^ m ∈ (Q i).1 := by
  refine mem_limitPlace_iff hS hA Q _ ?_
  rw [IntermediateField.coe_mul, intermediateField_ultraproduct_coe_zpow, ← hx, ← ht, ← ultraproduct_mk_zpow, ← ultraproduct_mk_mul₂]

theorem uniformizer_limit_place (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (hA : A3 S pl)
    (Q : ∀ i, B.HPlace (k i) (L i)) (t : S) {u : ∀ i, L i} (ht : mk U u = (t : UP U L))
    (hu : ∀ i, B.IsUnif (Q i) (u i)) : B.IsUnif (pl Q) t := by
  have hu0 : ∀ i, u i ≠ 0 := fun i => uniformizer_ne_zero₆ (hu i)
  have ht0 : t ≠ 0 := by
    intro h0
    have : (t : UP U L) = 0 := by rw [h0]; rfl
    exact ultraproduct_mk_ne_zero (Filter.Eventually.of_forall hu0) (ht.trans this)
  have hui : ∀ i, u i ∈ (Q i).1 ∧ (u i)⁻¹ ∉ (Q i).1 := fun i =>
    (valuation_lt_one_iff_mem_and_inv_not_mem₅ (Q i).1 (hu0 i)).1 (hu i).1
  refine ⟨(valuation_lt_one_iff_mem_and_inv_not_mem₅ _ ht0).2 ⟨?_, ?_⟩, ?_⟩
  · exact (mem_limitPlace_iff hS hA Q t ht).2 (Filter.Eventually.of_forall fun i => (hui i).1)
  · intro hm
    have hinv : mk U (fun i => (u i)⁻¹) = ((t⁻¹ : S) : UP U L) := by
      rw [IntermediateField.coe_inv, ultraproduct_mk_inv, ht]
    obtain ⟨i, hi⟩ := ((mem_limitPlace_iff hS hA Q _ hinv).1 hm).exists
    exact (hui i).2 hi
  · intro a ha
    by_cases ha0 : a = 0
    · rw [ha0, map_zero]; exact bot_le
    obtain ⟨h, hh⟩ := ultraproduct_exists_mk_eq (U := U) (a : UP U L)
    obtain ⟨ha1, ha2⟩ := (valuation_lt_one_iff_mem_and_inv_not_mem₅ _ ha0).1 ha
    have e1 := (mem_limitPlace_iff hS hA Q a hh).1 ha1
    have hinv : mk U (fun i => (h i)⁻¹) = ((a⁻¹ : S) : UP U L) := by
      rw [IntermediateField.coe_inv, ultraproduct_mk_inv, hh]
    have e2 : ∀ᶠ i in (U : Filter ℕ), (h i)⁻¹ ∉ (Q i).1 :=
      Ultrafilter.eventually_not.2 fun hc => ha2 ((mem_limitPlace_iff hS hA Q _ hinv).2 hc)
    rw [valuation_le_iff_mul_inv_mem₃ _ ht0, ← zpow_neg_one, mul_zpow_iff hS hA Q a t hh ht]
    filter_upwards [e1, e2] with i h1 h2
    have hi0 : h i ≠ 0 := by
      intro hz; apply h2; rw [hz, inv_zero]; exact (Q i).1.zero_mem
    have hlt : (Q i).1.valuation (h i) < 1 := (valuation_lt_one_iff_mem_and_inv_not_mem₅ _ hi0).2 ⟨h1, h2⟩
    rw [zpow_neg_one, ← valuation_le_iff_mul_inv_mem₃ _ (hu0 i)]
    exact (hu i).2 _ hlt

end G
end PadicSections
