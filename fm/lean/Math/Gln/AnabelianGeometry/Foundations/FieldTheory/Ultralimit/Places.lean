import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.EventualGenusHypotheses
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.BoundedDegreeSubfield
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.Poles.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField
namespace LimitPlacesAE

open UltraproductMembership UltraproductValuationSubring UltraproductCommonPole UltraproductPoleCombination LimitPlaceSurjectivity

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] {S : IntermediateField (UP U k) (UP U L)}

theorem genus_at {g : ℤ} (hs : EventualGenusHypotheses (k := k) (L := L) U g) (i : ℕ) :
    ∃ n : ℕ, B.IsGenus (k i) (L i) (n : ℤ) := by
  have := (hs.1 i).1
  exact K.exists_isGenus_of_isFunField (k i) (L i) (hs.1 i).2

theorem a1 {g : ℤ} (hs : EventualGenusHypotheses (k := k) (L := L) U g) : A1 (k := k) (L := L) U := by
  have hF : ∀ i, (∀ c : k i, functionDegree₂ (k i) (L i) (algebraMap (k i) (L i) c) = 0) ∧
      (∀ a b : L i, functionDegree₂ (k i) (L i) (a + b) ≤ functionDegree₂ (k i) (L i) a + functionDegree₂ (k i) (L i) b) ∧
      (∀ a b : L i, functionDegree₂ (k i) (L i) (a * b) ≤ functionDegree₂ (k i) (L i) a + functionDegree₂ (k i) (L i) b) ∧
      (∀ a : L i, functionDegree₂ (k i) (L i) a⁻¹ = functionDegree₂ (k i) (L i) a) := by
    intro i
    obtain ⟨n, hn⟩ := genus_at hs i
    exact fdegFacts_of_deg_poleDivisor (K := k i) (F := L i) (n : ℤ) (fdeg_eq_deg_poleDivisor (K := k i) (F := L i) (n : ℤ))
      (hs.1 i).1 (hs.1 i).2 hn
  have halg : ∀ c : UP U k, algebraMap (UP U k) (UP U L) c ∈ BoundedDegreeClasses (k := k) U := by
    intro c
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨fun i => algebraMap (k i) (L i) (c i), (ringUltraproduct_algebraMap_mk c).symm, 0,
      Filter.Eventually.of_forall fun i => ((hF i).1 (c i)).le⟩
  have hbin : ∀ (op : ∀ i, L i → L i → L i),
      (∀ i a b, functionDegree₂ (k i) (L i) (op i a b) ≤ functionDegree₂ (k i) (L i) a + functionDegree₂ (k i) (L i) b) →
      ∀ f h : ∀ i, L i, (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), functionDegree₂ (k i) (L i) (f i) ≤ N) →
      (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), functionDegree₂ (k i) (L i) (h i) ≤ N) →
      ∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), functionDegree₂ (k i) (L i) (op i (f i) (h i)) ≤ N := by
    rintro op hop f h ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N + M, ?_⟩
    filter_upwards [hN, hM] with i h1 h2
    exact (hop i _ _).trans (Nat.add_le_add h1 h2)
  refine ⟨{ carrier := BoundedDegreeClasses (k := k) U, mul_mem' := ?_, add_mem' := ?_, algebraMap_mem' := halg, inv_mem' := ?_ }, rfl⟩
  · rintro _ _ ⟨f, rfl, hf⟩ ⟨h, rfl, hh⟩
    exact ⟨f * h, map_mul _ _ _, hbin (fun _ a b => a * b) (fun i => (hF i).2.2.1) f h hf hh⟩
  · rintro _ _ ⟨f, rfl, hf⟩ ⟨h, rfl, hh⟩
    exact ⟨f + h, map_add _ _ _, hbin (fun _ a b => a + b) (fun i => (hF i).2.1) f h hf hh⟩
  · rintro _ ⟨f, rfl, N, hN⟩
    refine ⟨fun i => (f i)⁻¹, (ultraproduct_inv_mk f).symm, N, ?_⟩
    filter_upwards [hN] with i h1
    rw [(hF i).2.2.2]; exact h1

def OnePoleAE (U : Ultrafilter ℕ) (k L : ℕ → Type) [∀ i, Field (k i)] [∀ i, Field (L i)]
    [∀ i, Algebra (k i) (L i)] (N : ℕ) : Prop :=
  ∀ᶠ i in (U : Filter ℕ), ∀ Q : B.HPlace (k i) (L i), ∃ f : L i, f ∉ Q.1 ∧
    (∀ P : B.HPlace (k i) (L i), P ≠ Q → f ∈ P.1) ∧ functionDegree₂ (k i) (L i) f ≤ N

theorem exists_sep (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) {N : ℕ} (h1 : OnePoleAE U k L N)
    (Q : ∀ i, B.HPlace (k i) (L i)) :
    ∃ x : S, x ∉ PlaceSequenceValuationSubring hS Q ∧ ∀ P : ∀ i, B.HPlace (k i) (L i),
      (∀ᶠ i in (U : Filter ℕ), P i ≠ Q i) → x ∈ PlaceSequenceValuationSubring hS P := by
  have hex : ∀ᶠ i in (U : Filter ℕ), ∃ f : L i, f ∉ (Q i).1 ∧
      (∀ P : B.HPlace (k i) (L i), P ≠ Q i → f ∈ P.1) ∧ functionDegree₂ (k i) (L i) f ≤ N := by
    filter_upwards [h1] with i hi
    exact hi (Q i)
  obtain ⟨f, hf⟩ := choose_ae _ hex
  obtain ⟨x, hx⟩ := exists_of_bdd (U := U) hS (f := f) (N := N)
    (by filter_upwards [hf] with i hi; exact hi.2.2)
  refine ⟨x, ?_, fun P hP => ?_⟩
  · rw [mem_limitValuationSubring_iff hS Q x hx.symm]
    intro h
    obtain ⟨i, hi, hi'⟩ := (h.and hf).exists
    exact hi'.1 hi
  · rw [mem_limitValuationSubring_iff hS P x hx.symm]
    filter_upwards [hP, hf] with i hi hi'
    exact hi'.2.1 (P i) hi

theorem limitValuationSubring_ne_top (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) {N : ℕ} (h1 : OnePoleAE U k L N)
    (Q : ∀ i, B.HPlace (k i) (L i)) : PlaceSequenceValuationSubring hS Q ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, -⟩ := exists_sep hS h1 Q
  exact hx (h ▸ ValuationSubring.mem_top x)

def ultralimitPlaceOfSequenceAE (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) {N : ℕ} (h1 : OnePoleAE U k L N)
    (P : ∀ i, B.HPlace (k i) (L i)) : B.HPlace (UP U k) S :=
  ⟨PlaceSequenceValuationSubring hS P, alg_mem hS P, limitValuationSubring_ne_top hS h1 P⟩

theorem limitPlace_eq_iff (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) {N : ℕ} (h1 : OnePoleAE U k L N)
    (P Q : ∀ i, B.HPlace (k i) (L i)) :
    ultralimitPlaceOfSequenceAE hS h1 P = ultralimitPlaceOfSequenceAE hS h1 Q ↔ ∀ᶠ i in (U : Filter ℕ), P i = Q i := by
  constructor
  · intro h
    by_contra hc
    have hne : ∀ᶠ i in (U : Filter ℕ), P i ≠ Q i := U.eventually_not.2 hc
    obtain ⟨x, hx, hP⟩ := exists_sep hS h1 Q
    have h2 : x ∈ PlaceSequenceValuationSubring hS P := hP P hne
    have h3 : PlaceSequenceValuationSubring hS P = PlaceSequenceValuationSubring hS Q := congrArg Subtype.val h
    exact hx (h3 ▸ h2)
  · intro h
    apply Subtype.ext
    show PlaceSequenceValuationSubring hS P = PlaceSequenceValuationSubring hS Q
    ext x
    obtain ⟨f, hf⟩ := rep (U := U) (x : UP U L)
    rw [mem_limitValuationSubring_iff hS P x hf, mem_limitValuationSubring_iff hS Q x hf]
    constructor
    · intro h'
      filter_upwards [h, h'] with i a b
      rwa [← a]
    · intro h'
      filter_upwards [h, h'] with i a b
      rwa [a]

end LimitPlacesAE
end UltralimitFunctionField
end G
end PadicSections
