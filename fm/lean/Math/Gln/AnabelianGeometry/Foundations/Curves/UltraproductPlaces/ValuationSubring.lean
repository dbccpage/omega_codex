import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPlaces.Membership

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField
namespace UltraproductValuationSubring

open UltraproductMembership

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] {S : IntermediateField (UP U k) (UP U L)}

def PlaceSequenceValuationSubring (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (P : ∀ i, B.HPlace (k i) (L i)) :
    ValuationSubring S where
  carrier := {x | (x : UP U L) ∈ limitPlaceSet (U := U) P}
  mul_mem' := by
    intro x y hx hy
    obtain ⟨f, hf⟩ := rep (U := U) (x : UP U L)
    obtain ⟨f', hf'⟩ := rep (U := U) (y : UP U L)
    have h : mk U (f * f') = ((x * y : S) : UP U L) := by rw [mk_mul, hf, hf']; rfl
    rw [Set.mem_ofPred_eq, mem_limitPlaceSet_iff hS P _ h]
    rw [Set.mem_ofPred_eq, mem_limitPlaceSet_iff hS P _ hf] at hx
    rw [Set.mem_ofPred_eq, mem_limitPlaceSet_iff hS P _ hf'] at hy
    filter_upwards [hx, hy] with i a b
    exact (P i).1.mul_mem _ _ a b
  one_mem' := by
    have h : mk U (1 : ∀ i, L i) = ((1 : S) : UP U L) := by rw [mk_one]; rfl
    rw [Set.mem_ofPred_eq, mem_limitPlaceSet_iff hS P _ h]
    exact Filter.Eventually.of_forall fun i => (P i).1.one_mem
  add_mem' := by
    intro x y hx hy
    obtain ⟨f, hf⟩ := rep (U := U) (x : UP U L)
    obtain ⟨f', hf'⟩ := rep (U := U) (y : UP U L)
    have h : mk U (f + f') = ((x + y : S) : UP U L) := by rw [mk_add, hf, hf']; rfl
    rw [Set.mem_ofPred_eq, mem_limitPlaceSet_iff hS P _ h]
    rw [Set.mem_ofPred_eq, mem_limitPlaceSet_iff hS P _ hf] at hx
    rw [Set.mem_ofPred_eq, mem_limitPlaceSet_iff hS P _ hf'] at hy
    filter_upwards [hx, hy] with i a b
    exact (P i).1.add_mem _ _ a b
  zero_mem' := by
    have h : mk U (0 : ∀ i, L i) = ((0 : S) : UP U L) := by rw [mk_zero]; rfl
    rw [Set.mem_ofPred_eq, mem_limitPlaceSet_iff hS P _ h]
    exact Filter.Eventually.of_forall fun i => (P i).1.zero_mem
  neg_mem' := by
    intro x hx
    obtain ⟨f, hf⟩ := rep (U := U) (x : UP U L)
    have h : mk U (-f) = ((-x : S) : UP U L) := by rw [mk_neg, hf]; rfl
    rw [Set.mem_ofPred_eq, mem_limitPlaceSet_iff hS P _ h]
    rw [Set.mem_ofPred_eq, mem_limitPlaceSet_iff hS P _ hf] at hx
    filter_upwards [hx] with i a
    exact (P i).1.neg_mem _ a
  mem_or_inv_mem' := by
    intro x
    obtain ⟨f, hf⟩ := rep (U := U) (x : UP U L)
    have h : mk U (fun i => (f i)⁻¹) = ((x⁻¹ : S) : UP U L) := by
      rw [mk_inv, hf, IntermediateField.coe_inv]
    rcases U.em (fun i => f i ∈ (P i).1) with h1 | h1
    · left
      show (x : UP U L) ∈ limitPlaceSet (U := U) P
      rw [mem_limitPlaceSet_iff hS P _ hf]; exact h1
    · right
      show ((x⁻¹ : S) : UP U L) ∈ limitPlaceSet (U := U) P
      rw [mem_limitPlaceSet_iff hS P _ h]
      filter_upwards [h1] with i a
      exact ((P i).1.mem_or_inv_mem (f i)).resolve_left a

theorem mem_limitValuationSubring (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (P : ∀ i, B.HPlace (k i) (L i)) (x : S) :
    x ∈ PlaceSequenceValuationSubring hS P ↔ (x : UP U L) ∈ limitPlaceSet (U := U) P := Iff.rfl

theorem mem_limitValuationSubring_iff (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (P : ∀ i, B.HPlace (k i) (L i))
    (x : S) {f : ∀ i, L i} (hf : mk U f = (x : UP U L)) :
    x ∈ PlaceSequenceValuationSubring hS P ↔ ∀ᶠ i in (U : Filter ℕ), f i ∈ (P i).1 := mem_limitPlaceSet_iff hS P x hf

theorem alg_mem (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (P : ∀ i, B.HPlace (k i) (L i))
    (c : UP U k) : algebraMap (UP U k) S c ∈ PlaceSequenceValuationSubring hS P := by
  obtain ⟨a, rfl⟩ := rep (U := U) c
  rw [mem_limitValuationSubring_iff hS P _ (coe_algebraMap_mk (S := S) a).symm]
  exact Filter.Eventually.of_forall fun i => (P i).2.1 (a i)

def OnePoleAt (k L : ℕ → Type) [∀ i, Field (k i)] [∀ i, Field (L i)] [∀ i, Algebra (k i) (L i)]
    (N : ℕ) : Prop :=
  ∀ i (Q : B.HPlace (k i) (L i)), ∃ f : L i, f ∉ Q.1 ∧ (∀ P : B.HPlace (k i) (L i), P ≠ Q → f ∈ P.1) ∧
    functionDegree₂ (k i) (L i) f ≤ N

theorem exists_sep (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) {N : ℕ} (h1 : OnePoleAt k L N)
    (Q : ∀ i, B.HPlace (k i) (L i)) :
    ∃ x : S, x ∉ PlaceSequenceValuationSubring hS Q ∧ ∀ P : ∀ i, B.HPlace (k i) (L i),
      (∀ᶠ i in (U : Filter ℕ), P i ≠ Q i) → x ∈ PlaceSequenceValuationSubring hS P := by
  choose f hf1 hf2 hf3 using fun i => h1 i (Q i)
  obtain ⟨x, hx⟩ := exists_of_bdd (U := U) hS (f := f) (N := N) (Filter.Eventually.of_forall hf3)
  refine ⟨x, ?_, fun P hP => ?_⟩
  · rw [mem_limitValuationSubring_iff hS Q x hx.symm]
    intro h
    obtain ⟨i, hi⟩ := h.exists
    exact hf1 i hi
  · rw [mem_limitValuationSubring_iff hS P x hx.symm]
    filter_upwards [hP] with i hi
    exact hf2 i (P i) hi

theorem limitValuationSubring_ne_top₂ (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) {N : ℕ} (h1 : OnePoleAt k L N)
    (Q : ∀ i, B.HPlace (k i) (L i)) : PlaceSequenceValuationSubring hS Q ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, -⟩ := exists_sep hS h1 Q
  exact hx (h ▸ ValuationSubring.mem_top x)

def ultraproductPlaceOfSequence (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) {N : ℕ} (h1 : OnePoleAt k L N)
    (P : ∀ i, B.HPlace (k i) (L i)) : B.HPlace (UP U k) S :=
  ⟨PlaceSequenceValuationSubring hS P, alg_mem hS P, limitValuationSubring_ne_top₂ hS h1 P⟩

theorem limitPlace_eq_iff₂ (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) {N : ℕ} (h1 : OnePoleAt k L N)
    (P Q : ∀ i, B.HPlace (k i) (L i)) :
    ultraproductPlaceOfSequence hS h1 P = ultraproductPlaceOfSequence hS h1 Q ↔ ∀ᶠ i in (U : Filter ℕ), P i = Q i := by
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

end UltraproductValuationSubring
end UltralimitFunctionField
end G
end PadicSections
