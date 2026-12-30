import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField
namespace UltraproductMembership

variable {U : Ultrafilter ℕ}

theorem mk_eq_iff {R : ℕ → Type} [∀ i, CommRing (R i)] (f f' : ∀ i, R i) :
    mk U f = mk U f' ↔ ∀ᶠ i in (U : Filter ℕ), f i = f' i := by
  rw [Ideal.Quotient.eq]
  change (∀ᶠ i in (U : Filter ℕ), (f - f') i = 0) ↔ _
  simp only [Pi.sub_apply, sub_eq_zero]

theorem mk_eq_zero_iff {R : ℕ → Type} [∀ i, CommRing (R i)] (f : ∀ i, R i) :
    mk U f = 0 ↔ ∀ᶠ i in (U : Filter ℕ), f i = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]; rfl

theorem mk_mul {R : ℕ → Type} [∀ i, CommRing (R i)] (f f' : ∀ i, R i) :
    mk U (f * f') = mk U f * mk U f' := map_mul _ f f'

theorem mk_add {R : ℕ → Type} [∀ i, CommRing (R i)] (f f' : ∀ i, R i) :
    mk U (f + f') = mk U f + mk U f' := map_add _ f f'

theorem mk_neg {R : ℕ → Type} [∀ i, CommRing (R i)] (f : ∀ i, R i) :
    mk U (-f) = -mk U f := map_neg _ f

theorem mk_one {R : ℕ → Type} [∀ i, CommRing (R i)] : mk U (1 : ∀ i, R i) = 1 := map_one _

theorem mk_zero {R : ℕ → Type} [∀ i, CommRing (R i)] : mk U (0 : ∀ i, R i) = 0 := map_zero _

theorem mk_pow {R : ℕ → Type} [∀ i, CommRing (R i)] (f : ∀ i, R i) (n : ℕ) :
    mk U (f ^ n) = mk U f ^ n := map_pow _ f n

theorem mk_inv {L : ℕ → Type} [∀ i, Field (L i)] (f : ∀ i, L i) :
    mk U (fun i => (f i)⁻¹) = (mk U f)⁻¹ := by
  by_cases h : mk U f = 0
  · rw [h, inv_zero, mk_eq_zero_iff]
    filter_upwards [(mk_eq_zero_iff f).1 h] with i hi
    simp [hi]
  · have hne : ∀ᶠ i in (U : Filter ℕ), f i ≠ 0 :=
      U.eventually_not.2 (mt (mk_eq_zero_iff (U := U) f).2 h)
    have h1 : mk U f * mk U (fun i => (f i)⁻¹) = 1 := by
      rw [← mk_mul, ← mk_one, mk_eq_iff]
      filter_upwards [hne] with i hi
      simp [hi]
    exact (inv_eq_of_mul_eq_one_right h1).symm

theorem ne_zero_iff {L : ℕ → Type} [∀ i, Field (L i)] (f : ∀ i, L i) :
    mk U f ≠ 0 ↔ ∀ᶠ i in (U : Filter ℕ), f i ≠ 0 := by
  rw [Ne, mk_eq_zero_iff, ← U.eventually_not]

variable {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)] [∀ i, Algebra (k i) (L i)]
  {S : IntermediateField (UP U k) (UP U L)}

theorem coe_algebraMap_mk (c : ∀ i, k i) :
    ((algebraMap (UP U k) S (mk U c) : S) : UP U L) =
      mk U (fun i => algebraMap (k i) (L i) (c i)) := rfl

theorem rep (x : UP U L) : ∃ f : ∀ i, L i, mk U f = x := Ideal.Quotient.mk_surjective x

theorem rep_bdd (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (x : S) {f : ∀ i, L i}
    (hf : mk U f = (x : UP U L)) :
    ∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), functionDegree₂ (k i) (L i) (f i) ≤ N := by
  have hx : (x : UP U L) ∈ BoundedDegreeClasses (k := k) U := by rw [← hS]; exact x.2
  obtain ⟨f', hf', N, hN⟩ := hx
  refine ⟨N, ?_⟩
  have : ∀ᶠ i in (U : Filter ℕ), f' i = f i := (mk_eq_iff f' f).1 (hf'.trans hf.symm)
  filter_upwards [this, hN] with i h1 h2
  rw [← h1]; exact h2

theorem exists_of_bdd (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) {f : ∀ i, L i} {N : ℕ}
    (hN : ∀ᶠ i in (U : Filter ℕ), functionDegree₂ (k i) (L i) (f i) ≤ N) :
    ∃ x : S, (x : UP U L) = mk U f := by
  have : mk U f ∈ (S : Set (UP U L)) := by rw [hS]; exact ⟨f, rfl, N, hN⟩
  exact ⟨⟨_, this⟩, rfl⟩

theorem mem_limitPlaceSet_iff (hS : (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U) (P : ∀ i, B.HPlace (k i) (L i))
    (x : S) {f : ∀ i, L i} (hf : mk U f = (x : UP U L)) :
    (x : UP U L) ∈ limitPlaceSet (U := U) P ↔ ∀ᶠ i in (U : Filter ℕ), f i ∈ (P i).1 := by
  constructor
  · rintro ⟨f', hf', -, h⟩
    have : ∀ᶠ i in (U : Filter ℕ), f' i = f i := (mk_eq_iff f' f).1 (hf'.trans hf.symm)
    filter_upwards [this, h] with i h1 h2
    rwa [← h1]
  · intro h
    obtain ⟨N, hN⟩ := rep_bdd hS x hf
    exact ⟨f, hf, ⟨N, hN⟩, h⟩

end UltraproductMembership
end UltralimitFunctionField
end G
end PadicSections
