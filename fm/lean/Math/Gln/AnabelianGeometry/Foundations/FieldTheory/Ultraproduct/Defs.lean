import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable (U : Ultrafilter ℕ)

def eventuallyZeroIdeal (R : ℕ → Type) [∀ i, CommRing (R i)] : Ideal (∀ i, R i) where
  carrier := {f | ∀ᶠ i in (U : Filter ℕ), f i = 0}
  zero_mem' := Filter.Eventually.of_forall fun _ => rfl
  add_mem' := fun {a b} ha hb => by
    filter_upwards [ha, hb] with i h1 h2
    simp [h1, h2]
  smul_mem' := fun c a ha => by
    filter_upwards [ha] with i h1
    simp [h1]

theorem eventuallyZeroIdeal_isMaximal (R : ℕ → Type) [∀ i, Field (R i)] : (eventuallyZeroIdeal U R).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hJ hxU hxJ => ?_⟩
  · have : ∀ᶠ i in (U : Filter ℕ), (1 : ∀ i, R i) i = 0 := h
    obtain ⟨i, hi⟩ := this.exists
    exact one_ne_zero hi
  · have hx : ¬ ∀ᶠ i in (U : Filter ℕ), x i = 0 := hxU
    have hx' : ∀ᶠ i in (U : Filter ℕ), x i ≠ 0 := by
      simpa [Filter.not_eventually, Ultrafilter.frequently_iff_eventually] using hx
    classical
    let y : ∀ i, R i := fun i => (x i)⁻¹
    have h1 : (1 : ∀ i, R i) - y * x ∈ eventuallyZeroIdeal U R := by
      show ∀ᶠ i in (U : Filter ℕ), ((1 : ∀ i, R i) - y * x) i = 0
      filter_upwards [hx'] with i hi
      simp [y, inv_mul_cancel₀ hi]
    have h2 : y * x ∈ J := J.mul_mem_left y hxJ
    have : (1 : ∀ i, R i) = ((1 : ∀ i, R i) - y * x) + y * x := by ring
    rw [this]
    exact J.add_mem (hJ h1) h2

abbrev UP (R : ℕ → Type) [∀ i, CommRing (R i)] : Type := (∀ i, R i) ⧸ eventuallyZeroIdeal U R

abbrev mk {R : ℕ → Type} [∀ i, CommRing (R i)] (f : ∀ i, R i) : UP U R :=
  Ideal.Quotient.mk (eventuallyZeroIdeal U R) f

instance instFieldUltraproduct (R : ℕ → Type) [∀ i, Field (R i)] : Field (UP U R) :=
  haveI := eventuallyZeroIdeal_isMaximal U R
  Ideal.Quotient.field _

variable {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)] [∀ i, Algebra (k i) (L i)]

def piMap : (∀ i, k i) →+* (∀ i, L i) := RingHom.pi fun i => (algebraMap (k i) (L i)).comp (Pi.evalRingHom k i)

theorem piMap_null : eventuallyZeroIdeal U k ≤ (eventuallyZeroIdeal U L).comap (piMap (k := k) (L := L)) := by
  intro f hf
  show ∀ᶠ i in (U : Filter ℕ), (piMap (k := k) (L := L) f) i = 0
  filter_upwards [hf] with i hi
  show algebraMap (k i) (L i) (f i) = 0
  rw [hi, map_zero]

instance instAlgebraUltraproduct : Algebra (UP U k) (UP U L) :=
  (Ideal.quotientMap (eventuallyZeroIdeal U L) (piMap (k := k) (L := L)) (piMap_null U)).toAlgebra

def functionDegree₂ (K F : Type) [Field K] [Field F] [Algebra K F] (f : F) : ℕ :=
  Module.finrank (IntermediateField.adjoin K {f}) F

def BoundedDegreeClasses : Set (UP U L) :=
  {x | ∃ f : ∀ i, L i, mk U f = x ∧ ∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), functionDegree₂ (k i) (L i) (f i) ≤ N}

end UltralimitFunctionField
end G
end PadicSections
