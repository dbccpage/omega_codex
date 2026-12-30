import Gln.ForMathlib.CommutativeAlgebra.Localization.AdjoinInverse
import Gln.ForMathlib.CommutativeAlgebra.Submodule.Powers
import Gln.ForMathlib.Valuation.Ball

open Filter Set

namespace Submodule

variable {F S : Type*} [CommRing F] [CommRing S] [Algebra F S]
  {Ψ : ℕ → Submodule F S} {U : Submodule F S} {a a' : S} {c c' : ℕ}

variable (Ψ) in
structure IsAlgebraFiltration : Prop where
  one_le (n) : 1 ≤ Ψ n
  mul_le (n n') : Ψ n * Ψ n' ≤ Ψ (n + n')

theorem isAlgebraFiltration_pow (hU : 1 ≤ U) : IsAlgebraFiltration (U ^ ·) :=
  ⟨one_le_pow_of_one_le' hU, fun _ _ ↦ (pow_add ..).ge⟩

namespace IsAlgebraFiltration

variable (h : IsAlgebraFiltration Ψ)
include h

theorem mono : Monotone Ψ :=
  monotone_nat_of_le_succ fun _ ↦ (le_mul_of_one_le_right' (h.one_le 1)).trans (h.mul_le ..)

theorem pow_le (n l : ℕ) : Ψ n ^ l ≤ Ψ (n * l) := by
  induction l with
  | zero => exact h.one_le _
  | succ l ih => grw [pow_succ, ih, h.mul_le, mul_add_one]

theorem one_mem (c : ℕ) : 1 ∈ Ψ c := Submodule.one_le.1 (h.one_le c)

theorem mul_mem (ha : a ∈ Ψ c) (ha' : a' ∈ Ψ c') : a * a' ∈ Ψ (c + c') :=
  h.mul_le c c' (mul_mem_mul ha ha')

theorem eventually_mem (ha : a ∈ Algebra.adjoin F (⋃ c, (Ψ c : Set S))) :
    ∀ᶠ c in atTop, a ∈ Ψ c := by
  have large {a : S} {c : ℕ} (ha : a ∈ Ψ c) : ∀ᶠ c in atTop, a ∈ Ψ c :=
    eventually_atTop.2 ⟨c, fun _ le => h.mono le ha⟩
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact large (mem_iUnion.1 ha).choose_spec
  | algebraMap t => exact large (h.one_le 0 (algebraMap_mem t))
  | add a a' _ _ ha ha' => filter_upwards [ha, ha'] with c using add_mem
  | mul a a' _ _ ha ha' => exact large (h.mul_mem ha.exists.choose_spec ha'.exists.choose_spec)

theorem span (E : Type) [Field E] [Algebra E S] :
    IsAlgebraFiltration fun c ↦ span E (Ψ c : Set S) where
  one_le c := Submodule.one_le.2 (subset_span (h.one_mem c))
  mul_le _ _ := (span_mul_span ..).trans_le (span_mono (mul_subset_iff.2 fun _ ha _ ↦ h.mul_mem ha))

end Submodule.IsAlgebraFiltration

namespace FunctionField

theorem exists_isUnit_mul_mem_adjoin {F S : Type} [Field F] [Field S] [Algebra F S] {s : Set S}
    (top : IntermediateField.adjoin F s = ⊤) (a : S) :
    ∃ d ∈ Algebra.adjoin F s, IsUnit d ∧ a * d ∈ Algebra.adjoin F s := by
  obtain ⟨r, hr, d, hd, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (top.ge (trivial : a ∈ _))
  obtain rfl | ne := eq_or_ne d 0
  · exact ⟨1, by simp⟩
  · exact ⟨d, hd, ne.isUnit, by simpa [ne]⟩

end FunctionField
