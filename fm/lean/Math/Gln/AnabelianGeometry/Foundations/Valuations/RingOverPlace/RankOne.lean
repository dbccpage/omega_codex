import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.ArchimedeanAlgebraicExtension
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.AlgebraicValuationBounds
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem exists_pow_mem_span_of_mem_maximalIdeal {L A : Type} [Field L] [Field A] [Algebra L A] [Algebra.IsAlgebraic L A]
    (V : ValuationSubring L) (O : ValuationSubring A) (hO : O.comap (algebraMap L A) = V) (t : L)
    (ht : ∀ a : L, a ≠ 0 → ∃ k : ℤ, V.valuation a = V.valuation t ^ k) :
    ∀ x : O, x ≠ 0 → ∀ y ∈ IsLocalRing.maximalIdeal O, ∃ n : ℕ, y ^ n ∈ Ideal.span {x} := by
  have hW : ∀ a : L, algebraMap L A a ∈ O ↔ a ∈ V := fun a => by
    rw [← hO, ValuationSubring.mem_comap]
  have harch := PadicSections.K.ArchimedeanValueGroup.arch V O hW t ht
  intro x hx y hy
  have hxE : (x : A) ≠ 0 := fun h => hx (Subtype.ext h)
  have hy1 : O.valuation (y : A) < 1 := (ValuationSubring.valuation_lt_one_iff O y).1 hy
  obtain ⟨n, hn⟩ := harch _ _ hy1 ((Valuation.ne_zero_iff _).2 hxE)
  have hle : O.valuation ((y : A) ^ n / x) ≤ 1 := by
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hn.le zero_le
  refine ⟨n, ?_⟩
  rw [Ideal.mem_span_singleton']
  refine ⟨⟨(y : A) ^ n / x, O.mem_of_valuation_le_one _ hle⟩, Subtype.ext ?_⟩
  simp [div_mul_cancel₀ _ hxE]

theorem algebraMap_mem_of_comap_eq_place {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Algebra k A] [IsScalarTower k L A] (O : ValuationSubring A) (z : HPlace k L)
    (hz : O.comap (algebraMap L A) = z.1) : ∀ c : k, algebraMap k A c ∈ O := by
  intro c
  rw [IsScalarTower.algebraMap_apply k L A]
  have : algebraMap k L c ∈ O.comap (algebraMap L A) := by rw [hz]; exact z.2.1 c
  exact this

theorem isClosedEquicharValuedField_of_comap_eq (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Algebra k A] [IsScalarTower k L A] (hk : IsAlgClosed k) (hL : IsFunField k L)
    (hA : IsAlgClosed A) (halg : Algebra.IsAlgebraic L A) (O : ValuationSubring A)
    (z : HPlace k L) (hz : O.comap (algebraMap L A) = z.1) : IsClosedEquicharRankOneValuedField A O := by
  have hkO := algebraMap_mem_of_comap_eq_place O z hz
  have hne : O ≠ ⊤ := by
    rintro rfl
    apply z.2.2
    rw [← hz]
    ext a
    simp
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k L hL).2.1 z
  have hval : ∀ a : L, a ≠ 0 → ∃ n : ℤ, z.1.valuation a = z.1.valuation t ^ n := by
    intro a ha
    obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base k L hL).2.2.1 a ha
    exact ⟨D z, hD z t ht⟩
  refine ⟨hA, hne, PadicSections.H.isAlgClosed_residueField_valuationSubring₆ O, exists_pow_mem_span_of_mem_maximalIdeal z.1 O hz t hval, ?_⟩
  let f : k →+* IsLocalRing.ResidueField O :=
    (IsLocalRing.residue O).comp ((algebraMap k A).codRestrict O hkO)
  letI := f.toAlgebra
  rw [← Algebra.ringChar_eq k A, ← Algebra.ringChar_eq k (IsLocalRing.ResidueField O)]

end G
end PadicSections
