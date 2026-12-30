import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Reduction

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem not_isUnit_adjoin_transcendental (k F : Type) [Field k] [Field F] [Algebra k F] (x : F)
    (hx : Transcendental k x) :
    ¬ IsUnit (⟨x, Algebra.self_mem_adjoin_singleton k x⟩ : (Algebra.adjoin k {x}).toSubring) := by
  intro hu
  obtain ⟨⟨y, hy⟩, e⟩ := isUnit_iff_exists_inv.mp hu
  have e' : x * y = 1 := congrArg Subtype.val e
  rw [Subalgebra.mem_toSubring, Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨p, rfl⟩ := hy
  apply hx
  refine ⟨X * p - 1, ?_, ?_⟩
  · intro h0
    have := congrArg (Polynomial.coeff · 0) h0
    simp at this
  · simpa using sub_eq_zero.mpr e'

theorem funFieldHasPlace_holds : PadicSections.G.FunFieldHasPlace := by
  intro k F _ _ _ hF
  obtain ⟨x, hx, -⟩ := hF.2.1
  set A : Subring F := (Algebra.adjoin k {x}).toSubring
  let xa : A := ⟨x, Algebra.self_mem_adjoin_singleton k x⟩
  have hI : Ideal.span {xa} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact not_isUnit_adjoin_transcendental k F x hx
  obtain ⟨B, hAB, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {xa}) hI
  have hxB : x ∈ B.nonunits := hsub ⟨xa, Ideal.subset_span rfl, rfl⟩
  refine ⟨⟨B, fun c => hAB (Subalgebra.algebraMap_mem _ c), ?_⟩⟩
  rintro rfl
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (isAlgebraic_zero)
  rw [ValuationSubring.mem_nonunits_iff] at hxB
  have h1 : (⊤ : ValuationSubring F).valuation x⁻¹ ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).mpr (ValuationSubring.mem_top _)
  have h2 : (⊤ : ValuationSubring F).valuation (x * x⁻¹) < 1 := by
    rw [map_mul]
    calc _ ≤ (⊤ : ValuationSubring F).valuation x * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hxB
  rw [mul_inv_cancel₀ hx0, map_one] at h2
  exact lt_irrefl _ h2
