import Gln.ForMathlib.CommutativeAlgebra.IntegralExtension.Basic
import Gln.ForMathlib.Valuation.IntegralClosure.Basic
import Gln.ForMathlib.Valuation.LocalAt
import Gln.ForMathlib.Valuation.Place.Chevalley
import Gln.ForMathlib.Valuation.ZariskiRiemann.Compact

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K] {O : ValuationSubring K} {x : K}

theorem ValuationSubring.isDiscreteValuationRing_of_ne_top [IsNoetherianRing O] (ne_top : O ≠ ⊤) :
    IsDiscreteValuationRing O where
  not_a_field' eq_bot := by
    have field : IsField O := IsLocalRing.isField_iff_maximalIdeal_eq.2 eq_bot
    refine ne_top (top_unique fun x _ ↦ ?_)
    obtain ⟨a, rfl⟩ : ∃ a : O, algebraMap O K a = x :=
      IsFractionRing.surjective_iff_isField.2 field x
    exact a.2

theorem FunctionField.exists_coe_localAt_eq_and_notMem {B : Subalgebra k K} [IsFractionRing B K]
    [IsIntegrallyClosed B] [IsNoetherianRing B] (hx : x ∉ B) :
    ∃ O : ValuationSubring K, (localAt B O : Set K) = O ∧ x ∉ O := by
  let N : Submodule B K := 1
  let D (y : K) : Ideal B := (⊥ : Submodule B _).colon {N.mkQ y}
  have mem_D {s y} : s ∈ D y ↔ s * y ∈ B := by
    simp [D, N, Submodule.mem_colon_singleton, ← Submodule.Quotient.mk_smul, Subalgebra.smul_def]
  obtain ⟨P, associated, le : D x ≤ P⟩ :=
    exists_le_isAssociatedPrime_of_isNoetherianRing B (N.mkQ x) (by simpa [N])
  obtain ⟨prime, g, rfl⟩ : P.IsPrime ∧ ∃ g, P = D g := by
    simpa only [isAssociatedPrime_iff, N.mkQ_surjective.exists] using associated
  obtain ⟨O, subset, eq⟩ := exists_eq_centre (D g)
  have clears {s} (hs : s ∈ B) : s * g ∈ B ↔ O.valuation s < 1 := by
    rw [← mem_centre subset (a := ⟨s, hs⟩), ← eq, mem_D]
  have mem_localAt (y) (hy : y ∈ O) : y ∈ localAt B O := by
    by_contra notMem
    let I := Submodule.map (Algebra.linearMap B K) (D y)
    have keeps : ∀ s ∈ I, g • s ∈ I := by
      rintro _ ⟨⟨s, mem⟩, hs, rfl⟩
      have cleared : s * y ∈ B := mem_D.1 hs
      have s_lt : O.valuation s < 1 :=
        (O.valuation_le_one ⟨s, subset mem⟩).lt_of_ne fun unit ↦ notMem ⟨s, mem, unit, cleared⟩
      have mul_lt : O.valuation (s * y) < 1 := by
        simpa using mul_lt_one_of_lt_of_le s_lt (O.valuation_le_one ⟨y, hy⟩)
      have product : s * g * y ∈ B := mul_right_comm s y g ▸ (clears cleared).2 mul_lt
      exact ⟨⟨s * g, (clears mem).2 s_lt⟩, mem_D.2 product, mul_comm ..⟩
    have ne : I ≠ ⊥ :=
      have ⟨s, mem, unit, cleared⟩ : y ∈ localAt B ⊤ := (localAt_top_eq_top_iff.2 ‹_›).ge trivial
      I.ne_bot_iff.2
        ⟨s, ⟨⟨s, mem⟩, mem_D.2 cleared, rfl⟩, ValuationSubring.ne_zero_of_valuation_eq_one unit⟩
    have integral : IsIntegral B g :=
      isIntegral_of_smul_mem_submodule I ne ((IsNoetherian.noetherian _).map _) g keeps
    obtain ⟨b, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral integral
    simpa using clears B.one_mem
  refine ⟨O, (dominates_localAt subset).subset.antisymm mem_localAt, fun mem : x ∈ O ↦ ?_⟩
  obtain ⟨s, hs, unit : O.valuation s = 1, cleared : s * x ∈ B⟩ := mem_localAt x mem
  have denominator : ⟨s, hs⟩ ∈ D g := le (mem_D.2 cleared)
  exact (notMem_centre subset).2 unit (eq.le denominator)
