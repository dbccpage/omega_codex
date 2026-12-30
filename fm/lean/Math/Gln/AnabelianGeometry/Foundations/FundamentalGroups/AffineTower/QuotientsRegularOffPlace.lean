import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.EqualFieldAutomorphisms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.FunctionWithOnePole
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteOverRational

noncomputable section

namespace PadicSections
namespace G
namespace QuotientRegularOffPlace

open B

theorem memW {R T : Type} [CommRing R] [Field T] [Algebra R T] (W : ValuationSubring T)
    (hR : ∀ r : R, algebraMap R T r ∈ W) {x : T} (hx : IsIntegral R x) : x ∈ W := by
  have hv := Valuation.valuationSubring.integers W.valuation
  have hL : ∀ c : R, algebraMap R T c ∈ W.valuation.valuationSubring := by
    intro c
    rw [W.valuationSubring_valuation]
    exact hR c
  let φ : R →+* W.valuation.valuationSubring :=
    (algebraMap R T).codRestrict W.valuation.valuationSubring.toSubring hL
  have hi : IsIntegral W.valuation.valuationSubring x := by
    have := IsIntegral.map_of_comp_eq φ (RingHom.id T) (by ext c; rfl) hx
    simpa using this
  have := hv.mem_of_integral hi
  rw [Valuation.mem_integer_iff] at this
  exact (W.valuation_le_one_iff x).1 this

theorem core {k L T : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field T] [Algebra L T]
    [Algebra.IsAlgebraic L T] (hF : IsFunField k L) (P : HPlace k L) (t : T) :
    ∃ q : T, q ≠ 0 ∧ ∀ W : ValuationSubring T, W ≠ ⊤ →
      (∀ c : k, algebraMap L T (algebraMap k L c) ∈ W) → W.comap (algebraMap L T) ≠ P.1 →
      q ∈ W ∧ q * t ∈ W := by
  obtain ⟨f, hfP, hfV⟩ := absPowerPole_exists k L hF P
  have hft : Transcendental k f := by
    intro halg
    obtain ⟨c, hc⟩ := hF.2.2 f halg
    exact hfP (hc ▸ P.2.1 c)
  have hb : IsTranscendenceBasis k ![f] := by
    apply AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
      (algebraicIndependent_iff_transcendental.mpr hft)
    rw [KummerReductionSourceData.trdeg_eq_one_of_isFunField₂ hF]; simp
  let _ : Algebra k T := ((algebraMap L T).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hbT := hb.algebraMap_comp (A := T)
  set Rs := Algebra.adjoin k (Set.range (algebraMap L T ∘ ![f])) with hRs
  have halg : Algebra.IsAlgebraic Rs T := hbT.isAlgebraic
  obtain ⟨y, hy0, hyi⟩ := (halg.isAlgebraic t).exists_integral_multiple
  refine ⟨(y : T), fun h => hy0 (Subtype.ext h), ?_⟩
  intro W hW hc hP
  have : Algebra.IsIntegral L T := inferInstance
  let V : HPlace k L := ⟨W.comap (algebraMap L T), fun c => hc c, fun h => hW (valuationSubring_eq_top_of_comap_eq_top₂ W h)⟩
  have hfW : algebraMap L T f ∈ W := by
    by_contra hn
    exact hP (congrArg Subtype.val (hfV V hn))
  let Wk : Subalgebra k T :=
    { W.toSubring with algebraMap_mem' := fun c => hc c }
  have hle : Rs ≤ Wk := by
    rw [hRs, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exact hfW
  have hRW : ∀ r : Rs, algebraMap Rs T r ∈ W := fun r => hle r.2
  refine ⟨hRW y, ?_⟩
  have := memW W hRW hyi
  rwa [Algebra.smul_def] at this

end QuotientRegularOffPlace
end G
end PadicSections
