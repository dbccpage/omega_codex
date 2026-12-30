import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InfinitelyManyCentres.Backward
import Gln.AnabelianGeometry.Foundations.Curves.PoleNumbers.PoleOrderDivisors

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem mem_valuationSubring_of_isIntegral_subalgebra₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}
    (w : ValuationSubring Ω) (A : Subalgebra L Ω) (hA : (A : Set Ω) ⊆ w) (b : Ω) (hb : IsIntegral A b) :
    b ∈ w := by
  have : IsIntegral w b := by
    obtain ⟨q, hq, hq0⟩ := hb
    let φ : A →+* w := (A.val.toRingHom).codRestrict w.toSubring (fun a => hA a.2)
    exact ⟨q.map φ, hq.map _, by rw [Polynomial.eval₂_map]; exact hq0⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := w) (K := Ω)).1 this
  rw [← hy]; exact y.2

theorem exists_etale_coordinate {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hDe2 : DerivationStatementTwo) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC0 : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (V : C.CurvePlace₂) : ∃ τ : C.F, IsEtaleParameter C (k0 K k Ω) V τ := by
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  by_cases hV : C.IsRationalPointOver (k0 K k Ω) V
  · obtain ⟨⟨t, htF, htU⟩, -⟩ := hV
    have h0 : C.vl V t = 0 := Cv.placeValue_eq_of_valuation_sub_lt_one (by simpa using htU.1)
    exact ⟨t, htF, (V.1.valuation_le_one_iff _).1 (le_of_lt htU.1), by rw [h0]; simpa using htU⟩
  · have hG : C.IsGenericPointOver (k0 K k Ω) V := by
      by_contra hng
      apply hV
      refine (placeDivisorSecondStatement_holds p K k Ω hp hU C hC0 _ V).2 fun f hf hfV => ?_
      have ha := ((genericValuesStatement_holds p K k Ω hp hU C hC0 (k0 K k Ω)).2 V).2.2.1 hng _
        (placeValue_mem_ptF C _ V f (Subfield.subset_closure (Or.inl hf)) hfV)
      exact PadicSections.G.BaseAlgebraicClosureImage.mem_of_int _ hk0.1 ha.isIntegral
    exact ⟨Δ.t₀, coordinateParameterAtGenericPoint_holds hDe2 p K k Ω hp hU C hC0 Δ V hG⟩

end PadicSections.G
