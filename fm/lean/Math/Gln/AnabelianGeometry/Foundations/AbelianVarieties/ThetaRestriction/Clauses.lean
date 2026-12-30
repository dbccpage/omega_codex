import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Clauses₂

def zZ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (T : ThetaVarietyData K Ω)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (n : ℕ) (A Y : T.M) : C.Dv :=
  n • (C.κ + (i Y : C.Dv) + C.pnt C.inf) + (i A : C.Dv)

def ThetaProductFormula : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (L : IntermediateField K Ω) (n : ℕ) (A : T.M) (f : T.M → Ω)
    (e : C.CurvePlace₂ → T.M), C.IsJacobianData (k0 K k Ω) T Φ d η i → IsAlgClosedFiniteTrdeg L → 2 ≤ n → T.IsFixedOverSubfield L A → f ∈ T.Sec L n A →
    (∀ V : C.CurvePlace₂, (i (e V) : C.Dv) = C.pnt C.inf - C.pnt V) →
    ∀ (Y : T.M) (Bs : Fin n → T.M), ∑ j, Bs j = A → ∃ c : Ωˣ, ∃ H ∈ B.LSp (zZ C T i n A Y),
      ∀ V : C.CurvePlace₂, T.ThetaTranslateProduct Bs (Y + e V) = ((Additive.toMul (η (i (e V))) : Ωˣ) : Ω) ^ n * (c : Ω) *
        Cv.sg Φ (zZ C T i n A Y) V * C.cf V (Φ.t V) (zZ C T i n A Y V) H

def SplittingNonvanishingCover : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (L : IntermediateField K Ω) (n : ℕ) (A : T.M) (f : T.M → Ω)
    (e : C.CurvePlace₂ → T.M), C.IsJacobianData (k0 K k Ω) T Φ d η i → IsAlgClosedFiniteTrdeg L → 2 ≤ n → T.IsFixedOverSubfield L A → f ∈ T.Sec L n A →
    (∀ V : C.CurvePlace₂, (i (e V) : C.Dv) = C.pnt C.inf - C.pnt V) →
    ∀ (Y : T.M) (V : C.CurvePlace₂), ∃ Bs : Fin n → T.M, (∀ j, T.IsFixedOverSubfield L (Bs j)) ∧ ∑ j, Bs j = A ∧
      T.ThetaTranslateProduct Bs (Y + e V) ≠ 0

def CommonFunctionForSplittings : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (L : IntermediateField K Ω) (n : ℕ) (A : T.M) (f : T.M → Ω)
    (e : C.CurvePlace₂ → T.M), C.IsJacobianData (k0 K k Ω) T Φ d η i → IsAlgClosedFiniteTrdeg L → 2 ≤ n → T.IsFixedOverSubfield L A → f ∈ T.Sec L n A →
    (∀ V : C.CurvePlace₂, (i (e V) : C.Dv) = C.pnt C.inf - C.pnt V) →
    ∀ Y : T.M, ∃ G ∈ B.LSp (zZ C T i n A Y), ∀ Bs : Fin n → T.M, (∀ j, T.IsFixedOverSubfield L (Bs j)) →
      ∑ j, Bs j = A → ∀ V : C.CurvePlace₂, T.ThetaTranslateProduct Bs (Y + e V) ≠ 0 →
        f (Y + e V) = ((Additive.toMul (η (i (e V))) : Ωˣ) : Ω) ^ n *
          Cv.sg Φ (zZ C T i n A Y) V * C.cf V (Φ.t V) (zZ C T i n A Y V) G

theorem glue (hB : CommonFunctionForSplittings) (hC : SplittingNonvanishingCover) : J1v := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC0 T Φ d η i L n A f e hJ hL hn hA hf he Y
  obtain ⟨G, hG, hGB⟩ := hB p K k Ω hp hU C hC0 T Φ d η i L n A f e hJ hL hn hA hf he Y
  refine ⟨G, hG, fun V => ?_⟩
  obtain ⟨Bs, hBs, hsum, hne⟩ := hC p K k Ω hp hU C hC0 T Φ d η i L n A f e hJ hL hn hA hf he Y V
  exact hGB Bs hBs hsum V hne

end Clauses₂

end PadicSections.G.ThetaVarieties
