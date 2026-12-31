import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.RiemannRochShift
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Data

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def ExistsClosedFieldOfClasses : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ 𝒳 : Finset C.Dv, (∀ X ∈ 𝒳, X ∈ B.DegreeZeroDivisors Ω C.F) →
    ∃ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L ∧ k0 K k Ω ≤ L ∧ ∀ X ∈ 𝒳, C.fl X ≤ L

def MovingMultiplesClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (P : Fin C.g → C.CurvePlace₂) (X : C.Dv) (n : ℤ), IsAlgClosedFiniteTrdeg L → k0 K k Ω ≤ L →
    C.IsIndependentGenericPoints L P → X ∈ B.DegreeZeroDivisors Ω C.F → C.fl X ≤ L → ¬ (p : ℤ) ∣ n →
    ∃ Q : Fin C.g → C.CurvePlace₂, C.IsIndependentGenericPoints L Q ∧
      C.κ + X + n • (C.PlaceSumDivisor₂ P - C.nInf C.g) - (C.nInf (2 * (C.g : ℤ) - 1) - C.PlaceSumDivisor₂ Q) ∈ B.Prin Ω C.F

def GenericTupleSpecializesNonspecial : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (P : Fin C.g → C.CurvePlace₂), IsAlgClosedFiniteTrdeg L → k0 K k Ω ≤ L → C.IsIndependentGenericPoints L P →
  ∀ (ι : Type) [Fintype ι] (W : ι → C.Dv) (n : ι → ℤ) (Q : ι → Fin C.g → C.CurvePlace₂),
    (∀ i, ∀ V ∈ (W i).support, C.IsRationalPointOver L V) → (∀ i, C.IsIndependentGenericPoints L (Q i)) →
    (∀ i, W i + n i • (C.PlaceSumDivisor₂ P - C.nInf C.g) - (C.nInf (2 * (C.g : ℤ) - 1) - C.PlaceSumDivisor₂ (Q i)) ∈
      B.Prin Ω C.F) →
    ∃ A ∈ B.DegreeZeroDivisors Ω C.F, (∀ V ∈ A.support, C.IsRationalPointOver (k0 K k Ω) V) ∧ ∀ i, C.ℓ (W i + n i • A) = 0

theorem ell_add_principal {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (D y : C.Dv)
    (hy : y ∈ B.Prin Ω C.F) : C.ℓ (D + y) = C.ℓ D := by
  obtain ⟨f, hf, hD⟩ := hy
  unfold Cv.ℓ
  rw [RiemannRochSpaceTranslate.riemannRochSpace_add_principal hf hD]
  have hinj : Function.Injective (LinearMap.mulLeft Ω f⁻¹ : C.F →ₗ[Ω] C.F) :=
    fun a b h => mul_left_cancel₀ (inv_ne_zero hf) h
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (B.LSp D))).symm

theorem placeDivisorFourteenthStatement_of_clauses (hL : ExistsClosedFieldOfClasses) (hG : MovingMultiplesClause) (hS : GenericTupleSpecializesNonspecial) (hJc : PlaceDivisorTwelfthStatement)
    (hJ5 : J5) (hJ6 : J6) (hPv : PlaceDivisorSecondStatement) : PlaceDivisorFourteenthStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC 𝒳 Nn h𝒳 hNn
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨L, hLc, hk0, hfl⟩ := hL p K k Ω hp hU C hC 𝒳 h𝒳
  obtain ⟨P, hP⟩ := (hJ6 p K k Ω hp hU C hC L hLc).1
  have hy : ∀ X ∈ 𝒳, ∃ y ∈ B.Prin Ω C.F, ∀ V ∈ (X + y).support, C.IsRationalPointOver L V :=
    fun X hX => hJc p K k Ω hp hU C hC L X hLc (h𝒳 X hX) (hfl X hX)
  choose! y hyP hyS using hy
  have hX' : ∀ X ∈ 𝒳, X + y X ∈ B.DegreeZeroDivisors Ω C.F ∧ C.fl (X + y X) ≤ L := by
    intro X hX
    refine ⟨add_mem (h𝒳 X hX) (JacobianThetaData.curve_principal_le_degreeZero C hC.1 (hyP X hX)), ?_⟩
    rw [((hJ5 p K k Ω hp hU C hC L X X (h𝒳 X hX) (h𝒳 X hX)).2.1 (y X) (hyP X hX)).1]
    exact hfl X hX
  have hq : ∀ x ∈ 𝒳 ×ˢ Nn, ∃ Q : Fin C.g → C.CurvePlace₂, C.IsIndependentGenericPoints L Q ∧
      C.κ + (x.1 + y x.1) + x.2 • (C.PlaceSumDivisor₂ P - C.nInf C.g) -
        (C.nInf (2 * (C.g : ℤ) - 1) - C.PlaceSumDivisor₂ Q) ∈ B.Prin Ω C.F := by
    intro x hx
    rw [Finset.mem_product] at hx
    exact hG p K k Ω hp hU C hC L P (x.1 + y x.1) x.2 hLc hk0 hP (hX' x.1 hx.1).1 (hX' x.1 hx.1).2
      (hNn x.2 hx.2)
  choose Q hQ hQe using hq
  have hκ : ∀ V ∈ C.κ.support, C.IsRationalPointOver L V := by
    intro V hV
    have h0 := hC.2.2.2.2.2.2.2.2.1 V hV
    refine (hPv p K k Ω hp hU C hC L V).2 fun f hf hfV => ?_
    exact (bot_le : (⊥ : IntermediateField K Ω) ≤ L) ((hPv p K k Ω hp hU C hC ⊥ V).1 h0 f hf hfV)
  obtain ⟨A, hA0, hAk, hAℓ⟩ := hS p K k Ω hp hU C hC L P hLc hk0 hP (↥(𝒳 ×ˢ Nn))
    (fun i => C.κ + (i.1.1 + y i.1.1)) (fun i => i.1.2) (fun i => Q i.1 i.2)
    (by
      intro i V hV
      have hV' := Finsupp.support_add hV
      rcases Finset.mem_union.1 hV' with h | h
      · exact hκ V h
      · exact hyS i.1.1 (Finset.mem_product.1 i.2).1 V h)
    (fun i => hQ i.1 i.2) (fun i => hQe i.1 i.2)
  refine ⟨A, hA0, hAk, fun X hX n hn => ?_⟩
  have := hAℓ ⟨(X, n), Finset.mem_product.2 ⟨hX, hn⟩⟩
  rw [← ell_add_principal C (C.κ + X + n • A) (y X) (hyP X hX)]
  convert this using 2
  abel

end PadicSections.G.ThetaVarieties
