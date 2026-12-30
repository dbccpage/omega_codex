import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.LogarithmicDifferentialExpansion

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ExistsThetaTranslateNonzero : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (Bt : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a Bt X₀ r → (∀ i, l (r i) = 0) →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω) (e : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)),
    C.IsJacobianData (k0 K k Ω) T Φ d e i →
  ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → (k0 K k Ω ⊔ T.fl (p • a)) ≤ L → (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ≤ L →
    (∀ x ∈ L, IsAlgebraic ↥(k0 K k Ω ⊔ T.fl (p • a)) x) → ∀ P : Fin C.g → C.CurvePlace₂, C.IsIndependentGenericPoints L P → ∀ Δ : CoordinateDerivation₂ C,
    ∃ X : T.M, (i X : C.Dv) = C.nInf (C.g : ℤ) - C.PlaceSumDivisor₂ P ∧ T.ϑ (X + a) ≠ 0

def ThetaRatiosMemPointField : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (Bt : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a Bt X₀ r → (∀ i, l (r i) = 0) →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω) (e : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)),
    C.IsJacobianData (k0 K k Ω) T Φ d e i →
  ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → (k0 K k Ω ⊔ T.fl (p • a)) ≤ L → (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ≤ L →
    (∀ x ∈ L, IsAlgebraic ↥(k0 K k Ω ⊔ T.fl (p • a)) x) → ∀ P : Fin C.g → C.CurvePlace₂, C.IsIndependentGenericPoints L P → ∀ Δ : CoordinateDerivation₂ C,
    ∀ (X : T.M) (i₀ : Fin N), (i X : C.Dv) = C.nInf (C.g : ℤ) - C.PlaceSumDivisor₂ P → T.ϑ (X + a) ≠ 0 →
      T.ThetaTranslateProduct (Bt i₀) X ≠ 0 → ∀ i', (fun i' => (T.ThetaTranslateProduct (Bt i') X / T.ThetaTranslateProduct (Bt i') X₀) / (T.ThetaTranslateProduct (Bt i₀) X / T.ThetaTranslateProduct (Bt i₀) X₀)) i' ∈ ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield

theorem WD_of (h0 : ExistsThetaTranslateNonzero) (h3 : ThetaRatiosMemPointField) : ExistsNonvanishingThetaRatios := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
  obtain ⟨X, hX, hϑ⟩ := h0 p K k Ω hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
  have hform := hd.2.2.2.1 X
  have hlhs : (T.ϑ (X + a) / T.ϑ (X₀ + a)) ^ p ≠ 0 := pow_ne_zero _ (div_ne_zero hϑ hd.2.1)
  rw [hform] at hlhs
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlhs
  have hDn : T.ThetaTranslateProduct (Bt i₀) X ≠ 0 := by
    intro h; apply hi₀; simp [h]
  have hDn0 : T.ThetaTranslateProduct (Bt i₀) X₀ ≠ 0 := (hd.2.2.1 i₀).2.2.1
  refine ⟨X, i₀, hX, hDn,
    h3 p K k Ω hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ X i₀ hX hϑ hDn, ?_⟩
  have hc : T.ThetaTranslateProduct (Bt i₀) X / T.ThetaTranslateProduct (Bt i₀) X₀ ≠ 0 := div_ne_zero hDn hDn0
  have : ∑ i', (fun i' => (T.ThetaTranslateProduct (Bt i') X / T.ThetaTranslateProduct (Bt i') X₀) / (T.ThetaTranslateProduct (Bt i₀) X / T.ThetaTranslateProduct (Bt i₀) X₀)) i' * r i' =
      (∑ i', r i' * (T.ThetaTranslateProduct (Bt i') X / T.ThetaTranslateProduct (Bt i') X₀)) / (T.ThetaTranslateProduct (Bt i₀) X / T.ThetaTranslateProduct (Bt i₀) X₀) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i' _ => by ring
  rw [this]
  exact div_ne_zero hlhs hc

end PadicSections.G.Mv
