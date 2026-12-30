import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaValues.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ExistsPowerQuotientFunction : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (Bt : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a Bt X₀ r → (∀ i, l (r i) = 0) →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω) (e : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)),
    C.IsJacobianData (k0 K k Ω) T Φ d e i →
  ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → (k0 K k Ω ⊔ T.fl (p • a)) ≤ L → (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ≤ L →
    (∀ x ∈ L, IsAlgebraic ↥(k0 K k Ω ⊔ T.fl (p • a)) x) → ∀ P : Fin C.g → C.CurvePlace₂, C.IsIndependentGenericPoints L P → ∀ Δ : CoordinateDerivation₂ C,
    ∀ (ao : T.M) (η : Fin C.g → Ω) (h : Fin C.g → C.F) (γ ω₀ : C.F) (Y : C.Dv), ao - a ∈ T.Λ ∧ γ ≠ 0 ∧ B.IsDivOf Ω C.F γ (p • (i ao : C.Dv) - Y) ∧ Y ∈ RationallySpannedDivisors C (k0 K k Ω ⊔ T.fl (p • a)) ∧
        γ ∈ C.FunctionSubfieldOver L ∧ ω₀ ∈ C.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl (p • a)) ∧ (∀ q, η q ∈ L) ∧ (∀ q, h q ∈ Δ.FormsWithBoundedPoles 0 ∧ h q ∈ C.FunctionSubfieldOver (k0 K k Ω)) ∧
        Δ.dl γ = ω₀ + ∑ q, η q • h q →
    ∀ (X : T.M) (i₀ : Fin N), (i X : C.Dv) = C.nInf (C.g : ℤ) - C.PlaceSumDivisor₂ P → T.ThetaTranslateProduct (Bt i₀) X ≠ 0 →
    ∀ j : Fin C.g,
    ∃ (Ψ φ f : C.F) (c : Ω), Ψ ∈ C.FunctionSubfieldOver (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) ∧ C.vl (P j) Ψ = ∑ i', r i' * (fun i' => (T.ThetaTranslateProduct (Bt i') X / T.ThetaTranslateProduct (Bt i') X₀) / (T.ThetaTranslateProduct (Bt i₀) X / T.ThetaTranslateProduct (Bt i₀) X₀)) i' ∧
      Ψ * f = c • (γ * φ ^ p) ∧ f ∈ C.FunctionSubfieldOver ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF (k0 K k Ω) (P i')) ∧ f ≠ 0

theorem existsFunctionWithValueAndDlog_of_powerQuotient (hGv : GenericValuesStatement) (hDe2 : DerivationStatementTwo) (hT : ExistsPowerQuotientFunction) : ExistsFunctionWithValueAndDlog := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
    ao η h γ ω₀ Y hcv X i₀ hX hDn j
  obtain ⟨Ψ, φ, f, c, hΨL, hΨv, hΨf, hfM, hf0⟩ := hT p K k Ω hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i
    hJd L hCl hL0 hL1 halg P hP Δ ao η h γ ω₀ Y hcv X i₀ hX hDn j
  have hγ0 : γ ≠ 0 := hcv.2.1
  have : IsAlgClosed Ω := hU.2.2.1
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap Ω C.F).injective p
  have hMd := hC.1
  have hF : B.IsFunField Ω C.F := hMd.1
  have hde2 := hDe2 p K k Ω hp hU C hMd Δ
  set Mj : IntermediateField K Ω := ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF (k0 K k Ω) (P i')) with hMj
  have hMjL : Mj ≤ (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) := by
    refine sup_le (hL0.trans le_sup_left) ?_
    refine iSup₂_le fun i' hi' => ?_
    exact (pointField_mono₃ C (le_sup_left.trans hL0) (P i')).trans
      (le_sup_right.trans' (le_iSup₂_of_le (f := fun i' (_ : i' ≠ j) => C.ptF L (P i')) i' hi' le_rfl))
  have hreg : ∀ g ∈ C.FunctionSubfieldOver Mj, g ∈ (P j).1 := fun g hg =>
    ((hGv p K k Ω hp hU C hMd (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i'))).2 (P j)).1.1 (hP j) g (FL_monotone C hMjL hg)
  let ρ : C.F := -(Δ.dr f / f)
  have hρM : ρ ∈ C.FunctionSubfieldOver Mj :=
    (C.FunctionSubfieldOver Mj).neg_mem ((C.FunctionSubfieldOver Mj).div_mem ((hde2.2.2.2 Mj).2 f hfM) hfM)
  refine ⟨Ψ, ρ, hΨL, hΨv, ?_, hreg ρ hρM, ?_⟩
  ·
    have hdφ : Δ.dr (φ ^ p) = 0 := by
      rw [Derivation.leibniz_pow]
      have : ((p : ℕ) : C.F) = 0 := CharP.cast_eq_zero C.F p
      simp [nsmul_eq_mul, this]
    rw [Algebra.smul_def] at hΨf
    set cc : C.F := algebraMap Ω C.F c with hcc
    have hdc : Δ.dr cc = 0 := Δ.dr.map_algebraMap c
    have e1 := congrArg Δ.dr hΨf
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, hdφ, hdc] at e1
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero] at e1
    have key : f * Δ.dr Ψ = cc * φ ^ p * Δ.dr γ - Ψ * Δ.dr f := by linear_combination e1
    have hfΨ : f * Ψ = cc * (γ * φ ^ p) := by rw [mul_comm]; exact hΨf
    have rhs : f * ((Δ.dl γ + ρ) * Ψ) = cc * φ ^ p * Δ.dr γ - Ψ * Δ.dr f := by
      have e3 : f * ((Δ.dl γ + ρ) * Ψ) = (f * Ψ) * Δ.dr γ / γ - Ψ * Δ.dr f := by
        simp only [ρ, CoordinateDerivation₂.dl]; field_simp; ring
      rw [e3, hfΨ]; field_simp
    exact mul_left_cancel₀ hf0 (key.trans rhs.symm)
  · have hk : k0 K k Ω ≤ Mj := le_sup_left.trans le_sup_left
    have h1 := value_mem_sup_pointField_of_regular C hF (P j) (k0 K k Ω) Mj hk hreg ρ hρM
    have hle : Mj ⊔ C.ptF (k0 K k Ω) (P j) ≤ (k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j) := by
      refine sup_le (sup_le le_sup_left ?_) ?_
      · exact iSup₂_le fun i' _ => le_sup_right.trans' (le_iSup (fun j' => C.ptF (k0 K k Ω) (P j')) i')
      · exact le_sup_right.trans' (le_iSup (fun j' => C.ptF (k0 K k Ω) (P j')) j)
    exact hle h1

end PadicSections.G.Mv
