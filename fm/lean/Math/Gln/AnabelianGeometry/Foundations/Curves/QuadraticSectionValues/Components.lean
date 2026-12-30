import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.QuadraticSectionValues.Defs
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.AlgebraicValuesStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ComponentProperty

def CompP : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C : Cv K Ω) (S : Sf T C C) (U : T.M → C.Dv × C.Dv → Submodule Ω (TensorFunctionField C C)),
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → S.m = 1 → T.ϑ S.b₀ ≠ 0 →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  ∀ ks : C.F → Ω, (∀ q ∈ B.LSp (2 • S.Δ₁.K₀), ∀ q' ∈ B.LSp (2 • S.Δ₁.K₀), ks (q + q') = ks q + ks q') →
    (∀ (c : Ω), ∀ q ∈ B.LSp (2 • S.Δ₁.K₀), ks (c • q) = c * ks q) →
    (∀ q ∈ B.LSp (2 • S.Δ₁.K₀), q ∈ C.FunctionSubfieldOver (k0 K k Ω) → ks q ∈ k0 K k Ω) →
    (∀ (a : T.M) (D : C.Dv), T.Gen h (k0 K k Ω) a → HasThetaPullbackDatum C T S.π₁ a D →
      ∀ t ∈ U a (D, -D), ks (LinearMap.mul' Ω C.F t) = 0) →
  ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U n L Ψ →
    ∀ (r : ℕ) (b : Fin r → Ω) (ψ : Fin r → S.X → Ω), (∀ l, b l ∈ L) → LinearIndependent (k0 K k Ω) b →
      (∀ l, ψ l ∈ S.NN h (k0 K k Ω) U n) → Ψ = (fun x => ∑ l, b l * ψ l x) →
      ∀ l, SpecializationVanishing.IsQuadraticSectionValue C (k0 K k Ω) S.Δ₁.K₀ S.P₁ S.P₂ ks (ψ l)

end ComponentProperty

theorem quadraticSectionValues_of_componentProperty (hN0a : N0a) (hC : ComponentProperty.CompP) : CurveJacobianStatementB := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C S U hΔ hπ hOK hm hϑ hGd ks hka hks hkk hk0 n hn γ hγ
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hOK.1.1
  have hN := hN0a p K k Ω hp hU h T hT C C S U hOK hGd n hn
  let Q := SpecializationVanishing.PqS C hF (k0 K k Ω) S.Δ₁.K₀ S.P₁ S.P₂ ks S.X hka hks
  have hHd : S.IsAdmissibleFunctionSubspace h (k0 K k Ω) U n (S.NN h (k0 K k Ω) U n ⊓ Q) := by
    refine ⟨fun γ' hγ' => hN.1.1 γ' hγ'.1, fun L Ψ hΨ => ?_⟩
    have hkL := MinimalSubspaceStatements.k0_le hU L hΨ.1
    obtain ⟨r, b, ψ, hbL, hbi, hψ, hΨe⟩ := RegularComponents.decomp (k0 K k Ω) L hkL _ Ψ (hN.1.2 L Ψ hΨ)
    have hR := hC p K k Ω hp hU h T hT C S U hΔ hπ hOK hm hϑ hGd ks hka hks hkk hk0 n hn L Ψ hΨ
      r b ψ hbL hbi hψ hΨe
    rw [hΨe]
    have : (fun x => ∑ l, b l * ψ l x) = ∑ l, (⟨b l, hbL l⟩ : L) • ψ l := by
      funext x; simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun l _ => rfl
    rw [this]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨hψ l, hR l⟩)
  have hle : S.NN h (k0 K k Ω) U n ≤ S.NN h (k0 K k Ω) U n ⊓ Q :=
    sInf_le (show _ ∈ {N' | S.IsAdmissibleFunctionSubspace h (k0 K k Ω) U n N'} from hHd)
  obtain ⟨q, hq, hqF, _, hq0, hγq⟩ := (hle hγ).2
  exact ⟨q, hq, hqF, hq0, hγq⟩

end PadicSections.G.Mv
