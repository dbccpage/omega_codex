import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.SectionBasis

noncomputable section

open Classical Matrix

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace FamilyOfThetaForm

def FinitelyManyClassesFormula : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  ∀ n : ℕ, 1 ≤ n → ∃ (N q r : ℕ) (A₀ : Fin q → T.M) (cls : Fin r → Fin q) (G : Fin r → S.X → T.M → Ω),
    2 ≤ N ∧ (∀ s, T.IsFixedOverSubfield (k0 K k Ω) (A₀ s)) ∧
    (∀ i x, ∃ L' : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L' ∧ G i x ∈ T.Sec L' N (A₀ (cls i))) ∧
    (∀ i (β : T.M), T.IsFixedOverSubfield (k0 K k Ω) β → S.IsEquivariantFamily₃ (k0 K k Ω) (fun x => G i x β)) ∧
    ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U n L Ψ →
      ∃ (a : T.M) (c : Fin r → Ω), (∀ i, c i ∈ L) ∧ T.IsFixedOverSubfield L a ∧ ∀ x, Ψ x = ∑ i, c i * G i x a

theorem spanningFamily_of_finitelyManyClasses (hF : FinitelyManyClassesFormula) (hB : ThetaSectionForm.ExistsSpanningSectionFamily) : SpanningFamilyExistsBound.FmE := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S U hS hG n hn
  obtain ⟨N, q, r, A₀, cls, G, hN, hA, hsec, hEq, hrep⟩ := hF p K k Ω hp hU h T hT C₁ C₂ S U hS hG n hn
  choose d φ α hd hαk hdet hα hval hsp using fun s => hB p K k Ω hp hU h T hT N (A₀ s) hN (hA s)
  let ι := Σ i : Fin r, Fin (d (cls i))
  let γ' : ι → S.X → Ω := fun z x => G z.1 x (α (cls z.1) z.2)
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun k => γ' (e.symm k), fun k => hEq _ _ (hαk _ _), fun L Ψ hΨ => ?_⟩
  obtain ⟨a, c, hc, ha, hx⟩ := hrep L Ψ hΨ
  have hkL := MinimalSubspaceStatements.k0_le hU L hΨ.1
  set lam : ∀ i : Fin r, Fin (d (cls i)) → Ω := fun i =>
    (Matrix.of fun i' j => φ (cls i) i' (α (cls i) j))⁻¹ *ᵥ fun i' => φ (cls i) i' a
  have hlam : ∀ i j, lam i j ∈ L := fun i j =>
    InterpolationCoefficients.coeff_mem L (φ (cls i)) (α (cls i)) (hdet _) (fun i' j' => hkL (hα _ i' j')) a
      (hval _ L a hΨ.1 ha) j
  have hfun : Ψ = ∑ z : ι, (⟨c z.1 * lam z.1 z.2, mul_mem (hc _) (hlam _ _)⟩ : L) • γ' z := by
    funext x
    rw [hx x, Finset.sum_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨L', hL', hmem⟩ := hsec i x
    rw [InterpolationCoefficients.interp (φ (cls i)) (α (cls i)) (hdet _) (G i x) (hsp _ L' hL' hmem) a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, IntermediateField.smul_def]
    simp only [smul_eq_mul, γ', lam]
    ring
  rw [hfun]
  refine Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e z, ?_⟩)
  simp

end FamilyOfThetaForm

end PadicSections.G.Mv
