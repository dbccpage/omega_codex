import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def GeneratorIsCartierCombination : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ' : S.X → Ω),
    S.IsGenericFamilyDatum h (k0 K k Ω) U n L Ψ' →
    ∃ (r : ℕ) (l : Fin r → L) (g : Fin r → S.X → Ω) (t : Fin r → TensorFunctionField C₁ C₂),
      (∀ i, t i ∈ RationalTensorSubgroup C₁ C₂ L) ∧ (∀ i x, g i x ∈ L ⊔ S.E (k0 K k Ω) x) ∧
      (∀ i, S.IsGenericFamilyDatum h (k0 K k Ω) U (p * n) L (fun x => g i x ^ p * S.ev (t i))) ∧
      Ψ' = ∑ i, l i • (fun x => g i x * S.ev (C2 p S.Δ₁ S.Δ₂ (t i)))

theorem generatorsSpannedByLiftable_of_descend (hK : GeneratorIsCartierCombination) (h0 : N0a) (hCE : CEx) (hCv : TensorSubspaceThirdProperty) (hD : CartierCoeffsDescendLevel) :
    GeneratorsSpannedByLiftable := by
  intro p K k Ω _ _ _ _ _ _ _ hp hum h T hT C₁ C₂ S U hS hG h8 n hn L Ψ' hΨ'
  obtain ⟨r, l, g, t, htL, hg, hgen, rfl⟩ := hK p K k Ω hp hum h T hT C₁ C₂ S U hS hG h8 n hn L Ψ' hΨ'
  have hCl : IsAlgClosedFiniteTrdeg L := hΨ'.1
  have hG2 : G2 C₁ C₂ L S.P₁ S.P₂ := hΨ'.2.1
  have hpn : 1 ≤ p * n := Nat.mul_pos hp.pos hn
  have hN := h0 p K k Ω hp hum h T hT C₁ C₂ S U hS hG (p * n) hpn
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have hmem := hN.1.2 L _ (hgen i)
  obtain ⟨m, f, γ, hsum⟩ := Submodule.mem_span_set'.1 hmem
  have : IsAlgClosed L := hCl.1
  choose z hz using fun j => IsAlgClosed.exists_pow_nat_eq (f j) hp.pos
  have hEq : ∀ j, S.IsEquivariantFamily₃ (k0 K k Ω) (γ j) := fun j => hN.1.1 _ (γ j).2
  choose γ' hγ' using fun j => ((hCE p K k Ω hp hum h T hT C₁ C₂ S hS).1 _ (hEq j)).exists
  have key : ∀ x, ∑ j, (z j : Ω) * γ' j x = g i x * S.ev (C2 p S.Δ₁ S.Δ₂ (t i)) := by
    intro x
    refine hCv p K k Ω hp hum h T hT C₁ C₂ S hS L hCl hG2 (t i) (htL i) m (fun j => γ j) γ'
      (fun j => z j) (g i x) x hEq (fun j => (hγ' j).1) (fun j => (z j).2) (hg i x) ?_
    have hx := congrFun hsum x
    simp only [Finset.sum_apply, Pi.smul_apply] at hx
    rw [← hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hz j]
    rfl
  have hfun : (fun x => g i x * S.ev (C2 p S.Δ₁ S.Δ₂ (t i))) = ∑ j, z j • γ' j := by
    funext x
    rw [← key x, Finset.sum_apply]
    rfl
  rw [hfun]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨hD p K k Ω hp hum h T hT C₁ C₂ S U hS hG h8 n hn (γ j) (γ j).2 (γ' j) (hγ' j).1,
      γ j, (γ j).2, (hγ' j).1⟩)

end PadicSections.G.Mv
