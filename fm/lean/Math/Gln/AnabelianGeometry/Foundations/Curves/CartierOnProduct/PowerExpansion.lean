import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOnProduct.Coefficients
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.Main

noncomputable section

open Classical Finset

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem exists_pth_power_expansion_coordinate (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {f : C.F}
    (hf : f ∈ C.FunctionSubfieldOver L) :
    ∃ g : ℕ → C.F, (∀ r, g r ∈ C.FunctionSubfieldOver L) ∧ f = ∑ r ∈ range p, g r ^ p * Δ.t₀ ^ r := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  obtain ⟨_, ⟨hadd, hsl, _⟩, hz, hfix, _⟩ := cartierOperatorStatement_of_derivation derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  obtain ⟨a, ha, -⟩ := (derivationStatementTwo_holds p K k Ω hp hU C hC Δ).2.1 Δ.t₀ (by rw [Δ.h₁]; exact one_ne_zero) f
  let a' : ℕ → C.F := fun i => if h : i < p then a ⟨i, h⟩ else 0
  have hfa : f = ∑ i ∈ range p, a' i ^ p * Δ.t₀ ^ i := by
    rw [Finset.sum_range]
    refine ha.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp [a', i.isLt]
  have ht : Δ.t₀ ∈ C.FunctionSubfieldOver L := Subfield.subset_closure (Or.inl Δ.h₀)
  refine ⟨fun r => Δ.CartierOperator p (Δ.t₀ ^ (p - 1 - r) * f), fun r =>
    cartier_mem_functionsOver_of_closed derivationStatementTwo_holds p K k Ω hp hU C hC Δ hL (mul_mem (pow_mem ht _) hf), ?_⟩
  conv_lhs => rw [hfa]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.1 hr
  rw [hfa]
  beta_reduce
  rw [cartier_coordinate_pow_mul_sum hp Δ hadd hsl hz hfix a' (p - 1 - r) (by omega),
    show p - 1 - (p - 1 - r) = r by omega]

end PadicSections.G
