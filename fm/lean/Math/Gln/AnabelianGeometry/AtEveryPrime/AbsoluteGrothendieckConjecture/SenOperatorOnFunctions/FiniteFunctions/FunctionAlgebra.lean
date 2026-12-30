import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.FiniteFunctions.FunctionAlgebra
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.FiniteFunctions.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {X : Type} (a : padicInertiaSubgroup p → X → X)

theorem senOperator_mem_finiteFunctions_atEveryPrime (hp : 2 ≤ p) {T : Module.End ℂ_[p] (X → ℂ_[p])} (hT : IsSen p a T)
    {f : X → ℂ_[p]} (hf : f ∈ Fn p a) : T f ∈ Fn p a := by
  obtain ⟨I, _, _, H1, ν, B, d, hD, rfl⟩ := hf
  obtain ⟨Θ, -, hTΘ⟩ := exists_senDerivMatrix_of_datum_atEveryPrime p hp hT hD
  exact ⟨I, inferInstance, inferInstance, H1, ν, B, _, hD, hTΘ d⟩

theorem senOperator_leibniz_finiteFunctions_atEveryPrime (hp : 2 ≤ p) {T : Module.End ℂ_[p] (X → ℂ_[p])} (hT : IsSen p a T)
    {f g : X → ℂ_[p]} (hf : f ∈ Fn p a) (hg : g ∈ Fn p a) : T (f * g) = T f * g + f * T g := by
  obtain ⟨I, _, _, H1, ν1, B1, d1, hD1, rfl⟩ := hf
  obtain ⟨J, _, _, H2, ν2, B2, d2, hD2, rfl⟩ := hg
  obtain ⟨Θ1, h1, hT1⟩ := exists_senDerivMatrix_of_datum_atEveryPrime p hp hT hD1
  obtain ⟨Θ2, h2, hT2⟩ := exists_senDerivMatrix_of_datum_atEveryPrime p hp hT hD2
  have hD3 := alg_dat_prod p a hD1 hD2
  obtain ⟨Θ3, h3, hT3⟩ := exists_senDerivMatrix_of_datum_atEveryPrime p hp hT hD3
  have e3 := alg_theta_prod p H1 H2 hD3.1 B1 B2 Θ1 Θ2 Θ3 h1 h2 h3
  rw [alg_co_prod, hT3, hT1, hT2, alg_co_prod, alg_co_prod, ← alg_co_add]
  congr 1
  funext q'
  obtain ⟨i', j'⟩ := q'
  have s1 : ∀ i : I, ∑ j, d1 i * d2 j * (Θ1 i i' * (if j = j' then 1 else 0)) = d1 i * Θ1 i i' * d2 j' := by
    intro i
    rw [Finset.sum_eq_single j']
    · rw [if_pos rfl]; ring
    · intro b _ hb; rw [if_neg hb]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  have s2 : ∑ i, ∑ j, d1 i * d2 j * ((if i = i' then 1 else 0) * Θ2 j j') = d1 i' * ∑ j, d2 j * Θ2 j j' := by
    rw [Finset.sum_eq_single i']
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [if_pos rfl]; ring
    · intro b _ hb
      exact Finset.sum_eq_zero fun j _ => by rw [if_neg hb]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Pi.add_apply, e3, Fintype.sum_prod_type]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun i _ => s1 i, s2, Finset.sum_mul]

theorem alg_of_atEveryPrime (_hR : ReductionProperty p) : SenOperatorDerivationOfFiniteFunctionsAtEveryPrime p := by
  intro hp X a T hT
  exact ⟨⟨alg_sub p a, rfl⟩, fun f hf => senOperator_mem_finiteFunctions_atEveryPrime p a hp hT hf, fun f hf g hg => senOperator_leibniz_finiteFunctions_atEveryPrime p a hp hT hf hg⟩

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra
