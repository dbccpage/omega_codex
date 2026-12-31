import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.FiniteFunctions.TensorProduct
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {X : Type} (a : padicInertiaSubgroup p → X → X)

theorem alg_fn_add {f g : X → ℂ_[p]} (hf : f ∈ Fn p a) (hg : g ∈ Fn p a) : f + g ∈ Fn p a := by
  obtain ⟨I, _, _, H1, ν1, B1, d1, hD1, rfl⟩ := hf
  obtain ⟨J, _, _, H2, ν2, B2, d2, hD2, rfl⟩ := hg
  exact ⟨I ⊕ J, inferInstance, inferInstance, H1 ⊓ H2, _, _, _, alg_dat_sum p a hD1 hD2,
    alg_co_sum p d1 d2 ν1 ν2⟩

theorem alg_fn_mul {f g : X → ℂ_[p]} (hf : f ∈ Fn p a) (hg : g ∈ Fn p a) : f * g ∈ Fn p a := by
  obtain ⟨I, _, _, H1, ν1, B1, d1, hD1, rfl⟩ := hf
  obtain ⟨J, _, _, H2, ν2, B2, d2, hD2, rfl⟩ := hg
  exact ⟨I × J, inferInstance, inferInstance, H1 ⊓ H2, _, _, _, alg_dat_prod p a hD1 hD2,
    alg_co_prod p d1 d2 ν1 ν2⟩

theorem alg_fn_const (c : ℂ_[p]) : (fun _ => c) ∈ Fn p a :=
  ⟨Unit, inferInstance, inferInstance, ⊤, _, _, _, alg_dat_one p a, (alg_co_one p c).symm⟩

theorem alg_fn_T (hp : p ≠ 2) {T : Module.End ℂ_[p] (X → ℂ_[p])} (hT : IsSen p a T)
    {f : X → ℂ_[p]} (hf : f ∈ Fn p a) : T f ∈ Fn p a := by
  obtain ⟨I, _, _, H1, ν, B, d, hD, rfl⟩ := hf
  obtain ⟨Θ, -, hTΘ⟩ := alg_sen p hp hT hD
  exact ⟨I, inferInstance, inferInstance, H1, ν, B, _, hD, hTΘ d⟩

theorem alg_leib (hp : p ≠ 2) {T : Module.End ℂ_[p] (X → ℂ_[p])} (hT : IsSen p a T)
    {f g : X → ℂ_[p]} (hf : f ∈ Fn p a) (hg : g ∈ Fn p a) : T (f * g) = T f * g + f * T g := by
  obtain ⟨I, _, _, H1, ν1, B1, d1, hD1, rfl⟩ := hf
  obtain ⟨J, _, _, H2, ν2, B2, d2, hD2, rfl⟩ := hg
  obtain ⟨Θ1, h1, hT1⟩ := alg_sen p hp hT hD1
  obtain ⟨Θ2, h2, hT2⟩ := alg_sen p hp hT hD2
  have hD3 := alg_dat_prod p a hD1 hD2
  obtain ⟨Θ3, h3, hT3⟩ := alg_sen p hp hT hD3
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

def alg_sub : Subalgebra ℂ_[p] (X → ℂ_[p]) where
  carrier := Fn p a
  mul_mem' hf hg := alg_fn_mul p a hf hg
  one_mem' := alg_fn_const p a 1
  add_mem' hf hg := alg_fn_add p a hf hg
  zero_mem' := alg_fn_const p a 0
  algebraMap_mem' c := alg_fn_const p a c

theorem alg_of (_hR : ReductionProperty p) : AlgebraicStep p := by
  intro hp X a T hT
  exact ⟨⟨alg_sub p a, rfl⟩, fun f hf => alg_fn_T p a hp hT hf, fun f hf g hg => alg_leib p a hp hT hf hg⟩

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.FiniteFunctionAlgebra
