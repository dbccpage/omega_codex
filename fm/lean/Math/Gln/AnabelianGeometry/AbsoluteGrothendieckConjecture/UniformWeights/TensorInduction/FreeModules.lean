import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.OrbitNormCriterion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.FlagProjectors

namespace AbsoluteGrothendieck.UniformWeights.TensorInduction₃
open PiTensorProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] {U : Subgroup G} (F : normalisedCyclicCharacter p G U)
variable {C : Type} [MulAction U C]

def coinducedFamilyAction (g : G) (y : ZMod p → C) : ZMod p → C := fun q => sectionCocycle F g (q - F.χ g) • y (q - F.χ g)

theorem coinducedFamilyAction_one (y : ZMod p → C) : coinducedFamilyAction F 1 y = y := by
  funext q; simp only [coinducedFamilyAction, sectionCocycle_one, one_smul]; rw [cyclicCharacter_one, sub_zero]

theorem coinducedFamilyAction_mul (g h : G) (y : ZMod p → C) : coinducedFamilyAction F (g * h) y = coinducedFamilyAction F g (coinducedFamilyAction F h y) := by
  funext q
  simp only [coinducedFamilyAction]
  have e1 : q - F.χ (g * h) + F.χ h = q - F.χ g := by rw [F.hmul]; ring
  have e2 : q - F.χ (g * h) = q - F.χ g - F.χ h := by rw [F.hmul]; ring
  rw [sectionCocycle_mul₂, e1, mul_smul, e2]

variable {B : Type} [AddCommGroup B] [Module (ZMod p) B] (r : Representation (ZMod p) U B)
  (D : C → Module.End (ZMod p) B)

theorem hasE_tensorInduction_of_free [Fintype C] [DecidableEq C] (hD1 : ∑ c, D c = 1) (hD2 : ∀ (w : U) (c : C), r w * D c = D (w • c) * r w)
    (hfree : ∀ (g : G) (y : ZMod p → C), coinducedFamilyAction F g y = y → g ∈ U) : IdIsNormOfEndomorphism p U F.x (tensorInducedRep F r) := by
  classical
  refine hasE_orb F (coinducedFamilyAction F) (coinducedFamilyAction_one F) (coinducedFamilyAction_mul F) (tensorInducedRep F r)
    (fun y => map (fun q => D (y q))) ?_ ?_ hfree
  · intro g y
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro b
    simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, map_tprod, tensorInduction_apply,
      op_tprod]
    congr 1; funext q
    have := LinearMap.congr_fun (hD2 (sectionCocycle F g (q - F.χ g)) (y (q - F.χ g))) (b (q - F.χ g))
    simpa only [Module.End.mul_apply, coinducedFamilyAction] using this
  · have h := (mapMultilinear (ZMod p) (fun _ : ZMod p => B) (fun _ : ZMod p => B)).map_sum
      (fun _ c => D c)
    simp only [mapMultilinear_apply, hD1, PiTensorProduct.map_one] at h
    exact h.symm

theorem mem_of_coinducedFamilyAction_eq_self (M : Subgroup G) [M.Normal] (hMU : M ≤ U) (hM : ∀ y : G, y ∉ U → y ^ p ∉ M)
    (g : G) (y : ZMod p → U ⧸ M.subgroupOf U) (hg : coinducedFamilyAction F g y = y) : g ∈ U := by
  by_contra hgU
  have hpow : ∀ n : ℕ, coinducedFamilyAction F (g ^ n) y = y := by
    intro n; induction n with
    | zero => rw [pow_zero, coinducedFamilyAction_one]
    | succ n ih => rw [pow_succ, coinducedFamilyAction_mul, hg, ih]
  have hχ : ∀ n : ℕ, F.χ (g ^ n) = n * F.χ g := by
    intro n; induction n with
    | zero => simp [cyclicCharacter_one]
    | succ n ih => rw [pow_succ, F.hmul, ih]; push_cast; ring
  have hU : g ^ p ∈ U := by rw [F.hker, hχ, ZMod.natCast_self, zero_mul]
  have h0 := congrFun (hpow p) 0
  simp only [coinducedFamilyAction, χ_U F _ hU, sub_zero] at h0
  have hu : (sectionCocycle F (g ^ p) 0 : G) = g ^ p := by
    rw [coe_sectionCocycle_of_mem F _ hU]; simp [characterPowerSection]
  obtain ⟨c, hc0⟩ := QuotientGroup.mk_surjective (y 0)
  rw [← hc0] at h0
  · rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, Subgroup.mem_subgroupOf] at h0
    have hc : ((c : G))⁻¹ * (g ^ p)⁻¹ * c ∈ M := by
      simpa [hu, mul_assoc] using h0
    have : (g ^ p)⁻¹ ∈ M := by
      have := Subgroup.Normal.conj_mem inferInstance _ hc (c : G)
      simpa [mul_assoc] using this
    exact hM g hgU (by simpa using M.inv_mem this)

end
end AbsoluteGrothendieck.UniformWeights.TensorInduction₃
