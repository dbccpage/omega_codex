import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportDefs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.FiniteStabilisers.FiniteOrder
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem stabilisersTrivial_holds : StabilisersTrivial := by
  intro k _ _ n unr so p _ ι κ l M i w₁ W₀ N₀ σ₀ hC h₁ hD G x δ hδ u hu u' hu' e
  let _ := UnitaryBaseChange.DefiniteFrameBoxes.dS k n
  have _ := UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra k n
  obtain ⟨hn, -, -, -, -, hpc, hp1, -, -, -, htor, -⟩ := hC
  have hc : UnitaryLift.cP w₁ ≠ w₁ := hpc w₁ hp1
  obtain ⟨d1, d2, -, d4, -, -, d7⟩ := hD k n unr so w₁ h₁ hn hc
  obtain ⟨γ, rfl⟩ := hδ
  have hu'T := (G.hU' u').1 hu'
  have hu'1 := (G.hT u').1 hu'T.1
  have hjK : ∀ w, UnitaryBaseChange.prW w (G.j u).1 ∈ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K w :=
    ArtinAllFieldsProofs.RationalStabiliserFinite.mem_K _ w₁ (G.j u) (by rw [G.hj]; exact (d4 u).2 (ArtinAllFieldsProofs.RationalStabiliserFinite.congruenceSubgroup_le_integralGL₂ w₁ _ 2 hu))
      (fun v h1 h2 => by rw [G.hj]; exact d2 u v h1 h2)
  have hkK : ∀ w, UnitaryBaseChange.prW w (G.j u * u').1 ∈ (UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so).K w := fun w => by
    rw [Subgroup.coe_mul, map_mul]; exact Subgroup.mul_mem _ (hjK w) (hu'T.2 w)
  have hfo : IsOfFinOrder (G.j u * u') :=
    ArtinAllFieldsProofs.RationalStabiliserFinite.fin_order _ (fun Q hQ => ArtinAllFieldsProofs.RationalStabiliserFinite.fin_rat k n hQ) x _ hkK γ e
  have hpr : G.pr (G.j u * u') = u := by
    rw [map_mul, G.hpr, G.hpr, G.hj, d1, hu'1.1, map_one, mul_one]
  have hu1 : u = 1 := htor u hu (by
    rw [← hpr]
    obtain ⟨m, hm, hkm⟩ := isOfFinOrder_iff_pow_eq_one.1 hfo
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, by rw [← map_pow, hkm, map_one]⟩)
  subst hu1
  have e' : UnitaryBaseChange.rationalUnitaryInclusion γ = x * u' * x⁻¹ := by
    rw [map_one, one_mul] at e; rw [← e]; group
  have hw : UnitaryBaseChange.prW w₁ (UnitaryBaseChange.rationalUnitaryInclusion γ).1 = 1 := by
    rw [e', Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, hu'1.1, mul_one, map_inv,
      mul_inv_cancel]
  rw [d7 γ hw, map_one]

end ArtinAllFieldsProofs.EligibleFormCount.Count
