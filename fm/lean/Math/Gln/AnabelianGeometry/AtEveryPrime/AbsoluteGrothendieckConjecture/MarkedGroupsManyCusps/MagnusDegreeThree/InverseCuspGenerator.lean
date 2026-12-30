import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusDegreeThree.InverseCuspGenerator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Statement


namespace AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  {ρ : H0 →* MulAut V} {g m : ℕ} {α β : Fin g → V} {x : Fin (m + 1) → V}
  {e : Multiplicative ℤ_[p] →* V} {μ : V → List (Fin (g * 2 + m)) → ℤ_[p]}

theorem magnusCoordHandleWords_act_cusp_atEveryPrime (hH : MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e) (hμ : IsMagnusSeries₂ p (bs α β x) μ) (σ : H0) (c : Fin m) :
    magnusCoordHandleWords p μ (ρ σ (x c.castSucc)) = wordSeriesOne := by
  obtain ⟨ec, hec, hec1, hecρ⟩ := hH.2.2.2.2.2.1 c.castSucc
  obtain ⟨t, ht⟩ := hecρ σ
  have hM := isMagnusSeries_magnusCoordHandleWords hμ
  rw [ht, hM.2.2.1, hM.2.2.1, reducedMagnus_cusp_padic_power hμ c ec hec hec1, wordSeriesMul_one, ← hM.2.2.1, mul_inv_cancel]
  exact reducedMagnus_one hμ

theorem magnusCoordHandleWords_inv_last_cusp_atEveryPrime (hH : MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e) (hμ : IsMagnusSeries₂ p (bs α β x) μ) :
    magnusCoordHandleWords p μ (x (Fin.last m))⁻¹ = magnusCoordHandleWords p μ (w21_x (gn α β)) := by
  have hr : rel α β x = 1 := hH.2.2.2.1.2.2.1
  rw [AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector.last_cusp_eq_inv_of_relator_eq_one α β x hr, inv_inv, (isMagnusSeries_magnusCoordHandleWords hμ).2.2.1,
    magnusCoordHandleWords_list_prod_eq_one hμ (List.ofFn fun c : Fin m => x c.castSucc) (fun v hv => by
      obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hv
      exact reducedMagnus_cusp hμ c), wordSeriesMul_one]
  congr 2
  simp [gn, List.ofFn_eq_map]

theorem einv_cont_atEveryPrime (hH : MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e) : Continuous (einv p e) :=
  hH.2.2.2.2.2.2.1.comp continuous_inv

theorem einv_ofAdd_one_eq_last_inv_atEveryPrime (hH : MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e) :
    einv p e (Multiplicative.ofAdd 1) = (x (Fin.last m))⁻¹ := by
  simp only [einv, MonoidHom.coe_comp, Function.comp_apply, invMonoidHom_apply, map_inv]
  rw [hH.2.2.2.2.2.2.2.1]

theorem map_last_inv_eq_einv_chi_atEveryPrime (hH : MarkedGroupHypothesesAtEveryPrime p H0 V ρ α β x e) (σ : H0) :
    ρ σ (x (Fin.last m))⁻¹ = einv p e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) := by
  simp only [einv, MonoidHom.coe_comp, Function.comp_apply, invMonoidHom_apply, map_inv]
  rw [hH.2.2.2.2.2.2.2.2.1 σ]

end

end

end AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion
