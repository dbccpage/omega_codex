import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Separation.MultisetTensorProducts
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.IsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparationParameterNumber
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IsobaricUniqueness

theorem main : GeneralLinearForms.ProductsFromTransfers.St_a1 → EisensteinSums.VandermondeMomentUniqueness → PlacesOverLevelProperties → St_pt → SeparationFromLiftIdentity := by
  intro ha1 hvd hov hpt F K M _ _ _ _ _ _ _ _ _ o N N₁ S S₀ S₁ SM c D n n' Dl B u₀ hS hc hD hL hu hP hp
  obtain ⟨hN, hdv, -, hS1, hSM⟩ := hS
  have hv0 : gU o u₀ ∉ S := by
    let _ := o.toRingHom.toAlgebra
    intro h
    exact hu ((hov.2.2.1 K M N₁ S₁ SM hS1 hSM u₀).2 (hov.2.2.2.1 K N N₁ S S₁ hN hS1 hdv h))
  have hf : gF o u₀ = 1 := by
    let _ := o.toRingHom.toAlgebra
    have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq fun x => (o.commutes x).symm
    have h := ((hpt F K).2.2.2 M u₀).2
    rw [show u₀.asIdeal.inertiaDeg (𝓞 F) = 1 from hP] at h
    exact Nat.eq_one_of_mul_eq_one_left h.symm
  have hUB : evO (B.bind Dl) u₀ = evO B (gU o u₀) := by
    rw [evalTerms_eq_bind_singleton, evalTerms_eq_bind_singleton, Multiset.bind_assoc]
    refine Multiset.bind_congr fun x _ => ?_
    rw [← evalTerms_eq_bind_singleton, hL x u₀ hu, gR, hf]
    simp
  obtain ⟨nU, -, hU⟩ := ha1 M SM _ (isSum (B.bind Dl))
  obtain ⟨nB, -, hB⟩ := ha1 K S _ (isSum B)
  have heq : evO (B.bind Dl) u₀ = ten (c (gU o u₀)) (D (gU o u₀)) := by
    refine hvd.2 _ _ ?_ fun j hj => ?_
    · rw [Multiset.mem_add]
      rintro (h | h)
      · exact (hU u₀ hu).2 h
      · exact zero_notMem_ten₂ _ _ (hc _ hv0).2 (hD _ hv0).2 h
    · have h := hp ⟨(u₀, ⟨j, hj⟩), hu, hP⟩ rfl
      rw [sum_app] at h
      have h2 := sum_map_eq_powerSum_evalTerms (B.bind Dl) (u₀, ⟨j, hj⟩)
      simp only [fM] at h
      rw [h2] at h
      rw [powerSum_tensor₇]
      simpa [RecurrencesAndSeparation.ph, ps] using h
  intro v hv
  have h1 : (evO B (gU o u₀)).card = n * n' := by
    rw [← hUB, heq, card_tensor_eq_mul₂, (hc _ hv0).1, (hD _ hv0).1]
  exact ((hB v hv).1.trans (hB _ hv0).1.symm).trans h1

end GeneralLinearForms.Proofs₂.SeparationParameterNumber
