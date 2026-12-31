import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.RegularDifferentials
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.SpecializationSums

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem derivationReductionSpecialization_of (hAv : LocalEquationTermAdditivity) (hLeR : LocalEquationAuxiliaryC) (hR2 : R2) : DerivationReductionSpecialization := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ s u rd rp hs hR E D δ x X γ h hinf hDer hLf hxE hKp
    hδu hxT hX hγ hh hhk
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hc : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  set T := X.support.image rp with hT
  obtain ⟨γ0, hγ0E, hγ0u, hγ0v⟩ := hLeR p K k Ω hp hU C hC s u rd rp hs hR E X hX T hinf
  have hsx : ∀ V : C.CurvePlace₂, rp V ∈ T → Finsupp.single C.inf x V = 0 := by
    intro V hV
    rcases hxT with h0 | hne
    · rw [h0, Finsupp.single_zero, Finsupp.zero_apply]
    · rw [Finsupp.single_apply, if_neg]
      rintro rfl
      obtain ⟨W, hW, hWe⟩ := Finset.mem_image.1 hV
      exact hne W hW hWe
  let γ' : C.CurvePlace₂ → C.F := fun V => if rp V ∈ T then γ0 else γ V
  have hLe' : IsLocalEquationFamilyOver C E X γ' := by
    intro V
    by_cases hV : rp V ∈ T
    · simp only [γ', if_pos hV]; exact ⟨hγ0E, fun τ hτ => hγ0v V hV τ hτ⟩
    · simp only [γ', if_neg hV]; exact hγ V
  have hav := (hAv p K k Ω hp hU C hC Δ E D δ x h X hDer hLf hxE hKp hh hX).1 γ γ' hγ hLe'
  set φ : C.F := δ γ0 / γ0 * h with hφ
  have hsum : Δ.av δ x X γ' h = ∑ V ∈ X.support, Δ.rs V φ := by
    unfold CoordinateDerivation₂.av
    refine Finset.sum_congr rfl (fun V hV => ?_)
    have hVT : rp V ∈ T := Finset.mem_image_of_mem rp hV
    simp [γ', hVT, φ, hsx V hVT]
  have hγ0m : γ0 ∈ u := (u.valuation_le_one_iff _).1 (le_of_eq hγ0u)
  have hγ0i : γ0⁻¹ ∈ u := by
    rw [← u.valuation_le_one_iff, map_inv₀, hγ0u, inv_one]
  have hφu : φ ∈ u := by
    rw [hφ, div_eq_mul_inv]
    exact u.mul_mem _ _ (u.mul_mem _ _ (hδu γ0 hγ0E hγ0m) hγ0i) (hR.2.2.2.1 h hhk).1
  refine ⟨γ0, hγ0E, hγ0u, hγ0v, hφu, ?_⟩
  rw [hav, hsum]
  have hreg : ∀ y : C.CurvePlace₂, rp y ∈ T → y ∉ X.support → Δ.rs y φ = 0 := by
    intro y hyT hyS
    have hX0 : X y = 0 := Finsupp.notMem_support_iff.1 hyS
    have hun := isUnif_un C hF y
    have hv1 : y.1.valuation γ0 = 1 := by rw [hγ0v y hyT _ hun, hX0, zpow_zero]
    have hm : γ0 ∈ y.1 := (y.1.valuation_le_one_iff _).1 (le_of_eq hv1)
    have hmi : γ0⁻¹ ∈ y.1 := by
      rw [← y.1.valuation_le_one_iff, map_inv₀, hv1, inv_one]
    have hdm : δ γ0 ∈ y.1 := by
      have := hKp y γ0 hγ0E hm
      rw [hsx y hyT, zero_mul, sub_zero] at this
      exact this
    have hq : δ γ0 * γ0⁻¹ ∈ y.1 := y.1.mul_mem _ _ hdm hmi
    apply rs_eq_zero_of_div_dr_un_mem Δ hc hF y
    have := mul_div_dr_un_mem_of_mem_om_zero Δ hF y h _ hh hq
    rw [hφ, div_eq_mul_inv (δ γ0) γ0]; exact this
  rw [← Finset.sum_fiberwise_of_maps_to (s := X.support) (t := T) (g := rp)
    (fun V hV => Finset.mem_image_of_mem rp hV)]
  refine specialization_to_sum s T _ _ (fun y hy => ?_)
  obtain ⟨-, -, hTo⟩ := hR2 p K k Ω hp hU C hC Δ s u rd rp hs hR ⟨φ, hφu⟩ y
  have heq : (∑ᶠ (z : C.CurvePlace₂) (_ : rp z = y), Δ.rs z φ) =
      ∑ V ∈ X.support with rp V = y, Δ.rs V φ := by
    have := finsum_mem_eq_sum_of_inter_support_eq (fun z => Δ.rs z φ)
      (s := {z | rp z = y}) (t := X.support.filter (fun V => rp V = y)) (by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support,
          Finset.coe_filter, Finsupp.mem_support_iff]
        constructor
        · rintro ⟨hz, hne⟩
          refine ⟨⟨?_, hz⟩, hne⟩
          by_contra hX0
          exact hne (hreg z (hz ▸ hy) (Finsupp.notMem_support_iff.2 hX0))
        · rintro ⟨⟨-, hz⟩, hne⟩; exact ⟨hz, hne⟩)
    exact this
  rw [← heq]
  exact hTo

end PadicSections.G.Mv
