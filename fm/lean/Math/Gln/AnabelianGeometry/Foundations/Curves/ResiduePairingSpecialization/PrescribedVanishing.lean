import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.AdmissibilitySpreading
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.PrincipalGenerator

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem existsVanishingRationalFunction_of_leR (hLeR : LocalEquationAuxiliaryC) : ExistsVanishingRationalFunction := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T W hT hW
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  set D : C.Dv := ∑ V ∈ T, Finsupp.single V 1 with hD
  have hDapp : ∀ V, D V = if V ∈ T then 1 else 0 := by
    intro V
    rw [hD, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  obtain ⟨G, hG, hGpt, -⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C hC (k0 K k Ω)
  have hDG : D ∈ RationallySpannedDivisors C (k0 K k Ω) := by
    refine (hG D).1 (mem_addSubgroup_of_support_rational C (k0 K k Ω) G hGpt (fun V hV => hT V ?_))
    by_contra h; exact (Finsupp.mem_support_iff.1 hV) (by rw [hDapp, if_neg h])
  obtain ⟨u, rd, rp, hR⟩ := jR_holds p K k Ω hp hU C hC (TrivialSpecialization Ω) (trivialSpecialization_ov _)
  have hrp : ∀ V, rp V = V := fun V =>
    ((placeSpecialization_of gn_holds₃ placeDivisorSecondStatement_holds p K k Ω hp hU C hC _ u rd rp (trivialSpecialization_ov _) hR).1 V V).2
      (fun f _ hf => ⟨hf, trivialSpecialization_to _⟩)
  have hinf : Infinite (k0 K k Ω ⊓ k0 K k Ω : IntermediateField K Ω) := by
    rw [inf_idem]; exact RationalPointChoice.k0_infinite hU
  obtain ⟨γ, hγL, hγu, hγ⟩ := hLeR p K k Ω hp hU C hC _ u rd rp (trivialSpecialization_ov _) hR
    (k0 K k Ω) D hDG (T ∪ W) hinf
  have hγ0 : γ ≠ 0 := by
    rintro rfl; rw [Valuation.map_zero] at hγu; exact zero_ne_one hγu
  refine ⟨γ, hγL, hγ0, fun V hV => ?_, fun V hV => ?_⟩
  · have ht := isUnif_chosen_uniformizer hC.1 V
    rw [hγ V (by rw [hrp]; exact Finset.mem_union_left _ hV) _ ht, hDapp, if_pos hV, zpow_one]
    exact ht.1
  · have ht := isUnif_chosen_uniformizer hC.1 V
    have h1 := hγ V (by rw [hrp]; exact Finset.mem_union_right _ hV) _ ht
    rw [hDapp, if_neg (hW V hV), zpow_zero] at h1
    apply (ValuationSubring.valuation_le_one_iff _ _).1
    rw [map_inv₀, h1, inv_one]

end PadicSections.G.Mv
