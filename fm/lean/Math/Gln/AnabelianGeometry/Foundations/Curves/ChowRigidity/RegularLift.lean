import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.RegularLift

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def RegularLiftValueIntegral : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
    ∀ (E : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (X : C.Dv) (γ : C.CurvePlace₂ → C.F)
      (h : C.F), Infinite (E ⊓ k0 K k Ω : IntermediateField K Ω) → DerOn E.toSubfield D →
      IsDerivationLiftToFunctions C E D δ → Δ.IsPolarPartOfDerivation E δ (Finsupp.single C.inf 0) → (∀ f ∈ C.FunctionSubfieldOver E, f ∈ u → δ f ∈ u) →
      X ∈ RationallySpannedDivisors C E → IsLocalEquationFamilyOver C E X γ → h ∈ Δ.FormsWithBoundedPoles 0 → h ∈ C.FunctionSubfieldOver (k0 K k Ω) →
      Δ.av δ 0 X γ h ∈ s.w

theorem regularLiftValueIntegral_of (hAv : LocalEquationTermAdditivity) (hLeR : LocalEquationAuxiliaryC) (hR2 : R2) : RegularLiftValueIntegral := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ s u rd rp hs hR E D δ X γ h hkE hDer hLf hKp hδu hX
    hγ hh hhk
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hc : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  set T := X.support.image rp with hT
  have hinf : Infinite (E ⊓ k0 K k Ω : IntermediateField K Ω) := hkE
  obtain ⟨γ0, hγ0E, hγ0u, hγ0v⟩ := hLeR p K k Ω hp hU C hC s u rd rp hs hR E X hX T hinf
  let γ' : C.CurvePlace₂ → C.F := fun V => if rp V ∈ T then γ0 else γ V
  have hLe' : IsLocalEquationFamilyOver C E X γ' := by
    intro V
    by_cases hV : rp V ∈ T
    · simp only [γ', if_pos hV]; exact ⟨hγ0E, fun τ hτ => hγ0v V hV τ hτ⟩
    · simp only [γ', if_neg hV]; exact hγ V
  have hav := (hAv p K k Ω hp hU C hC Δ E D δ 0 h X hDer hLf (Subfield.zero_mem _) hKp hh hX).1
    γ γ' hγ hLe'
  rw [hav]
  set φ : C.F := δ γ0 / γ0 * h with hφ
  have hsum : Δ.av δ 0 X γ' h = ∑ V ∈ X.support, Δ.rs V φ := by
    unfold CoordinateDerivation₂.av
    refine Finset.sum_congr rfl (fun V hV => ?_)
    have hVT : rp V ∈ T := Finset.mem_image_of_mem rp hV
    simp [γ', hVT, φ]
  rw [hsum]
  have hγ0m : γ0 ∈ u := (u.valuation_le_one_iff _).1 (le_of_eq hγ0u)
  have hγ0i : γ0⁻¹ ∈ u := by
    rw [← u.valuation_le_one_iff, map_inv₀, hγ0u, inv_one]
  have hφu : φ ∈ u := by
    rw [hφ, div_eq_mul_inv]
    exact u.mul_mem _ _ (u.mul_mem _ _ (hδu γ0 hγ0E hγ0m) hγ0i) (hR.2.2.2.1 h hhk).1
  have hreg : ∀ x : C.CurvePlace₂, rp x ∈ T → x ∉ X.support → Δ.rs x φ = 0 := by
    intro x hxT hxS
    have hX0 : X x = 0 := Finsupp.notMem_support_iff.1 hxS
    have hun := isUnif_un C hF x
    have hv1 : x.1.valuation γ0 = 1 := by rw [hγ0v x hxT _ hun, hX0, zpow_zero]
    have hm : γ0 ∈ x.1 := (x.1.valuation_le_one_iff _).1 (le_of_eq hv1)
    have hmi : γ0⁻¹ ∈ x.1 := by
      rw [← x.1.valuation_le_one_iff, map_inv₀, hv1, inv_one]
    have hdm : δ γ0 ∈ x.1 := by
      have := hKp x γ0 hγ0E hm
      simpa using this
    have hq : δ γ0 * γ0⁻¹ ∈ x.1 := x.1.mul_mem _ _ hdm hmi
    apply rs_eq_zero_of_div_dr_un_mem Δ hc hF x
    have := mul_div_dr_un_mem_of_mem_om_zero Δ hF x h _ hh hq
    rw [hφ, div_eq_mul_inv (δ γ0) γ0]; exact this
  rw [← Finset.sum_fiberwise_of_maps_to (s := X.support) (t := T) (g := rp)
    (fun V hV => Finset.mem_image_of_mem rp hV)]
  refine Finset.sum_induction _ (· ∈ s.w) (fun a b ha hb => s.w.add_mem _ _ ha hb)
    s.w.zero_mem (fun y hy => ?_)
  obtain ⟨-, -, hTo⟩ := hR2 p K k Ω hp hU C hC Δ s u rd rp hs hR ⟨φ, hφu⟩ y
  have heq : (∑ᶠ (x : C.CurvePlace₂) (_ : rp x = y), Δ.rs x φ) =
      ∑ V ∈ X.support with rp V = y, Δ.rs V φ := by
    have := finsum_mem_eq_sum_of_inter_support_eq (fun x => Δ.rs x φ)
      (s := {x | rp x = y}) (t := X.support.filter (fun V => rp V = y)) (by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support,
          Finset.coe_filter, Finsupp.mem_support_iff]
        constructor
        · rintro ⟨hx, hne⟩
          refine ⟨⟨?_, hx⟩, hne⟩
          by_contra hX0
          exact hne (hreg x (hx ▸ hy) (Finsupp.notMem_support_iff.2 hX0))
        · rintro ⟨⟨-, hx⟩, hne⟩; exact ⟨hx, hne⟩)
    exact this
  rw [← heq]
  exact hTo.1

end PadicSections.G.Mv
