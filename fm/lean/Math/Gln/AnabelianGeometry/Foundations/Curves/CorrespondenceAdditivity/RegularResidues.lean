import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.ConstantDivisorStatement
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.TrivialPoint
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem residue_regular_mul_regularForm_eq_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (V : C.CurvePlace₂) (a : C.F) (ha : a ∈ V.1) (η : C.F)
    (hη : η ∈ Δ.FormsWithBoundedPoles 0) : Δ.rs V (a * η) = 0 := by
  have ht := isUnif_chosen_uniformizer hC.1 V
  apply residue_eq_zero_of_regular hp hU hC Δ V
  have hvt := B.Voc_unif_ne_zero V ht
  have hL := (PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 hη) V (un C V) ht
  have hL' : V.1.valuation η ≤ V.1.valuation (un C V) ^ (-(Δ.K₀ V)) := by
    simpa using hL
  rw [map_div₀, map_mul, Δ.hK V _ ht, div_eq_mul_inv, ← zpow_neg, neg_neg, mul_assoc]
  have e1 : V.1.valuation η * V.1.valuation (un C V) ^ Δ.K₀ V ≤ 1 := by
    calc V.1.valuation η * V.1.valuation (un C V) ^ Δ.K₀ V
        ≤ V.1.valuation (un C V) ^ (-(Δ.K₀ V)) * V.1.valuation (un C V) ^ Δ.K₀ V :=
          mul_le_mul_left hL' _
      _ = 1 := by rw [← zpow_add₀ hvt, neg_add_cancel, zpow_zero]
  exact mul_le_one' ((ValuationSubring.valuation_le_one_iff _ _).2 ha) e1

theorem pairingIndependentAdmissible_holds : PairingIndependentAdmissible := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hPg X ξ ζ ζ' hadm hξ hζ hζ' η
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hreg : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), f ∈ P.1 :=
    ((genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P).1.1 hPg
  have hF := hC'.1
  have key : ∀ U ∈ (ζ - ζ').support, (ζ - ζ') U ∈ U.1 := by
    intro U hUs
    have hUpt : C'.IsRationalPointOver (k0 K k Ω) U := by
      rcases Finset.mem_union.1 (Finsupp.support_sub hUs) with h | h
      · exact hζ.2.1 U h
      · exact hζ'.2.1 U h
    by_contra hpole
    set θ := (ζ - ζ') U with hθ
    have hθL : θ ∈ C'.FunctionSubfieldOver (k0 K k Ω) := by
      rw [hθ, Finsupp.sub_apply]; exact sub_mem (hζ.1 U) (hζ'.1 U)
    have hθ0 : θ ≠ 0 := by rintro h0; exact hpole (h0 ▸ zero_mem _)
    set g := θ⁻¹ with hg
    have hgL : g ∈ C'.FunctionSubfieldOver (k0 K k Ω) := inv_mem hθL
    have hvθ : 1 < U.1.valuation θ := by
      by_contra h; exact hpole ((ValuationSubring.valuation_le_one_iff _ _).1 (not_lt.1 h))
    have hvg : U.1.valuation g < 1 := by
      rw [hg, map_inv₀]; exact inv_lt_one_of_one_lt₀ hvθ
    have hgU : g ∈ U.1 := (ValuationSubring.valuation_le_one_iff _ _).1 hvg.le
    have hvlU : C'.vl U g = 0 := PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃ C' U g 0 (by simpa using hvg)
    obtain ⟨s, hext, hrp⟩ := (placeDivisorEleventhStatement_of jR_holds p K k Ω hp hU C' hC' (k0 K k Ω) P le_rfl hPg).1
      (TrivialSpecialization Ω) U (trivialSpecialization_ov _)
    have hs : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hext c hc c (trivialSpecialization_to c)
    obtain ⟨u, rd, rp, hR⟩ := jR_holds p K k Ω hp hU C hC s hs
    obtain ⟨u', rd', rp', hR'⟩ := jR_holds p K k Ω hp hU C' hC' s hs
    have hPU : rp' P = U := hrp u' rd' rp' hR'
    obtain ⟨f, Df, Y, hf, hDf, hsp⟩ := hadm s u rd rp hs hR
    have h₁ := hζ.2.2 s u rd rp u' rd' rp' hs hR hR' f Df Y hf hDf hsp
    have h₂ := hζ'.2.2 s u rd rp u' rd' rp' hs hR hR' f Df Y hf hDf hsp
    rw [hPU] at h₁ h₂
    have hsub : C'.vl P θ = C'.vl P (ζ U) - C'.vl P (ζ' U) := by
      have e := PlaceValueLinearity.value_add₂ C' hF P (ζ U - ζ' U) (ζ' U) (hreg _ (sub_mem (hζ.1 U) (hζ'.1 U)))
        (hreg _ (hζ'.1 U))
      rw [sub_add_cancel] at e
      rw [hθ, Finsupp.sub_apply, e]; ring
    have hmem : C'.vl P θ ∈ s.w := by
      have := sub_mem h₂ h₁
      rw [hsub]; convert this using 1; ring
    obtain ⟨hgu, hrdg⟩ := hR'.2.2.2.1 g hgL
    obtain ⟨-, hTo⟩ := hR'.2.2.2.2.2.2.2.1 ⟨g, hgu⟩ U (fun x hx =>
      (hR'.2.2.2.2.2.1 x g hgL (by rw [hx]; exact hgU)).1)
    obtain ⟨hgw, hρ⟩ := hTo P hPU
    simp only [hrdg, hvlU] at hρ
    have hprod : C'.vl P θ * C'.vl P g = 1 := by
      rw [← PlaceValueLinearity.value_mul₃ C' hF P θ g (hreg _ hθL) (hreg _ hgL), hg, mul_inv_cancel₀ hθ0,
        ← map_one (algebraMap Ω C'.F), PlaceValueLinearity.value_algebraMap₃]
    have h1 : (⟨C'.vl P θ, hmem⟩ : s.w) * ⟨C'.vl P g, hgw⟩ = 1 := Subtype.ext hprod
    have h2 := congrArg s.ρ h1
    rw [map_mul, map_one, hρ, mul_zero] at h2
    exact zero_ne_one h2
  have hz : Δ'.pr (ζ - ζ') η = 0 := by
    unfold CoordinateDerivation₂.pr Finsupp.sum
    refine Finset.sum_eq_zero fun U hUs => ?_
    exact residue_regular_mul_regularForm_eq_zero hp hU hC' Δ' U _ (key U hUs) η η.2
  have e : ζ = (ζ - ζ') + ζ' := by abel
  rw [e, adelePairing_add_left hp hU hC' Δ', hz, zero_add]

end PadicSections.G.Mv
