import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.DivisorProductInverse
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.ConstantExtensionDivisor
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.Stabilizer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.DivisorOfFunction
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Main02
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.Reduction
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.Part02
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.Part04
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.Part05
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.GeometricPowers

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem indexRatioProductOverDivisorOne_of (hb1 : SeparableCoverExists) (hb2 : CharacterIndexDescendsToCover) (hb3 : SeparableCoverNormOrder) (hb4 : SeparableCoverTsenNorm)
    (hb5 : SeparableCoverNormEquivariant) (hb6 : SeparableCoverHilbertNinety) : IndexRatioProductOverDivisorOne := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK et hop hin hord ph hph a D ha hD T hT
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  obtain ⟨N, hN⟩ := hb1 l p hp hlp ka K hK et hop hin hord
  have hLN : constantExtensionSubfield p K ≤ N := hN.1.1
  have hk : ClosureConstantField (K := K) p ≤ N := isCharacterCover_k hN.1
  have hNs : ∀ s : GK K, ∀ z ∈ N, s z ∈ N := hN.1.2.1
  letI algL := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  letI algN := SubfieldInclusionAlgebra hk
  letI algLN := characterCoverAlgebra hLN
  have hst := unramifiedCharacterTrivialOnStabilizer_holds l p hp hlp ka K hK et hop hin
  have hb2' := hb2 l p hp hlp ka K hK et hop hin hord N hN.1
  obtain ⟨hAC, hFL⟩ := isFunField_constantExtension₂ hp hK
  have hFN : B.IsFunField (ClosureConstantField (K := K) p) N :=
    functionFieldOverClosureConstants_holds p hp ka K hK N hk (fun a => hLN (constantExtensionSubfield_K a)) hN.1.2.2.2 hAC
  obtain ⟨E, hE, hEsupp, hEval⟩ := constantExtensionDivisorMultiplicity_holds p hp ka K hK a D ha hD T hT
  set cL : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) → (PadicAlgCl l)ˣ := fun P => frobeniusIndexRatio p et ph P.1
  have hA := divisorProd_stepA (p := p) cL D T hT E hEsupp hEval
  show ∏ x ∈ D.support, (∏ P ∈ T x, cL P) ^ D x = 1
  rw [hA]
  set aL : constantExtensionSubfield p K := ⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩
  have haL : aL ≠ 0 := fun e => ha ((map_eq_zero_iff _ (algebraMap K (Cl K)).injective).1
    (congrArg Subtype.val e))
  obtain ⟨b, hb0, hbN⟩ := hb4 l p hp hlp ka K hK et hop hin hord N hN aL haL
  set Db := divisorOfFunction hFN b
  have hDb := absDivisorC_spec hFN hb0
  have hb3' := hb3 l p hp hlp ka K hK et hop hin hord N hN b hb0 Db E hDb (by rw [hbN]; exact hE)
  have hB : divisorProdPow cL E = divisorProdPow (cL ∘ coverPlaceBelow hLN) Db := by
    refine (divisorProdPow_comp_eq_of_fiberwise_sum (coverPlaceBelow hLN) cL Db E fun P => ?_).symm
    rw [hb3' P]
    exact Finset.sum_congr (Finset.filter_congr fun P' _ => coverPlace_resOver hLN P' P) fun _ _ => rfl
  rw [hB]
  have hC : ∀ P', (cL ∘ coverPlaceBelow hLN) P' = coverPlaceIndex et N hk (B.HPlace.push (stableSubfieldAut N hk hNs ph) P') * (coverPlaceIndex et N hk P')⁻¹ := by
    intro P'
    have hw := coverBaseValuation_ne_top N P'.2.2
    have hres : (coverPlaceBelow hLN P').1 = (coverBaseValuation N P'.1).comap (algebraMap (constantExtensionSubfield p K) (Cl K)) := by
      rw [coverPlace_resVal, ← comap_comap_inclusion_constantExtension hLN, comap_coverBaseValuation]
    show frobeniusIndexRatio p et ph (coverPlaceBelow hLN P').1 = _
    rw [hres, frobeniusIndexRatio_eq_index_act_mul_inv et (hst) hp (ka := ka) ph _ hw, coverPlaceIndex_push et N hk hNs hb2' ph P']
    rfl
  rw [show (cL ∘ coverPlaceBelow hLN) = fun P' => coverPlaceIndex et N hk (B.HPlace.push (stableSubfieldAut N hk hNs ph) P') * (coverPlaceIndex et N hk P')⁻¹ from funext hC,
    divisorProdPow_mul, divisorProdPow_inv]
  have hpush : divisorProdPow (fun P' => coverPlaceIndex et N hk (B.HPlace.push (stableSubfieldAut N hk hNs ph) P')) Db = divisorProdPow (coverPlaceIndex et N hk) (B.HDiv.push (stableSubfieldAut N hk hNs ph) Db) := by
    rw [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, divisorProdPow_map]; rfl
  rw [hpush, ← divisorProdPow_sub]
  obtain ⟨σ, hσ, hgen⟩ := exists_geometric_generator_of_prime_pow_order hp et hord
  set bph : N := (stableSubfieldAut N hk hNs ph).σ b
  have hbph0 : bph ≠ 0 := by simpa [bph] using hb0
  set z : N := bph / b
  have hnz : Algebra.norm (constantExtensionSubfield p K) z = 1 := by
    have h5 := hb5 l p hp hlp ka K hK et hop hin hord N hN ph b
    have hn1 : Algebra.norm (constantExtensionSubfield p K) bph = aL := by
      apply Subtype.ext
      have e1 : bph = (⟨ph b, hNs ph b b.2⟩ : N) := rfl
      rw [e1, h5, hbN]
      exact AlgEquiv.commutes ph a
    have hm : z * b = bph := div_mul_cancel₀ _ hb0
    have h2 := congrArg (Algebra.norm (constantExtensionSubfield p K)) hm
    rw [map_mul, hn1, hbN] at h2
    exact (mul_eq_right₀ haL).1 h2
  obtain ⟨h, hh0, hzh⟩ := hb6 l p hp hlp ka K hK et hop hin hord N hN σ hσ hgen z hnz
  set Dh := divisorOfFunction hFN h
  have hDh := absDivisorC_spec hFN hh0
  have hDz : B.IsDivOf (ClosureConstantField (K := K) p) N z (B.HDiv.push (stableSubfieldAut N hk hNs ph) Db - Db) := by
    have h1 := isDivOf_push₄ (stableSubfieldAut N hk hNs ph) hDb
    have h2 : B.IsDivOf (ClosureConstantField (K := K) p) N b⁻¹ (-Db) := fun V t ht => by
      rw [map_inv₀, hDb V t ht, Finsupp.neg_apply, zpow_neg]
    have := isDivOf_mul₁₁ h1 h2
    rwa [← sub_eq_add_neg, ← div_eq_mul_inv] at this
  have hDz' : B.IsDivOf (ClosureConstantField (K := K) p) N z (B.HDiv.push (stableSubfieldAut N hk hNs σ) Dh - Dh) := by
    have h1 := isDivOf_push₄ (stableSubfieldAut N hk hNs σ) hDh
    have h2 : B.IsDivOf (ClosureConstantField (K := K) p) N h⁻¹ (-Dh) := fun V t ht => by
      rw [map_inv₀, hDh V t ht, Finsupp.neg_apply, zpow_neg]
    have := isDivOf_mul₁₁ h1 h2
    have hz : (stableSubfieldAut N hk hNs σ).σ h * h⁻¹ = z := by
      apply Subtype.ext
      have e1 : (((stableSubfieldAut N hk hNs σ).σ h : N) : Cl K) = σ (h : Cl K) := rfl
      rw [Subfield.coe_mul, e1, ← hzh, Subfield.coe_inv, mul_assoc, mul_inv_cancel₀
        (fun e => hh0 (Subtype.ext e)), mul_one]
    rw [← sub_eq_add_neg, hz] at this
    exact this
  rw [isDivOf_unique₈ hFN hDz hDz', divisorProdPow_sub]
  have hω : ∀ P', coverPlaceIndex et N hk (B.HPlace.push (stableSubfieldAut N hk hNs σ) P') = et σ * coverPlaceIndex et N hk P' := by
    intro P'
    rw [coverPlaceIndex_push et N hk hNs hb2' σ P', valuationCharacterIndex_act et hst hp (ka := ka) σ hσ _
      (coverBaseValuation_ne_top N P'.2.2)]
    rfl
  have hpush2 : divisorProdPow (coverPlaceIndex et N hk) (B.HDiv.push (stableSubfieldAut N hk hNs σ) Dh) = divisorProdPow (fun _ => et σ) Dh * divisorProdPow (coverPlaceIndex et N hk) Dh := by
    rw [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, divisorProdPow_map, ← divisorProdPow_mul]
    exact congrArg (fun f => divisorProdPow f Dh) (funext hω)
  rw [hpush2, divisorProdPow_const, mul_assoc, mul_inv_cancel, mul_one]
  have hdeg := PrincipalDegreeZero.mem_Div0_of_mem_Prin hFN ⟨h, hh0, hDh⟩
  have hdeg' : B.HDiv.deg Dh = 0 := hdeg
  unfold B.HDiv.deg at hdeg'
  have e : (Dh.sum fun _ n => n) = Dh.sum fun V n => n * (V.deg : ℤ) := by
    refine Finsupp.sum_congr fun V _ => ?_
    rw [PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hFN V]; simp
  rw [e, hdeg', zpow_zero]

theorem reciprocity_of_separableCover (hb1 : SeparableCoverExists) (hb3 : SeparableCoverNormOrder) : GaloisCharacterReciprocity :=
  reciprocity_of_indexRatioProductOverDivisorOne unramifiedCharacterTrivialOnStabilizer_holds (indexRatioProductOverDivisorOne_of hb1 characterIndexDescendsToCover_holds hb3 separableCoverTsenNorm_holds
    separableCoverNormEquivariant_holds separableCoverHilbertNinety_holds)

end FunctionFieldLFunctionRoots
end G
end PadicSections
