import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.CanonicalGenerators
import Gln.AnabelianGeometry.Foundations.Families.TowerTransport.RationalFunctionField

noncomputable section

namespace PadicSections
namespace G
namespace TowerTransportProof

open B HR CompatibleAutomorphismTransport ValuationSubringImage₂ TowerTransport₂ StabilizerTransport CanonicalGeneratorTransport₃ RatFuncConstantsAut

variable {k : Type} [Field k]

theorem compat_ratFuncConstantAut (σ : k ≃+* k) : Compat σ (ratFuncConstantsEquiv σ) := fun c => ratFuncConstantsEquiv_C σ c

theorem overPt_iff (σ : k ≃+* k) {V V' : HPlace k (RatFunc k)} (hV : PlacesCorrespond (ratFuncConstantsEquiv σ) V V')
    (x : Option k) : OverPt x V ↔ OverPt (Option.map σ x) V' := by
  rcases x with _ | c
  · change 1 < V.1.valuation RatFunc.X ↔ 1 < V'.1.valuation RatFunc.X
    have h := valuation_le_iff_map_of_mem_iff (ratFuncConstantsEquiv σ) hV RatFunc.X 1
    simp only [map_one, ratFuncConstantsEquiv_X] at h
    rw [← not_le, ← not_le, h]
  · change V.1.valuation (RatFunc.X - algebraMap k (RatFunc k) c) < 1 ↔
      V'.1.valuation (RatFunc.X - algebraMap k (RatFunc k) (σ c)) < 1
    rw [valuation_lt_one_iff_map_of_mem_iff (ratFuncConstantsEquiv σ) hV, map_sub, ratFuncConstantsEquiv_X, ratFuncConstantsEquiv_C]

theorem placeSets_correspond_of_iff (σ : k ≃+* k) (P P' : HPlace k (RatFunc k) → Prop)
    (h : ∀ V V', PlacesCorrespond (ratFuncConstantsEquiv σ) V V' → (P V ↔ P' V')) :
    PlaceSetsCorrespond (ratFuncConstantsEquiv σ) {V | P V} {V | P' V} := by
  constructor
  · intro V hV
    have h1 : PlacesCorrespond (ratFuncConstantsEquiv σ).symm (placePullback (compat_symm (compat_ratFuncConstantAut σ)) V) V := placePullback_plC _ V
    have h2 : PlacesCorrespond (ratFuncConstantsEquiv σ) V (placePullback (compat_symm (compat_ratFuncConstantAut σ)) V) := by
      simpa only [RingEquiv.symm_symm] using placesCorrespond_symm h1
    exact ⟨_, (h _ _ h2).1 hV, h2⟩
  · intro V' hV'
    exact ⟨placePullback (compat_ratFuncConstantAut σ) V', (h _ V' (placePullback_plC _ V')).2 hV', placePullback_plC _ V'⟩

theorem towerTransportAlongConstants_holds : TowerTransportAlongConstants := by
  intro k _ l n a a' σ _ _ _ _ ha
  have hk : Compat σ (ratFuncConstantsEquiv σ) := compat_ratFuncConstantAut σ
  let th : AlgebraicClosure (RatFunc k) ≃+* AlgebraicClosure (RatFunc k) :=
    IsAlgClosure.equivOfEquiv _ _ (ratFuncConstantsEquiv σ)
  have hL : Compat (ratFuncConstantsEquiv σ) th := fun x => IsAlgClosure.equivOfEquiv_algebraMap _ _ (ratFuncConstantsEquiv σ) x
  have hS : PlaceSetsCorrespond (ratFuncConstantsEquiv σ) (ptS a) (ptS a') := placeSets_correspond_of_iff σ _ _ (fun V V' hV => by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, by rw [ha i]; exact (overPt_iff σ hV _).1 hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, (overPt_iff σ hV _).2 (by rw [← ha i]; exact hi)⟩)
  let Th := tT hk hL l hS
  have hc : Compat (ratFuncConstantsEquiv σ) Th := compat_tT hk hL l hS
  let θ : MarkedLineGaloisGroup l a ≃ₜ* MarkedLineGaloisGroup l a' :=
    { toMulEquiv := deC hk hL l hS
      continuous_toFun := continuous_towerConjugation hk hL l hS
      continuous_invFun := continuous_towerConjugation_symm hk hL l hS }
  refine ⟨Th, θ, ?_, ?_, fun s x => rfl, ?_⟩
  · change Th (algebraMap (RatFunc k) _ RatFunc.X) = algebraMap (RatFunc k) _ RatFunc.X
    rw [hc, ratFuncConstantsEquiv_X]
  · intro c
    change Th (algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) c)) =
      algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) (σ c))
    rw [hc, ratFuncConstantsEquiv_C]
  · intro i W hW
    obtain ⟨W', hR⟩ := exists_related_towerPlace_right Th hc hk W
    have hSi : PlaceSetsCorrespond (ratFuncConstantsEquiv σ) {V | OverPt (a i) V} {V | OverPt (a' i) V} :=
      placeSets_correspond_of_iff σ _ _ (fun V V' hV => by rw [ha i]; exact overPt_iff σ hV _)
    exact ⟨W', over_of hc hSi hR hW, stab_map Th hc hR,
      fun b z si hsi => isCanonicalGeneratorAtLevel_conjAutMulEquiv hk Th hc hR z si hsi⟩

end TowerTransportProof
end G
end PadicSections
