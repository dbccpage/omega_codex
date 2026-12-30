import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.DegreeOnePlace
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.OrdinaryInvariance
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Descent
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Continuity
import Gln.AnabelianGeometry.Foundations.LFunctions.Vanishing.Powers
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.FrobeniusExistence
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ConstantsInValuationRing
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.InfinitelyManyPlaces
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ExtensionToClosure

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open OrdinaryFrobeniusCriterion OrdinaryConstantExtensionIff

theorem below_comap_eq_comap_val {K : Type} [Field K] {M : IntermediateField K (HE.Cl K)}
    (φ : HE.Cl M ≃+* HE.Cl K)
    (hφ : ∀ x : M, φ (algebraMap M (HE.Cl M) x) = ((RingEquiv.refl M) x : HE.Cl K))
    (w : ValuationSubring (HE.Cl K)) :
    HE.below (w.comap φ.toRingHom) = w.comap M.val.toRingHom := by
  ext x
  simp only [HE.below, ValuationSubring.mem_comap]
  show φ (algebraMap M (HE.Cl M) x) ∈ w ↔ _
  rw [hφ]
  exact Iff.rfl

theorem comap_below_comap_eq_below {K : Type} [Field K] {M : IntermediateField K (HE.Cl K)}
    (φ : HE.Cl M ≃+* HE.Cl K)
    (hφ : ∀ x : M, φ (algebraMap M (HE.Cl M) x) = ((RingEquiv.refl M) x : HE.Cl K))
    (w : ValuationSubring (HE.Cl K)) :
    (HE.below (w.comap φ.toRingHom)).comap (algebraMap K M) = HE.below w := by
  ext x
  simp only [HE.below, ValuationSubring.mem_comap]
  show φ (algebraMap M (HE.Cl M) (algebraMap K M x)) ∈ w ↔ _
  rw [hφ]
  exact Iff.rfl

theorem redA_holds : ReductionToRationalOrdinaryPlace := by
  intro hX l p _ hp hlp v hvp ka K _ _ _ _ _ hK E _ _ _ _ _ j W hW hex
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨w0, hw0, hO⟩ := hex
  obtain ⟨M, hFD, -, F, _, _, _, _, hF, hdeg⟩ := ConstantExtensionDegreeOnePlace.main p ka K hK frobEx_holds w0 hw0
  haveI : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  obtain ⟨φ, hφ, Φ, hΦ, -, hcomp⟩ := galois_group_transport K M M (RingEquiv.refl M)
  have hb := below_comap_eq_comap_val φ hφ w0
  have hs0 : w0.comap M.val.toRingHom ≠ ⊤ := by
    rw [← hb]; exact PlaceBelowFiniteField.below_ne_top _ (comap_ne_top φ w0 hw0)
  let x0 : B.HPlace F M := ⟨w0.comap M.val.toRingHom, fun c => constantsMemValuationRing_holds F M _ c, hs0⟩
  have hOrd := ordIff l v j W hW.1.2 ordinaryIffOfPowEq_holds p hvp φ Φ hcomp (frobEx_holds ka K hK)
    (frobEx_holds F M hF)
  have hfin := hX l p hp hlp v hvp F M hF E j (wT W Φ) (GoodRepConstantExtension.good l W φ Φ hΦ hcomp hW)
    x0 (hdeg x0 rfl) (w0.comap φ.toRingHom) hb ((hOrd w0 hw0).2 hO)
  refine (hfin.image fun s' => s'.comap (algebraMap K M)).subset ?_
  rintro s ⟨hs, w, hw, hnO⟩
  have hwne := ne_top_of_below_eq hw hs
  refine ⟨HE.below (w.comap φ.toRingHom), ⟨PlaceBelowFiniteField.below_ne_top _ (comap_ne_top φ w hwne),
    w.comap φ.toRingHom, rfl, fun h => hnO ((hOrd w hwne).1 h)⟩, ?_⟩
  rw [← hw]
  exact comap_below_comap_eq_below φ hφ w

theorem redB_holds : ReductionToRationalPlace := by
  intro hX l p _ hp hlp v hvp ka K _ _ _ _ _ hK E _ _ _ _ _ j W hW hnD
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI := infPl_holds ka K hK
  obtain ⟨s0⟩ : Nonempty (B.HPlace ka K) := inferInstance
  obtain ⟨w0, hw0b⟩ := liftEx_holds K s0.1
  have hw0 := ne_top_of_below_eq hw0b s0.2.2
  obtain ⟨M, hFD, hfix, F, _, _, _, _, hF, hdeg⟩ := ConstantExtensionDegreeOnePlace.main p ka K hK frobEx_holds w0 hw0
  haveI : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  obtain ⟨φ, hφ, Φ, hΦ, -, hcomp⟩ := galois_group_transport K M M (RingEquiv.refl M)
  have hb := below_comap_eq_comap_val φ hφ w0
  have hs0 : w0.comap M.val.toRingHom ≠ ⊤ := by
    rw [← hb]; exact PlaceBelowFiniteField.below_ne_top _ (comap_ne_top φ w0 hw0)
  let x0 : B.HPlace F M := ⟨w0.comap M.val.toRingHom, fun c => constantsMemValuationRing_holds F M _ c, hs0⟩
  have hOrd := ordIff l v j W hW.1.2 ordinaryIffOfPowEq_holds p hvp φ Φ hcomp (frobEx_holds ka K hK)
    (frobEx_holds F M hF)
  obtain ⟨w', hw', hnO⟩ := hX l p hp hlp v hvp F M hF E j (wT W Φ)
    (GoodRepConstantExtension.good l W φ Φ hΦ hcomp hW)
    (fun hD => hnD (GoodRepConstantExtension.deg p W φ Φ hcomp hfix hD)) x0 (hdeg x0 rfl)
  have hsne := comap_symm_ne_top φ w' hw'
  refine ⟨w'.comap φ.symm.toRingHom, hsne, fun hO => hnO ?_⟩
  have e : (w'.comap φ.symm.toRingHom).comap φ.toRingHom = w' := by
    ext a
    show φ.symm (φ a) ∈ w' ↔ a ∈ w'
    rw [RingEquiv.symm_apply_apply]
  rw [← e]
  exact (hOrd _ hsne).2 hO

end FunctionFieldLFunctionRoots
end G
end PadicSections
