import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.TwistedCentralizer

noncomputable section

namespace PadicSections
namespace G
namespace LayerPlacesOver

open B FiniteLevelTraceDefs LayerFrobenius TwistedConjugacySolutions CurveTraceFormula

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

open Classical in
theorem card_over [IsAlgClosed k] {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S}
    {α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S} (hα : ∀ g, twIsConj ph g (α g))
    (hF : twFrob Q ph) (hQ : 0 < Q) (hA : Algebra.IsAlgebraic L A) (hb : twBase k L A l)
    {U : Subgroup (towerGaloisGroup₂ k L A l S)} [U.Normal]
    (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (hS : Stable α U) {gx g : towerGaloisGroup₂ k L A l S}
    {x0 : HPlace k L} {W0 : towerPlace k L A l S} (hl : lies W0 x0) (hk : keeps ph gx W0)
    (hW0 : twStab W0 = ⊥) (hst : ptStab U (psi ph g)) :
    Nat.card {V : HPlace k (towerLayerField U) // HPlace.push (sU hF hQ U g hst) V = V ∧
      V.1.comap (algebraMap L (towerLayerField U)) = x0.1} =
      if TwSim α U gx g then twistedCentralizerCard α U g else 0 := by
  have hG : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  rw [← card_sol_tw α U hS gx g]
  symm
  let Fm : {c : towerGaloisGroup₂ k L A l S ⧸ U // c * (gx : towerGaloisGroup₂ k L A l S ⧸ U) * (qa α U hS c)⁻¹ =
      (g : towerGaloisGroup₂ k L A l S ⧸ U)} → {V : HPlace k (towerLayerField U) // HPlace.push (sU hF hQ U g hst) V = V ∧
      V.1.comap (algebraMap L (towerLayerField U)) = x0.1} := fun c =>
    ⟨towerPlaceRestrictLayer hA U (ptCuspA_act c.1.out W0), by
      refine ⟨(fix_iff hα hF hQ hA hG hU hS hk hW0 hst c.1.out).2 ?_, ?_⟩
      · rw [QuotientGroup.out_eq']; exact c.2
      · show (ptCuspA_res U (ptCuspA_act c.1.out W0)).comap (algebraMap L (towerLayerField U)) = x0.1
        rw [res_comap, act_lies]; exact hl⟩
  refine Nat.card_congr (Equiv.ofBijective Fm ⟨?_, ?_⟩)
  · intro c c' h
    have h1 : ptCuspA_res U (ptCuspA_act c.1.out W0) = ptCuspA_res U (ptCuspA_act c'.1.out W0) :=
      congrArg (fun V : {V : HPlace k (towerLayerField U) // _} => V.1.1) h
    have h2 := (res_act_iff hG hU hW0 _ _).1 h1
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h2
    exact Subtype.ext h2
  · rintro ⟨V, hfix, hover⟩
    obtain ⟨W, hW⟩ := ptCuspB_surj U V
    have hWx : W.1.comap (algebraMap L (twT k L A l S)) = W0.1.comap (algebraMap L (twT k L A l S)) := by
      rw [← res_comap, hW, hover]; exact hl.symm
    obtain ⟨d, hd⟩ := towerTransitiveOnPlaces_holds k L A l S hb W0 W hWx.symm
    have hWd : W = ptCuspA_act d W0 := by
      apply Subtype.ext; ext a; rw [ptCuspA_mem_act]; exact hd a
    have hVd : towerPlaceRestrictLayer hA U (ptCuspA_act d W0) = V := by
      apply Subtype.ext; show ptCuspA_res U _ = V.1; rw [← hWd]; exact hW
    refine ⟨⟨(d : towerGaloisGroup₂ k L A l S ⧸ U), (fix_iff hα hF hQ hA hG hU hS hk hW0 hst d).1
      (by rw [hVd]; exact hfix)⟩, ?_⟩
    apply Subtype.ext
    show towerPlaceRestrictLayer hA U (ptCuspA_act (d : towerGaloisGroup₂ k L A l S ⧸ U).out W0) = V
    rw [← hVd]
    apply Subtype.ext
    show ptCuspA_res U _ = ptCuspA_res U _
    rw [res_act_iff hG hU hW0, QuotientGroup.out_eq']

end LayerPlacesOver
end G
end PadicSections
