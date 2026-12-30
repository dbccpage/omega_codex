import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.TwistedModel
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.ExistenceStatements

noncomputable section

open Classical

namespace PadicSections.G.TwistModelExistence

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.TwistedFieldSpan PadicSections.G.TwistedFieldLift PadicSections.G.TwistPreservesModel

theorem frobeniusTwistModel_holds : PadicSections.G.ModelCopyAndTwist.TwM := by
  intro p k Ω _ _ _ hp hU C hC i
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := hU.1
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  have : IsAlgClosed Ω := hU.2.2.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap Ω C.F).injective p
  have : ExpChar Ω p := ExpChar.prime hp
  have : ExpChar k p := ExpChar.prime hp
  have : ExpChar C.F p := ExpChar.prime hp
  let Fr : Ω ≃+* Ω := iterateFrobeniusEquiv Ω p i
  let Frk : k ≃+* k := iterateFrobeniusEquiv k p i
  have hFr : ∀ a, Fr a = a ^ p ^ i := fun a => iterateFrobeniusEquiv_apply Ω p i a
  have hFrk : ∀ c, Frk c = c ^ p ^ i := fun c => iterateFrobeniusEquiv_apply k p i c
  have hτk : ∀ c, Fr (algebraMap k Ω c) = algebraMap k Ω (Frk c) := by
    intro c; rw [hFr, hFrk, map_pow]
  have hc : ∀ σ : Ω ≃ₐ[k] Ω, ∀ a, σ (Fr a) = Fr (σ a) := by
    intro σ a; rw [hFr, hFr, map_pow]
  have hτk' : ∀ c, Fr.symm (algebraMap k Ω c) = algebraMap k Ω (Frk.symm c) := by
    intro c
    rw [RingEquiv.symm_apply_eq, hτk, RingEquiv.apply_symm_apply]
  have hc' : ∀ σ : Ω ≃ₐ[k] Ω, ∀ a, σ (Fr.symm a) = Fr.symm (σ a) := by
    intro σ a
    rw [RingEquiv.eq_symm_apply, ← hc, RingEquiv.apply_symm_apply]
  refine ⟨⟨tw C Fr, ?_, labelledCurveModuli_twist C Fr hC Frk hτk hc, ?_⟩, ⟨tw C Fr.symm, ?_, labelledCurveModuli_twist C Fr.symm hC Frk.symm hτk' hc', ?_⟩⟩
  · exact
      { toRingHom := (eT C Fr).toRingHom.comp (iterateFrobenius C.F p i)
        commutes' := fun a => by
          show eT C Fr ((iterateFrobenius C.F p i) (algebraMap Ω C.F a)) = _
          rw [algebraMap_twistedField_apply, iterateFrobenius_def, ← map_pow, ← hFr] }
  · refine ⟨fun σ _ f => ?_, fun x => ⟨?_, ?_⟩⟩
    · show eT C Fr ((iterateFrobenius C.F p i) ((C.lift σ).σ f)) =
        eT C Fr ((C.lift σ).σ ((eT C Fr).symm (eT C Fr ((iterateFrobenius C.F p i) f))))
      rw [RingEquiv.symm_apply_apply, iterateFrobenius_def, iterateFrobenius_def]
      simp only [map_pow]
    · rintro ⟨z, rfl⟩
      refine ⟨eT C Fr z, ?_⟩
      show eT C Fr ((iterateFrobenius C.F p i) z) = _
      rw [iterateFrobenius_def, map_pow]
    · rintro ⟨y, rfl⟩
      refine ⟨(eT C Fr).symm y, ?_⟩
      show eT C Fr ((iterateFrobenius C.F p i) ((eT C Fr).symm y)) = _
      rw [iterateFrobenius_def, map_pow, RingEquiv.apply_symm_apply]
  · exact
      { toRingHom := (iterateFrobenius C.F p i).comp (eT C Fr.symm).symm.toRingHom
        commutes' := fun a => by
          show (iterateFrobenius C.F p i) ((eT C Fr.symm).symm (algebraMap Ω (TwF C Fr.symm) a)) = _
          rw [eT_symm_alg, iterateFrobenius_def, ← map_pow, ← hFr, RingEquiv.apply_symm_apply] }
  · refine ⟨fun σ _ f => ?_, fun x => ⟨?_, ?_⟩⟩
    · show (iterateFrobenius C.F p i) ((eT C Fr.symm).symm
          (eT C Fr.symm ((C.lift σ).σ ((eT C Fr.symm).symm f)))) =
        (C.lift σ).σ ((iterateFrobenius C.F p i) ((eT C Fr.symm).symm f))
      rw [RingEquiv.symm_apply_apply, iterateFrobenius_def, iterateFrobenius_def, map_pow]
    · rintro ⟨z, rfl⟩
      refine ⟨(eT C Fr.symm).symm z, ?_⟩
      show (iterateFrobenius C.F p i) ((eT C Fr.symm).symm z) = _
      rw [iterateFrobenius_def]
    · rintro ⟨y, rfl⟩
      refine ⟨eT C Fr.symm y, ?_⟩
      show (iterateFrobenius C.F p i) ((eT C Fr.symm).symm (eT C Fr.symm y)) = _
      rw [RingEquiv.symm_apply_apply, iterateFrobenius_def]

end PadicSections.G.TwistModelExistence
