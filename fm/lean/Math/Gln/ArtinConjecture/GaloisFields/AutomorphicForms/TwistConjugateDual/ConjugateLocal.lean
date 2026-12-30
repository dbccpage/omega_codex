import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.Conjugate
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.TwistLocal

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Topology Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8B_tw
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)
open LocalCorrespondence (lf)
open ArtinGalois.Fam (IsGaloisConjugateForm IsAlmostSphericalCuspForm Lies)
open AutomorphicRepresentationsGL (plE completionTransportEquiv)

variable {K : Fld} [NumberField K] {n : ℕ} {φ φ' : RamanujanSelberg.G K n → ℂ} {g : AbsGaloisRat} {s : K ≃+* K}

theorem symm_cont (σ : K ≃+* K) (w : RamanujanSelberg.Pl K) : Continuous (completionTransportEquiv σ w).symm :=
  NonSolubleDescent.LocalEmbeddingCasts.continuous_localEquiv_symm σ w

def conjCompletionExt (σ : K ≃+* K) (w : RamanujanSelberg.Pl K) : LocalCorrespondence.Ext (lf w) (lf (plE σ w)) where
  f := (completionTransportEquiv σ w).symm.toRingHom
  cont := symm_cont σ w
  b := IsAlgClosure.equivOfEquiv (lf w).Kb (lf (plE σ w)).Kb (completionTransportEquiv σ w).symm
  comm a := IsAlgClosure.equivOfEquiv_algebraMap _ _ (completionTransportEquiv σ w).symm a

theorem conjCompletionExt_deg (σ : K ≃+* K) (w : RamanujanSelberg.Pl K) : (conjCompletionExt σ w).deg = 1 := by
  unfold LocalCorrespondence.Ext.deg
  letI := (conjCompletionExt σ w).f.toAlgebra
  let L : (w.adicCompletion K) ≃ₗ[w.adicCompletion K] (plE σ w).adicCompletion K :=
    LinearEquiv.ofBijective (Algebra.linearMap _ _) (completionTransportEquiv σ w).symm.bijective
  exact L.symm.finrank_eq.trans (Module.finrank_self _)

def conjIrr (σ : K ≃+* K) {w : RamanujanSelberg.Pl K} (π : LocalCorrespondence.Irr (lf w) n) : LocalCorrespondence.Irr (lf (plE σ w)) n where
  V := π.V
  π := π.π.comp (lT σ w)
  smooth a := (π.smooth a).preimage (AutomorphicRepresentationsGL.glmap_cont (f := (completionTransportEquiv σ w).toRingHom) (AutomorphicRepresentationsGL.continuous_completionTransportEquiv w))
  irr := by
    haveI := π.irr
    refine (OrderIso.isSimpleOrder_iff (β := Subrepresentation π.π)
      { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by
          have e : π.π (lT σ w (localTransportInv σ w g)) v = π.π g v := congrArg (fun k => π.π k v) (localTransport_localTransportInv σ w g)
          exact e ▸ S.apply_mem_toSubmodule (localTransportInv σ w g) hv⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.apply_mem_toSubmodule (lT σ w g) hv⟩
        left_inv := fun S => rfl
        right_inv := fun S => rfl
        map_rel_iff' := Iff.rfl }).2 inferInstance

theorem res_comp {A B V : LocalCorrespondence.Mat n} (X Y : GL (Fin n) ℂ) (h1 : B * X.val = X.val * A) (h2 : V * Y.val = Y.val * A) :
    B * (X * Y⁻¹).val = (X * Y⁻¹).val * V := by
  rw [Units.val_mul, ← mul_assoc, h1, mul_assoc, swap_inv Y h2, mul_assoc]

theorem exists_localParameter_isRes_of_conjugate (hL : LocalCorrespondence.LLC) (hs : ∀ x : K, (s x : Qb) = g x) (h : IsAlmostSphericalCuspForm φ) (h' : IsAlmostSphericalCuspForm φ') (t : IsGaloisConjugateForm g φ φ')
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε r) (w w' : RamanujanSelberg.Pl K) (P : Ideal Zb)
    (V : LocalCorrespondence.WD (lf w) n) (hP : Lies P w) (hP' : Lies (g • P) w') (hV : ArtinGalois.Aut.HasFiniteLocalParameter r w φ V) :
    ∃ (e : LocalCorrespondence.Ext (lf w) (lf w')) (V' : LocalCorrespondence.WD (lf w') n), e.deg = 1 ∧
      (∀ x : K, e.f (algebraMap K _ x) = algebraMap K _ (s x)) ∧ ArtinGalois.Aut.HasFiniteLocalParameter r w' φ' V' ∧ LocalCorrespondence.WD.IsRes e V V' := by
  obtain rfl := lies_eq hP' (lies_img hs hP)
  obtain ⟨π, hπ, Y, hY1, hY2⟩ := hV
  obtain ⟨X, hX1, hX2⟩ := ((hL.2.2.2.2.2.2 a ε r hr).2 (lf w) (lf (plE s.symm w)) (conjCompletionExt s.symm w)).2
    (conjCompletionExt_deg s.symm w) |>.2 n π (conjIrr s.symm π) (LinearEquiv.refl ℂ π.V) (fun k b => by
      show π.π k b = π.π (lT s.symm w (localTransportInv s.symm w k)) b
      rw [localTransport_localTransportInv])
  have h1 : ArtinGalois.Aut.Loc (plE s.symm w) φ' (conjIrr s.symm π) := by
    refine (good_conjugateMap s.symm).loc h.2 (rel_of_conjugate hs t) h'.1.ne (π := π) (π' := conjIrr s.symm π) (lT s.symm w)
      (fun k => conjugateMap_localEmbedding s.symm w k) (LinearEquiv.refl ℂ π.V) (fun k y => ?_) hπ
    show π.π (lT s.symm w k) y = _
    rw [MonoidHom.one_apply, one_smul]
    rfl
  have h2 : LocalCorrespondence.WD.Iso (r (lf (plE s.symm w)) n (conjIrr s.symm π)) (r (lf (plE s.symm w)) n (conjIrr s.symm π)) :=
    ⟨1, by simp, fun u => by simp⟩
  refine ⟨conjCompletionExt s.symm w, r (lf (plE s.symm w)) n (conjIrr s.symm π), conjCompletionExt_deg s.symm w, fun x => ?_,
    ⟨conjIrr s.symm π, h1, h2⟩, X * Y⁻¹, ?_, fun u' u hu => ?_⟩
  · show (completionTransportEquiv s.symm w).symm (AdelicSymplecticBasics.toV w x) = AdelicSymplecticBasics.toV (plE s.symm w) (s x)
    rw [RingEquiv.symm_apply_eq, AutomorphicRepresentationsGL.completionTransportEquiv_toV, s.symm_apply_apply]
  · exact res_comp X Y hX1 hY1
  · exact res_comp X Y (hX2 _ _ hu) (hY2 u)

end ArtinGaloisProofs.F8B_tw
