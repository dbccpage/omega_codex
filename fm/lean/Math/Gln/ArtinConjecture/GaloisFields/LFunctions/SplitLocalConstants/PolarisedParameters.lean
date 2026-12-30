import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.FrobeniusIndependence
import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.Polarisation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TransposeInverse.HarishChandraDual
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.ConjugateParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.Uniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.Dual
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems

open scoped Classical
open NumberField IsDedekindDomain ArtinGalois.AutZ ArtinGalois.OddCardinalityValueVanishing
open Filter (cofinite)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality
open ArtinGaloisProofs.F8B_tw (mv th lT localTransportInv localTransport_localTransportInv cjM good_conjugateMap good_dualForm th_jFin conjugateMap_localEmbedding th_th)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def transposeInverseTwist {w : RamanujanSelberg.Pl K} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n where
  V := σ.V
  π := σ.π.comp th
  smooth a := (σ.smooth a).preimage SymplecticTransfer.starGL_cont
  irr := by
    haveI := σ.irr
    refine (OrderIso.isSimpleOrder_iff (β := Subrepresentation σ.π)
      { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by simpa [th_th] using S.apply_mem_toSubmodule (th g) hv⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.apply_mem_toSubmodule (th g) hv⟩
        left_inv := fun S => rfl
        right_inv := fun S => rfl
        map_rel_iff' := Iff.rfl }).2 inferInstance

theorem transposeInverseTwist_isDual {w : RamanujanSelberg.Pl K} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) : (transposeInverseTwist σ).IsDual σ := by
  refine ArtinGaloisProofs.GelfandKazhdanDual₂.isDual_of_transposeInverse_twist _ _ _ _ ?_
  let P : (LocalCorrespondence.lf w).G n := ArtinGaloisProofs.GelfandKazhdanDual₂.reversalMatrix₄ n (LocalCorrespondence.lf w).K
  let Q : σ.V ≃ₗ[ℂ] σ.V :=
    LinearEquiv.ofLinearMap (σ.π P) (σ.π P⁻¹)
      (LinearMap.ext fun v => by simp [← Module.End.mul_apply, ← map_mul])
      (LinearMap.ext fun v => by simp [← Module.End.mul_apply, ← map_mul])
  refine ⟨Q, fun g v => ?_⟩
  show σ.π P (σ.π g v) = σ.π (th (ArtinGalois.Fam.inverseTransposeHom₄ g)) (σ.π P v)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  refine congrArg (fun k => σ.π k v) ?_
  have e := ArtinGaloisProofs.GelfandKazhdanDual₂.star_eq (ArtinGalois.Fam.inverseTransposeHom₄ g)
  have e2 : ArtinGalois.Fam.inverseTransposeHom₄ (ArtinGalois.Fam.inverseTransposeHom₄ g) = g := Units.ext (Matrix.ext fun i j => by
    simp [ArtinGalois.Fam.inverseTransposeHom₄, ← Matrix.transpose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit)])
  rw [ArtinGaloisProofs.F8B_tw.th_apply, e, e2, inv_mul_cancel_right]

def cjI (c : K ≃+* K) {w : RamanujanSelberg.Pl K} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) : LocalCorrespondence.Irr (LocalCorrespondence.lf (AutomorphicRepresentationsGL.plE c w)) n where
  V := σ.V
  π := σ.π.comp (lT c w)
  smooth a := (σ.smooth a).preimage (AutomorphicRepresentationsGL.glmap_cont (f := (AutomorphicRepresentationsGL.completionTransportEquiv c w).toRingHom) (AutomorphicRepresentationsGL.continuous_completionTransportEquiv w))
  irr := by
    haveI := σ.irr
    refine (OrderIso.isSimpleOrder_iff (β := Subrepresentation σ.π)
      { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by
          have e : σ.π (lT c w (localTransportInv c w g)) v = σ.π g v := congrArg (fun k => σ.π k v) (localTransport_localTransportInv c w g)
          exact e ▸ S.apply_mem_toSubmodule (localTransportInv c w g) hv⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.apply_mem_toSubmodule (lT c w g) hv⟩
        left_inv := fun S => rfl
        right_inv := fun S => rfl
        map_rel_iff' := Iff.rfl }).2 inferInstance

theorem par_pair {c : K ≃+* K} {π : Form K} (hp : π.Pol c) (hn : 0 < π.f.n) (w' : RamanujanSelberg.Pl K) :
    ∃ (σ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf (AutomorphicRepresentationsGL.plE c w')) π.f.n) (σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w') π.f.n),
      ArtinGalois.Aut.Loc (AutomorphicRepresentationsGL.plE c w') π.f.φ σ ∧ ArtinGalois.Aut.Loc w' π.f.φ σ' ∧ σ.IsDual τ ∧
      ∀ φ : (LocalCorrespondence.lf (AutomorphicRepresentationsGL.plE c w')).K ≃+* (LocalCorrespondence.lf w').K,
        (∀ z : K, φ (algebraMap K _ z) = algebraMap K _ (c z)) → Continuous φ →
        ∃ j : τ.V ≃ₗ[ℂ] σ'.V, ∀ g b, j (τ.π g b) = σ'.π (Matrix.GeneralLinearGroup.map φ.toRingHom g) (j b) := by
  have hf := π.f.cusp
  have hs : ArtinGalois.Aut.Sph π.f.φ := π.unr
  obtain ⟨σ', hσ'⟩ := ArtinGaloisProofs.LocalComponentExistence₂.loc_ex π.f hs w'
  obtain ⟨-, hsat⟩ := pol_facts hp hn
  have R1 : ArtinGaloisProofs.F8B_tw.Rel (AutomorphicRepresentationsGL.plE c) (fun _ b => b) π.f.φ (mv th 1 π.f.φ) := by
    have h2 : ∀ᶠ u in cofinite, ∀ v₁ b, Carries c.toRingHom (AutomorphicRepresentationsGL.plE c u) v₁ → RamanujanSelberg.Sat (AutomorphicRepresentationsGL.plE c u) π.f.φ b →
        RamanujanSelberg.Sat v₁ π.f.φ (b.map (·⁻¹)) := (AutomorphicRepresentationsGL.plE c).injective.tendsto_cofinite.eventually hsat
    have h3 : ∀ᶠ u in cofinite, ∃ b, RamanujanSelberg.Sat (AutomorphicRepresentationsGL.plE c u) π.f.φ b :=
      (AutomorphicRepresentationsGL.plE c).injective.tendsto_cofinite.eventually hs
    filter_upwards [h2, h3] with u h2 h3 b hb
    obtain ⟨b', hb'⟩ := h3
    have e := ArtinGaloisProofs.e_tw.sat_unique hf.ne hb (h2 u b' (AutomorphicRepresentationsGL.over_placeTransport c u) hb')
    have := ArtinGaloisProofs.F8B_tw.satake_dualForm hb'
    rw [← e] at this
    exact this
  have hd0 : RamanujanSelberg.IsCuspForm (mv (F := K) th 1 π.f.φ) := good_dualForm.cusp _ hf
  have h1 : ArtinGalois.Aut.Loc (AutomorphicRepresentationsGL.plE c w') (mv th 1 π.f.φ) (cjI c σ') := by
    refine (good_conjugateMap c).loc hs R1 hd0.ne (π := σ') (π' := cjI c σ') (lT c w') (fun k => conjugateMap_localEmbedding c w' k)
      (LinearEquiv.refl ℂ σ'.V) (fun k y => ?_) hσ'
    show σ'.π (lT c w' k) y = _
    rw [MonoidHom.one_apply, one_smul]
    rfl
  have R2 : ArtinGaloisProofs.F8B_tw.Rel (Equiv.refl _) (fun _ b => b.map (·⁻¹)) (mv th 1 π.f.φ) π.f.φ := by
    have h4 : ∀ᶠ u in cofinite, ∃ b, RamanujanSelberg.Sat u π.f.φ b := hs
    filter_upwards [h4] with u h4 b hb
    obtain ⟨b', hb'⟩ := h4
    rw [ArtinGaloisProofs.e_tw.sat_unique hd0.ne hb (ArtinGaloisProofs.F8B_tw.satake_dualForm hb'), Multiset.map_map]
    simpa using hb'
  have h2 : ArtinGalois.Aut.Loc (AutomorphicRepresentationsGL.plE c w') π.f.φ (transposeInverseTwist (cjI c σ')) := by
    refine good_dualForm.loc h1.1 R2 hf.ne th (fun g => th_jFin g) (π := cjI c σ') (π' := transposeInverseTwist (cjI c σ'))
      (LinearEquiv.refl ℂ (cjI c σ').V) (fun g y => ?_) h1
    show (cjI c σ').π (th g) y = _
    rw [MonoidHom.one_apply, one_smul]
    rfl
  refine ⟨transposeInverseTwist (cjI c σ'), cjI c σ', σ', h2, hσ', transposeInverseTwist_isDual _, fun φ hφ hφc => ⟨LinearEquiv.refl ℂ σ'.V, fun k b => ?_⟩⟩
  have e : φ.toRingHom = (AutomorphicRepresentationsGL.completionTransportEquiv c w').toRingHom :=
    RingHom.ext (congrFun ((SymplecticTransfer.denseRange_toCompletion₃ (AutomorphicRepresentationsGL.plE c w')).equalizer hφc (AutomorphicRepresentationsGL.continuous_completionTransportEquiv w')
      (funext fun z => (hφ z).trans (AutomorphicRepresentationsGL.completionTransportEquiv_toV (σ := c) w' z).symm)))
  rw [e]
  rfl

end ArtinGaloisProofs.SplitTateLocalConstantDuality
