import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.DualRoots
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.ConjugateDual02
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.ConjugateLocal
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeParameters.Unitary
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalContinuation.ConjugateDualRank
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.LocalStarTransfer
open ArtinGaloisProofs.F8B_tw (mv th lT localTransportInv localTransport_localTransportInv cjM good_conjugateMap good_dualForm th_jFin conjugateMap_localEmbedding satake_dualForm)
open ArtinGaloisProofs.SplitTateLocalConstantDuality (transposeInverseTwist cjI transposeInverseTwist_isDual)

section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem loc_move (c : K ≃+* K) (φ₁ φ₂ : RamanujanSelberg.G K n → ℂ) (hc₂ : RamanujanSelberg.IsCuspForm φ₂) (hs₁ : ArtinGalois.Aut.Sph φ₁)
    (hs₂ : ArtinGalois.Aut.Sph φ₂)
    (hsat : ∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φ₁ a → RamanujanSelberg.Sat (AutomorphicRepresentationsGL.plE c v) φ₂ (a.map (·⁻¹)))
    (w' : RamanujanSelberg.Pl K) (σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w') n) (hσ' : ArtinGalois.Aut.Loc w' φ₁ σ') :
    ArtinGalois.Aut.Loc (AutomorphicRepresentationsGL.plE c w') φ₂ (transposeInverseTwist (cjI c σ')) := by
  have hd0 : RamanujanSelberg.IsCuspForm (mv (F := K) th 1 φ₂) := good_dualForm.cusp _ hc₂
  have R1 : ArtinGaloisProofs.F8B_tw.Rel (AutomorphicRepresentationsGL.plE c) (fun _ b => b) φ₁ (mv th 1 φ₂) := by
    filter_upwards [hsat] with u h a ha
    have := satake_dualForm (h a ha)
    rwa [Multiset.map_map, show ((·⁻¹) ∘ (·⁻¹) : ℂ → ℂ) = id from funext fun z => inv_inv z,
      Multiset.map_id] at this
  have h1 : ArtinGalois.Aut.Loc (AutomorphicRepresentationsGL.plE c w') (mv th 1 φ₂) (cjI c σ') := by
    refine (good_conjugateMap c).loc hs₁ R1 hd0.ne (π := σ') (π' := cjI c σ') (lT c w') (fun k => conjugateMap_localEmbedding c w' k)
      (LinearEquiv.refl ℂ σ'.V) (fun k y => ?_) hσ'
    show σ'.π (lT c w' k) y = _
    rw [MonoidHom.one_apply, one_smul]
    rfl
  have R2 : ArtinGaloisProofs.F8B_tw.Rel (Equiv.refl _) (fun _ b => b.map (·⁻¹)) (mv th 1 φ₂) φ₂ := by
    filter_upwards [hs₂] with u h4 b hb
    obtain ⟨b', hb'⟩ := h4
    rw [ArtinGaloisProofs.e_tw.sat_unique hd0.ne hb (satake_dualForm hb'), Multiset.map_map]
    simpa using hb'
  refine good_dualForm.loc h1.1 R2 hc₂.ne th (fun g => th_jFin g) (π := cjI c σ') (π' := transposeInverseTwist (cjI c σ'))
    (LinearEquiv.refl ℂ (cjI c σ').V) (fun g y => ?_) h1
  show (cjI c σ').π (th g) y = _
  rw [MonoidHom.one_apply, one_smul]
  rfl
end gen

section cm
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem placeMap_complexConj_eq_conjOf (w : RamanujanSelberg.Pl k) : AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv w = ArtinGalois.PW.conjOf w := by
  have := ArtinGaloisProofs.LocalConjugateSelfDuality.placeMap_complexConj_conjOf (ArtinGalois.PW.conjOf w)
  rwa [ArtinGaloisProofs.g1true.conjOf_conjOf] at this

theorem Trp_cjI_complexConj {n : ℕ} (w' : RamanujanSelberg.Pl k) (σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w') n) :
    ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport σ' (cjI (IsCMField.complexConj k).toRingEquiv σ') := by
  refine ⟨(AutomorphicRepresentationsGL.completionTransportEquiv (IsCMField.complexConj k).toRingEquiv w').symm, LinearEquiv.refl ℂ σ'.V,
    ArtinGaloisProofs.F8B_tw.symm_cont _ w', fun a => ?_, fun x y => ?_⟩
  · show (AutomorphicRepresentationsGL.completionTransportEquiv _ w').symm (AdelicSymplecticBasics.toV w' a) = AdelicSymplecticBasics.toV _ (IsCMField.complexConj k a)
    rw [RingEquiv.symm_apply_eq, AutomorphicRepresentationsGL.completionTransportEquiv_toV]
    simp [IsCMField.complexConj_apply_apply]
  · show σ'.π x y = σ'.π (lT _ w' (localTransportInv _ w' x)) y
    rw [localTransport_localTransportInv]

theorem unit_sat (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ) {v : RamanujanSelberg.Pl k} {b : Multiset ℂ}
    (hb : RamanujanSelberg.Sat v f.φ b) : b.map (starRingEnd ℂ) = b.map (·⁻¹) :=
  ArtinGalois.AutomorphicHeckeAnalysis.SatakeUnitarityUniqueness.satUnit_holds k f v f.φ b
    (Submodule.subset_span ⟨hs, f.cusp, Filter.Eventually.of_forall fun _ _ h => h⟩) f.cusp.ne hb

theorem sat_rel (f g : RamanujanSelberg.Form k)
    (hd : ∀ᶠ u in cofinite, ∀ m, 0 < m → ArtinGalois.Pair.cuspFormDatum g u m = star (ArtinGalois.Pair.cuspFormDatum f (ArtinGalois.PW.conjOf u) m)) :
    ∀ᶠ u in cofinite, ∀ a b, RamanujanSelberg.Sat u g.φ a → RamanujanSelberg.Sat (ArtinGalois.PW.conjOf u) f.φ b →
      a = b.map (starRingEnd ℂ) := by
  filter_upwards [hd] with u hu a b ha hb
  have e2 : ArtinGalois.Pair.sat g.φ u = a := ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ ha
  have e3 : ArtinGalois.Pair.sat f.φ (ArtinGalois.PW.conjOf u) = b := ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ hb
  refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero g.cusp.ne ha) ?_ fun m hm => ?_
  · intro h0
    obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 h0
    have : x = 0 := by simpa using hx0
    exact ArtinGaloisProofs.WeakTransferDataEquality.sat_zero f.cusp.ne hb (this ▸ hx)
  · have := hu m hm
    simp only [ArtinGalois.Pair.cuspFormDatum, e3] at this
    rw [← e2]
    refine this.trans ?_
    rw [ArtinGalois.Pair.ps, ArtinGalois.Pair.ps, Multiset.map_map, Complex.star_def, map_multiset_sum, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    simp

end cm
end ArtinGaloisProofs.LocalStarTransfer
