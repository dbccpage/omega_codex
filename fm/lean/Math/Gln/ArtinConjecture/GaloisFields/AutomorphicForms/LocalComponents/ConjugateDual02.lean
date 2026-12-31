import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.LocalConjugateSelfDual
import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.PolarisedParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SupercuspidalWeights.WhittakerUniqueness
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryDescent.ConjugateSelfDual

open scoped Classical
open NumberField IsDedekindDomain ArtinGalois.AutZ
open Filter (cofinite)
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalConjugateSelfDuality
open ArtinGaloisProofs.F8B_tw (mv th lT localTransportInv localTransport_localTransportInv cjM good_conjugateMap good_dualForm th_jFin conjugateMap_localEmbedding th_th)
open ArtinGaloisProofs.SplitTateLocalConstantDuality (transposeInverseTwist cjI transposeInverseTwist_isDual)

section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem localComponent_conjugateDual (f : RamanujanSelberg.Form K) (c : K ≃+* K) (hs : ArtinGalois.Aut.Sph f.φ)
    (hsat : ∀ᶠ v in cofinite, ∀ v₁ a, Carries c.toRingHom v v₁ → RamanujanSelberg.Sat v f.φ a →
      RamanujanSelberg.Sat v₁ f.φ (a.map (·⁻¹)))
    (w' : RamanujanSelberg.Pl K) (σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w') f.n) (hσ' : ArtinGalois.Aut.Loc w' f.φ σ') :
    ArtinGalois.Aut.Loc (AutomorphicRepresentationsGL.plE c w') f.φ (transposeInverseTwist (cjI c σ')) := by
  have hf := f.cusp
  have R1 : ArtinGaloisProofs.F8B_tw.Rel (AutomorphicRepresentationsGL.plE c) (fun _ b => b) f.φ (mv th 1 f.φ) := by
    have h2 : ∀ᶠ u in cofinite, ∀ v₁ b, Carries c.toRingHom (AutomorphicRepresentationsGL.plE c u) v₁ → RamanujanSelberg.Sat (AutomorphicRepresentationsGL.plE c u) f.φ b →
        RamanujanSelberg.Sat v₁ f.φ (b.map (·⁻¹)) := (AutomorphicRepresentationsGL.plE c).injective.tendsto_cofinite.eventually hsat
    have h3 : ∀ᶠ u in cofinite, ∃ b, RamanujanSelberg.Sat (AutomorphicRepresentationsGL.plE c u) f.φ b :=
      (AutomorphicRepresentationsGL.plE c).injective.tendsto_cofinite.eventually hs
    filter_upwards [h2, h3] with u h2 h3 b hb
    obtain ⟨b', hb'⟩ := h3
    have e := ArtinGaloisProofs.e_tw.sat_unique hf.ne hb (h2 u b' (AutomorphicRepresentationsGL.over_placeTransport c u) hb')
    have := ArtinGaloisProofs.F8B_tw.satake_dualForm hb'
    rw [← e] at this
    exact this
  have hd0 : RamanujanSelberg.IsCuspForm (mv (F := K) th 1 f.φ) := good_dualForm.cusp _ hf
  have h1 : ArtinGalois.Aut.Loc (AutomorphicRepresentationsGL.plE c w') (mv th 1 f.φ) (cjI c σ') := by
    refine (good_conjugateMap c).loc hs R1 hd0.ne (π := σ') (π' := cjI c σ') (lT c w') (fun k => conjugateMap_localEmbedding c w' k)
      (LinearEquiv.refl ℂ σ'.V) (fun k y => ?_) hσ'
    show σ'.π (lT c w' k) y = _
    rw [MonoidHom.one_apply, one_smul]
    rfl
  have R2 : ArtinGaloisProofs.F8B_tw.Rel (Equiv.refl _) (fun _ b => b.map (·⁻¹)) (mv th 1 f.φ) f.φ := by
    have h4 : ∀ᶠ u in cofinite, ∃ b, RamanujanSelberg.Sat u f.φ b := hs
    filter_upwards [h4] with u h4 b hb
    obtain ⟨b', hb'⟩ := h4
    rw [ArtinGaloisProofs.e_tw.sat_unique hd0.ne hb (ArtinGaloisProofs.F8B_tw.satake_dualForm hb'), Multiset.map_map]
    simpa using hb'
  refine good_dualForm.loc h1.1 R2 hf.ne th (fun g => th_jFin g) (π := cjI c σ') (π' := transposeInverseTwist (cjI c σ'))
    (LinearEquiv.refl ℂ (cjI c σ').V) (fun g y => ?_) h1
  show (cjI c σ').π (th g) y = _
  rw [MonoidHom.one_apply, one_smul]
  rfl

theorem iso_symm {x : LocalCorrespondence.LF} {σ τ : LocalCorrespondence.Irr x n} (h : LocalCorrespondence.Irr.Iso σ τ) : LocalCorrespondence.Irr.Iso τ σ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun g a => ?_⟩
  have := he g (e.symm a)
  simp only [MonoidHom.one_apply, Units.val_one, one_smul, LinearEquiv.apply_symm_apply] at this ⊢
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, this]

theorem iso_dual {x : LocalCorrespondence.LF} {σ σ' τ : LocalCorrespondence.Irr x n} (hi : LocalCorrespondence.Irr.Iso σ σ') (hd : σ'.IsDual τ) : σ.IsDual τ := by
  obtain ⟨e, he⟩ := hi
  obtain ⟨B, hB0, hB⟩ := hd
  refine ⟨B.comp e.toLinearMap, fun h => hB0 (LinearMap.ext fun a => ?_), fun g a b => ?_⟩
  · simpa using LinearMap.congr_fun h (e.symm a)
  · have := he g a
    simp only [MonoidHom.one_apply, Units.val_one, one_smul] at this
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← this, hB]
end gen

section cm
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {n : ℕ}

theorem conjPl_unique {v a b : RamanujanSelberg.Pl k} (ha : UnitaryTraceFormula.IsConjugatePlace v a) (hb : UnitaryTraceFormula.IsConjugatePlace v b) : a = b := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext y
  let x : 𝓞 k := RingOfIntegers.mapRingHom (IsCMField.complexConj k).toRingEquiv.toRingHom y
  have hx : ((y : 𝓞 k) : k) = IsCMField.complexConj k (x : k) := by
    simp [x, IsCMField.complexConj_apply_apply]
  rw [← ha x y hx, hb x y hx]

theorem conjOf_spec (v : RamanujanSelberg.Pl k) : UnitaryTraceFormula.IsConjugatePlace v (ArtinGalois.PW.conjOf v) := by
  have h : ∃ w', UnitaryTraceFormula.IsConjugatePlace v w' := ⟨_, ArtinGaloisProofs.UnitaryDescentSetup.isConjugatePlace_complexConj v⟩
  unfold ArtinGalois.PW.conjOf
  rw [dif_pos h]
  exact h.choose_spec

theorem placeMap_complexConj_conjOf (w : RamanujanSelberg.Pl k) : AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv (ArtinGalois.PW.conjOf w) = w := by
  have h := conjOf_spec (ArtinGalois.PW.conjOf w)
  rw [ArtinGaloisProofs.g1true.conjOf_conjOf] at h
  exact conjPl_unique (ArtinGaloisProofs.UnitaryDescentSetup.isConjugatePlace_complexConj _) h

theorem carries_conjPl {v v₁ : RamanujanSelberg.Pl k} (h : Carries (IsCMField.complexConj k).toRingEquiv.toRingHom v v₁) :
    UnitaryTraceFormula.IsConjugatePlace v v₁ := by
  intro x y hy
  rw [h x]
  have : RingOfIntegers.mapRingHom (IsCMField.complexConj k).toRingEquiv.toRingHom x = y := by
    apply RingOfIntegers.ext
    simp [hy]
  rw [this]

theorem eventually_satake_inv_of_conjSelfDual (f : RamanujanSelberg.Form k) (hf : UnitaryTraceFormula.ConjSelfDual f) :
    ∀ᶠ v in cofinite, ∀ v₁ a, Carries (IsCMField.complexConj k).toRingEquiv.toRingHom v v₁ → RamanujanSelberg.Sat v f.φ a →
      RamanujanSelberg.Sat v₁ f.φ (a.map (·⁻¹)) := by
  filter_upwards [hf] with v hv v₁ a hc ha
  obtain ⟨a₀, h0, h1⟩ := hv
  rw [ArtinGaloisProofs.e_tw.sat_unique f.cusp.ne ha h0]
  exact h1 v₁ (carries_conjPl hc)

theorem localTransport_map (w' : RamanujanSelberg.Pl k) (e : (LocalCorrespondence.lf w').K ≃+* (LocalCorrespondence.lf (AutomorphicRepresentationsGL.plE (IsCMField.complexConj k).toRingEquiv w')).K)
    (hc : Continuous e) (he : ∀ a : k, e (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a))
    (g : (LocalCorrespondence.lf w').G n) :
    lT (IsCMField.complexConj k).toRingEquiv w' (Matrix.GeneralLinearGroup.map e.toRingHom g) = g := by
  have key : ∀ z, (AutomorphicRepresentationsGL.completionTransportEquiv (IsCMField.complexConj k).toRingEquiv w') (e z) = z := by
    have h1 : (fun z => (AutomorphicRepresentationsGL.completionTransportEquiv (IsCMField.complexConj k).toRingEquiv w') (e z)) = id :=
      (SymplecticTransfer.denseRange_toCompletion₃ w').equalizer ((AutomorphicRepresentationsGL.continuous_completionTransportEquiv w').comp hc) continuous_id (funext fun a => ?_)
    · exact fun z => congrFun h1 z
    show AutomorphicRepresentationsGL.completionTransportEquiv (IsCMField.complexConj k).toRingEquiv w' (e (AdelicSymplecticBasics.toV w' a)) = AdelicSymplecticBasics.toV w' a
    have : e (AdelicSymplecticBasics.toV w' a) = AdelicSymplecticBasics.toV _ (IsCMField.complexConj k a) := he a
    rw [this, AutomorphicRepresentationsGL.completionTransportEquiv_toV]
    simp [IsCMField.complexConj_apply_apply]
  apply Units.ext
  ext i j
  simp [ArtinGaloisProofs.F8B_tw.lT, key]
end cm
end ArtinGaloisProofs.LocalConjugateSelfDuality
