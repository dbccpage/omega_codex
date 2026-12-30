import Gln.ArtinConjecture.GaloisFields.Families.HeckeRingBaseChange.PowersOfRoots
import Gln.ArtinConjecture.GaloisFields.Families.HeckeRingBaseChange.TensorMap
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinSoluble ArtinSoluble.R IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.ModelBaseChange
variable {B : ArtinGalois.Fam.Base} [ArtinGalois.Fam.CanP]

theorem zpf (hf : ArtinGalois.ReciprocityTheoremAssembly.FIn) (D : ArtinGalois.Fam.Datum B) (c : ArtinGalois.Fam.Coef B) :
    IsFiniteZpModule B.p (ArtinGalois.Fam.WeightGroup D × ArtinGalois.Fam.Dg D) := by
  obtain ⟨m, ⟨eW⟩⟩ := (hf.weightRingProperties₂ B D c).1
  obtain ⟨e⟩ := ArtinGaloisProofs.F8_zero.exists_torusEquiv (r := D.r) eW
  exact ArtinGaloisProofs.F8_zero.zpFinite e

theorem ww (hf : ArtinGalois.ReciprocityTheoremAssembly.FIn) (c : ArtinGalois.Fam.Coef B) : IsLocalRing c.WW ∧ PComplete B.p c.WW := by
  obtain ⟨⟨_, _, -, -, huO, -, ⟨_, _, hcW, hmW, -, -⟩⟩, -⟩ := hf.coefficientRingProperties₂ B c
  have : IsAdicComplete (maximalIdeal c.WW) c.WW := hcW
  have hp : ¬ IsUnit (B.p : c.O) := fun hu => (ArtinGaloisProofs.F8_zero.norm_p_lt c).ne ((huO _).1 hu)
  have hpW : (B.p : c.WW) ∈ maximalIdeal c.WW := by
    rw [← hmW, show (B.p : c.WW) = ArtinGalois.Fam.oW c (B.p : c.O) from (map_natCast _ _).symm]
    exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 hp)
  exact ⟨inferInstance, PComplete.of_mem (maximalIdeal c.WW) hpW⟩

end ArtinGaloisProofs.ModelBaseChange

theorem ArtinGalois.ReciprocityTheoremAssembly.heckeRingBaseChange_holds : ArtinGalois.ReciprocityTheoremAssembly.BaseChangeMapOnModels := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.BaseChangeMapOnModels
  intro _ hf hin B Δ D D' A A' c Λ φ' 𝔊' 𝓕' S S' k m m' b b' e e' X X' l l' L s _ _ hfit hfit' _ _ _ _ hs t ht
  obtain ⟨_, _⟩ := ArtinGaloisProofs.ModelBaseChange.ww hf c
  have := ArtinGaloisProofs.ModelBaseChange.zpf hf (D.lev Λ.S Λ.h Λ.hq Λ.nn Λ.hnn) c
  have := ArtinGaloisProofs.ModelBaseChange.zpf hf D' c
  have hσ := ArtinGaloisProofs.ModelBaseChange.isLocalHom_smW (c := c) L
  have := X.cnl.isLocalRing
  have := X'.cnl.isLocalRing
  let g := ArtinGaloisProofs.ModelBaseChange.tensorHeckeMap Λ.𝓕 𝓕' (L.sm c) (ArtinGalois.ReciprocityTheoremAssembly.smW L c) t ht.1 (ArtinGaloisProofs.ModelBaseChange.smW_algebraMap L)
  let bb : X'.T →+* X.T := (l.eT.symm.toRingHom.comp t).comp l'.eT.toRingHom
  let bW : X'.TW →+* X.TW := (l.eW.symm.toRingHom.comp g).comp l'.eW.toRingHom
  have hbb : (l.eT.toRingHom.comp bb).comp l'.eT.symm.toRingHom = t := by
    ext x; simp [bb]
  have hbW : (l.eW.toRingHom.comp bW).comp l'.eW.symm.toRingHom = g :=
    RingHom.ext fun x => by simp [bW]
  have hloc : IsLocalHom bW := by
    refine ArtinGaloisProofs.ModelBaseChange.loc_of_int (l.eW.symm.toRingHom.comp Λ.𝓕.sW) (l'.eW.symm.toRingHom.comp 𝓕'.sW)
      (RingHom.IsIntegral.trans _ _ (ArtinGaloisProofs.ModelBaseChange.isIntegral_sW Λ.𝓕)
        (RingHom.isIntegral_of_surjective _ l.eW.symm.surjective))
      (RingHom.IsIntegral.trans _ _ (ArtinGaloisProofs.ModelBaseChange.isIntegral_sW 𝓕')
        (RingHom.isIntegral_of_surjective _ l'.eW.symm.surjective))
      (ArtinGalois.ReciprocityTheoremAssembly.smW L c) hσ bW (RingHom.ext fun x => ?_)
    have e1 := ArtinGaloisProofs.ModelBaseChange.tensorHeckeMap_sW Λ.𝓕 𝓕' (L.sm c) (ArtinGalois.ReciprocityTheoremAssembly.smW L c) t ht.1 (ArtinGaloisProofs.ModelBaseChange.smW_algebraMap L) x
    simp only [bW, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply]
    exact congrArg l.eW.symm e1
  have hb : ∀ a, bb (algebraMap _ _ a) = algebraMap _ _ (s a) := by
    intro a
    apply l.eT.injective
    simp only [bb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply]
    rw [l'.alg, ht.1, l.alg]
    exact congrArg (algebraMap _ Λ.𝓕.TT) (hs a).symm
  have hW : ∀ a, bW (algebraMap _ _ a) = algebraMap _ _ (bb a) := by
    intro a
    apply l.eW.injective
    have e1 := ArtinGaloisProofs.ModelBaseChange.tensorHeckeMap_toW Λ.𝓕 𝓕' (L.sm c) (ArtinGalois.ReciprocityTheoremAssembly.smW L c) t ht.1 (ArtinGaloisProofs.ModelBaseChange.smW_algebraMap L) (l'.eT a)
    simp only [bW, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply]
    rw [l'.algW, l.algW, e1]
    simp only [bb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply]
  refine ⟨⟨bb, bW, hb, hW, hloc, ArtinGaloisProofs.ModelBaseChange.pow_part hin l l' hfit.K hfit'.K ht⟩, hbb, ?_, ?_⟩
  · rw [hbb]; exact ht
  · have key : ∀ x, g (𝓕'.sW x) = Λ.𝓕.sW (ArtinGalois.ReciprocityTheoremAssembly.smW L c x) := fun x =>
      ArtinGaloisProofs.ModelBaseChange.tensorHeckeMap_sW Λ.𝓕 𝓕' (L.sm c) (ArtinGalois.ReciprocityTheoremAssembly.smW L c) t ht.1 (ArtinGaloisProofs.ModelBaseChange.smW_algebraMap L) x
    intro x
    have e2 := congrArg (fun f : 𝓕'.HeckeRingScalarExtension →+* Λ.𝓕.HeckeRingScalarExtension => f (𝓕'.sW x)) hbW
    exact e2.trans (key x)
