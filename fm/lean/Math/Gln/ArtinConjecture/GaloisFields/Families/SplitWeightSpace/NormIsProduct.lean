import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.ProductIsomorphism
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DegreeOneLocalUnits
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

variable [CanP] {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f) (hS : Y.Spl)
  [NeZero f] (hT : PlacesAboveFormTorsors Y)
include hS hT

theorem nu_single (g : ZMod f) (w : D.P) (a : (w.1.adicCompletionIntegers D.F)ˣ) :
    Y.L.ν (Rb Y hS hT (Pi.mulSingle g (QuotientGroup.mk (Pi.mulSingle w a : ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D))), 1) =
      (QuotientGroup.mk (Pi.mulSingle w a : ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D), 1) := by
  rw [Rb_mulSingle_mk_eq_mk_mulSingle]
  have hov : PlaceLiesAbove (eqv Y hS hT (g, w)).1 w.1 := eqv_lies_over_snd Y hS hT (g, w)
  rw [Lam_eq Y hS hov]
  exact Y.L.νW (eqv Y hS hT (g, w)) w (ee Y hS _ w hov) (ee_over_deg_eq_one_and_valued_eq Y hS _ w hov).1 _ a
    (by rw [localUnitMap_coe_coe]; exact ArtinGaloisProofs.F8f_blk.localNorm_embedding_of_deg_one _ (ee_over_deg_eq_one_and_valued_eq Y hS _ w hov).2.1 _)

theorem norm_Rb_fst_eq_prod (z : ZMod f → WeightGroup D) : (Y.L.ν (Rb Y hS hT z, 1)).1 = ∏ g, z g := by
  let φ : (ZMod f → WeightGroup D) →* WeightGroup D :=
    (MonoidHom.fst _ _).comp (Y.L.ν.comp ((MonoidHom.inl _ _).comp (Rb Y hS hT)))
  let ψ : (ZMod f → WeightGroup D) →* WeightGroup D :=
    { toFun := fun z => ∏ g, z g
      map_one' := by simp
      map_mul' := fun a b => by simp [Finset.prod_mul_distrib] }
  have : φ = ψ := by
    refine MonoidHom.functions_ext _ φ ψ fun g c => ?_
    have h2 : φ.comp (MonoidHom.mulSingle (fun _ : ZMod f => WeightGroup D) g) =
        ψ.comp (MonoidHom.mulSingle (fun _ : ZMod f => WeightGroup D) g) := by
      apply QuotientGroup.monoidHom_ext
      have : Finite D.P := ArtinGaloisProofs.F8R_S.finite_P D
      refine MonoidHom.functions_ext _ _ _ fun w a => ?_
      show (Y.L.ν (Rb Y hS hT (Pi.mulSingle g (QuotientGroup.mk (Pi.mulSingle w a : ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D))), 1)).1 =
        ∏ h, (Pi.mulSingle g (QuotientGroup.mk (Pi.mulSingle w a : ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D)) : ZMod f → WeightGroup D) h
      rw [nu_single, Finset.prod_pi_mulSingle', if_pos (Finset.mem_univ g)]
    exact DFunLike.congr_fun h2 c
  exact DFunLike.congr_fun this z

end ArtinGaloisProofs.DegreeOneLocalUnits
