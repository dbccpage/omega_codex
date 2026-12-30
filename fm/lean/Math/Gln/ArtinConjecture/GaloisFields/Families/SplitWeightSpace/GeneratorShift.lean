import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.NormIsProduct
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DegreeOneLocalUnits
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem coe_umap_eq_cmap {K : Type} [Field K] [NumberField K] (g : K ≃+* K) (v v' : HeightOneSpectrum (𝓞 K))
    (hv : ∀ x, v'.valuation K (g x) = v.valuation K x) (u : (v.adicCompletionIntegers K)ˣ) :
    (((ArtinGaloisProofs.rk_cyc.umap g v v' hv u : (v'.adicCompletionIntegers K)ˣ) : v'.adicCompletionIntegers K) :
      v'.adicCompletion K) = ArtinGaloisProofs.rk_cyc.adicCompletionMap g v v' hv ((u : v.adicCompletionIntegers K) : v.adicCompletion K) :=
  rfl

theorem shift_single {G : Type} [Monoid G] {f : ℕ} [NeZero f] (g : ZMod f) (c : G) :
    (fun h => (Pi.mulSingle g c : ZMod f → G) (h - 1)) = Pi.mulSingle (g + 1) c := by
  funext h
  by_cases hh : h = g + 1
  · subst hh; simp
  · have : h - 1 ≠ g := fun e => hh (by rw [← e]; ring)
    rw [Pi.mulSingle_eq_of_ne this, Pi.mulSingle_eq_of_ne hh]

def shM {G : Type} [Monoid G] {f : ℕ} [NeZero f] : (ZMod f → G) →* (ZMod f → G) where
  toFun z h := z (h - 1)
  map_one' := rfl
  map_mul' _ _ := rfl

variable [CanP] {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f)

theorem gam_F : Y.γ ∈ Gal D.F := IntermediateField.fixingSubgroup_antitone D.hFK Y.hγ.1

include Y in
theorem stab (g : AbsGaloisRat) (hg : g ∈ Gal D.F) : ∀ x ∈ D'.F, g x ∈ D'.F := Y.cF.2.2.2.1 g hg

def gR : D'.F ≃+* D'.F :=
  ArtinGaloisProofs.rk_cyc.restrictToStableField D'.F Y.γ (stab Y Y.γ (gam_F Y)) (stab Y Y.γ⁻¹ (inv_mem (gam_F Y)))

theorem coe_gR_eq_generator_apply (x : D'.F) : ((gR Y x : D'.F) : Qb) = Y.γ (x : Qb) := rfl

theorem gR_inclusion (a : D.F) : gR Y (IntermediateField.inclusion Y.L.hF a) = IntermediateField.inclusion Y.L.hF a := by
  apply Subtype.ext
  show Y.γ (a : Qb) = (a : Qb)
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (gam_F Y) (a : Qb) a.2

theorem asIdeal_eq_map_of_moves {v1 v2 : RamanujanSelberg.Pl D'.F} (h : MvP Y.γ v1 v2) :
    v2.asIdeal = v1.asIdeal.map (RingOfIntegers.mapRingEquiv (gR Y)) := by
  rw [ArtinGaloisProofs.rk_cyc.eq_plMap_of_moves_place Y.γ D'.F (RingOfIntegers.mapRingEquiv (gR Y)) (fun x => rfl) v1 v2 h]; rfl

theorem hcv {v1 v2 : RamanujanSelberg.Pl D'.F} (h : MvP Y.γ v1 v2) :
    ∀ x, v2.valuation D'.F (gR Y x) = v1.valuation D'.F x :=
  ArtinGaloisProofs.rk_cyc.val_map (gR Y) v1 v2 (asIdeal_eq_map_of_moves Y h)

variable (hS : Y.Spl)
include hS

theorem f_shift {v1 v2 : D'.P} {w : D.P} (h1 : PlaceLiesAbove v1.1 w.1) (h2 : PlaceLiesAbove v2.1 w.1) (h : MvP Y.γ v1.1 v2.1)
    (z : w.1.adicCompletion D.F) :
    (ee Y hS v2 w h2).f z = ArtinGaloisProofs.rk_cyc.adicCompletionMap (gR Y) v1.1 v2.1 (hcv Y h) ((ee Y hS v1 w h1).f z) := by
  have e1 : ∀ a : D.F, (ee Y hS v1 w h1).f (algebraMap D.F _ a) =
      algebraMap D'.F (v1.1.adicCompletion D'.F) (IntermediateField.inclusion Y.L.hF a) := (ee_over_deg_eq_one_and_valued_eq Y hS v1 w h1).1
  have e2 : ∀ a : D.F, (ee Y hS v2 w h2).f (algebraMap D.F _ a) =
      algebraMap D'.F (v2.1.adicCompletion D'.F) (IntermediateField.inclusion Y.L.hF a) := (ee_over_deg_eq_one_and_valued_eq Y hS v2 w h2).1
  refine congrFun (ArtinGaloisProofs.e_deg.eq_on (ee Y hS v2 w h2).cont
    ((ArtinGaloisProofs.rk_cyc.continuous_adicCompletionMap _ _ _ (hcv Y h)).comp (ee Y hS v1 w h1).cont) fun a => ?_) z
  show (ee Y hS v2 w h2).f (algebraMap D.F _ a) =
    ArtinGaloisProofs.rk_cyc.adicCompletionMap (gR Y) v1.1 v2.1 (hcv Y h) ((ee Y hS v1 w h1).f (algebraMap D.F _ a))
  rw [e2, e1, ArtinGaloisProofs.rk_cyc.cmap_algebraMap, gR_inclusion]

variable [NeZero f] (hT : PlacesAboveFormTorsors Y)
include hT

set_option maxHeartbeats 800000 in
theorem shift_eq (hD : WeightGaloisAction.PDense) (x : WeightGroup D') :
    (Y.σ (x, 1)).1 = Rb Y hS hT (fun g => (Req Y hS hT).symm x (g - 1)) := by
  let φ : WeightGroup D' →* WeightGroup D' := (MonoidHom.fst _ _).comp (Y.σ.comp (MonoidHom.inl _ _))
  let ψ : WeightGroup D' →* WeightGroup D' := (Rb Y hS hT).comp ((shM (G := WeightGroup D) (f := f)).comp (Req Y hS hT).symm.toMonoidHom)
  have hφ : Continuous φ := continuous_fst.comp (Y.cont.comp (continuous_id.prodMk continuous_const))
  have hψ : Continuous ψ := (continuous_Rb Y hS hT).comp
    ((continuous_pi fun g => continuous_apply (g - 1)).comp (Req Y hS hT).symm.continuous)
  obtain ⟨m, ⟨e⟩⟩ := (ArtinGaloisProofs.F8R_S.exists_weightGroup_equiv_padicInt_pi D').2
  have : T2Space (WeightGroup D') := e.toHomeomorph.symm.t2Space
  have key : φ = ψ := by
    refine hD B D' (WeightGroup D') φ ψ hφ hψ fun v' x u hu => ?_
    obtain ⟨⟨g, w⟩, rfl⟩ := (eqv Y hS hT).surjective v'
    obtain ⟨a, rfl⟩ := Lam_surj Y hS (v' := eqv Y hS hT (g, w)) (w := w) (eqv_lies_over_snd Y hS hT (g, w)) u
    have hm : MvP Y.γ (eqv Y hS hT (g, w)).1 (eqv Y hS hT (g + 1, w)).1 := tt_moves_to_add_one Y hS hT w g
    have hu2 := ArtinGaloisProofs.rk_cyc.coe_umap_eq_algebraMap (gR Y) _ _ (hcv Y hm) (Lam Y hS (eqv Y hS hT (g, w)) w a) x hu
    have hL : Lam Y hS (eqv Y hS hT (g + 1, w)) w a =
        ArtinGaloisProofs.rk_cyc.umap (gR Y) _ _ (hcv Y hm) (Lam Y hS (eqv Y hS hT (g, w)) w a) := by
      apply Units.ext; apply Subtype.ext
      rw [coe_umap_eq_cmap, Lam_eq Y hS (eqv_lies_over_snd Y hS hT (g + 1, w)), Lam_eq Y hS (eqv_lies_over_snd Y hS hT (g, w)), localUnitMap_coe_coe, localUnitMap_coe_coe,
        f_shift Y hS (eqv_lies_over_snd Y hS hT (g, w)) (eqv_lies_over_snd Y hS hT (g + 1, w)) hm]
    show (Y.σ (QuotientGroup.mk (atv _ _), 1)).1 =
      Rb Y hS hT (fun h => (Req Y hS hT).symm (QuotientGroup.mk (atv _ _)) (h - 1))
    have hσ := Y.σW (eqv Y hS hT (g, w)) (eqv Y hS hT (g + 1, w)) x (gR Y x) (Lam Y hS (eqv Y hS hT (g, w)) w a)
      (ArtinGaloisProofs.rk_cyc.umap (gR Y) _ _ (hcv Y hm) (Lam Y hS (eqv Y hS hT (g, w)) w a)) hm (coe_gR_eq_generator_apply Y x) hu hu2
    refine (congrArg Prod.fst hσ).trans ?_
    have hX : (QuotientGroup.mk (atv (eqv Y hS hT (g, w)) (Lam Y hS (eqv Y hS hT (g, w)) w a)) : WeightGroup D') =
        Req Y hS hT (Pi.mulSingle g (QuotientGroup.mk (Pi.mulSingle w a : ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D))) := by
      rw [Req_apply, Rb_mulSingle_mk_eq_mk_mulSingle]; rfl
    have hsym : (Req Y hS hT).symm (QuotientGroup.mk (atv (eqv Y hS hT (g, w)) (Lam Y hS (eqv Y hS hT (g, w)) w a))) =
        Pi.mulSingle g (QuotientGroup.mk (Pi.mulSingle w a : ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D)) := by
      rw [hX, ContinuousMulEquiv.symm_apply_apply]
    have hR : Rb Y hS hT (fun h => (Req Y hS hT).symm
        (QuotientGroup.mk (atv (eqv Y hS hT (g, w)) (Lam Y hS (eqv Y hS hT (g, w)) w a))) (h - 1)) =
        QuotientGroup.mk (Pi.mulSingle (eqv Y hS hT (g + 1, w)) (Lam Y hS (eqv Y hS hT (g + 1, w)) w a) :
          ArtinGaloisProofs.F8R_S.LocalUnitsProduct₂ D') := by
      rw [hsym, shift_single, Rb_mulSingle_mk_eq_mk_mulSingle]
    rw [hR, hL]
    rfl
  exact DFunLike.congr_fun key x

end ArtinGaloisProofs.DegreeOneLocalUnits
