import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.TraceCommutation.LocalHeckeAction
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.TraceCommutation.LocalEmbedding
import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.LocalRepresentatives
import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.OpenIdealBaseLevel
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceMapHeckeCommute
open ArtinGalois.Fam ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f44 ArtinGaloisProofs.OperatorSupportExpansion ArtinGaloisProofs.ResCorCochainOperators
open DworkFamily.St (Ql)

variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

theorem pPart_rn {x : FiniteAdelicGL₁₁ D} (hs : IsSupportedOnPlaces (IsAuxiliaryLevelPlace D n) x) : pPart D x = 1 :=
  funext fun w => hs w.1 (ArtinGaloisProofs.LevelGaloisStability.p_not_mem (D := D) (n := n) · w.2)

theorem inverseNebentypus_zero_eq_of_supported {x : FiniteAdelicGL₁₁ D} (hs : IsSupportedOnPlaces (IsAuxiliaryLevelPlace D n) x) : inverseNebentypus D c 0 𝔞 x = inverseNebentypus D c 0 𝔞 1 :=
  ArtinGaloisProofs.LocalLevelHeckeOperator.inverseNebentypus_congr D c 0 𝔞 fun w hw => by
    rcases hw with hw | hw
    · rw [hs w (fun h => p_not_rn hw h), map_one]
    · rw [rn0] at hw; exact absurd hw (fun ⟨_, h, _⟩ => h)

section acts
variable (H0 : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => inverseNebentypus D c 0 𝔞 u.1))
include H0

theorem smul_rn (r : LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) {x : FiniteAdelicGL₁₁ D} (hs : IsSupportedOnPlaces (IsAuxiliaryLevelPlace D n) x)
    (hr : quotientToLevelZeroQuotient D c n 𝔞 r = ((inverseNebentypus D c 0 𝔞 x : (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞)ˣ) : LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞))
    (m : LatticeCoefficientModule D c W0 n (bI D c n 𝔞)) : r • m = m := by
  apply (eM D c W0 n 𝔞).injective
  rw [eM_smul, hr, inverseNebentypus_zero_eq_of_supported hs]
  exact ArtinGaloisProofs.LocalLevelHeckeOperator.eps_one D c W0 0 𝔞 cc H0 _

theorem positiveMonoidAction_eq_self_of_supG {x : FiniteAdelicGL₁₁ D} (hs : IsSupportedOnPlaces (IsAuxiliaryLevelPlace D n) x) (m : LatticeCoefficientModule D c W0 n (bI D c n 𝔞)) :
    positiveMonoidAction D c W0 n (bI D c n 𝔞) x m = m := by
  have hb : ∀ y ∈ DescendedBasicLattice c W0, ((1 : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D x)) y ∈ DescendedBasicLattice c W0 := fun y hy => by
    rw [pPart_rn hs, map_one, one_smul]; exact hy
  have e : scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) 1 (pPart D x) m = m := by
    unfold scAct
    rw [dif_pos hb]
    have hid : (((1 : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D x)).restrictScalars c.O).restrict hb = LinearMap.id := by
      ext y; simp [pPart_rn hs]
    rw [hid, LinearMap.baseChange_id, LinearMap.id_apply]
  unfold positiveMonoidAction
  rw [LinearMap.smul_apply, e]
  exact smul_rn H0 _ hs (phiB_mk_algebraMap_iwasawa x) m

theorem rho_rn (Hn : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1)
      (fun u => inverseNebentypus D c n (bI D c n 𝔞) u.1))
    (u : LevelSubgroup D n cc) (hs : IsSupportedOnPlaces (IsAuxiliaryLevelPlace D n) u.1) : coefficientModuleRep D c W0 n (bI D c n 𝔞) cc u = 1 := by
  refine LinearMap.ext fun m => ?_
  have hid : ((WeylModulePadicRepresentation (WFb W0) (pPart D u.1)).restrictScalars c.O).restrict (Hn.1 u) = LinearMap.id := by
    ext y; simp [pPart_rn hs]
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.coefficientModuleRep_eq D c W0 n (bI D c n 𝔞) cc Hn, LinearMap.smul_apply, hid, LinearMap.baseChange_id,
    LinearMap.id_apply, Module.End.one_apply]
  exact smul_rn H0 _ hs (phiB_inverseNebentypus u.1) m

end acts

theorem supported_localEmbedding (w : AuxiliaryLevelPlace D n) (a : G (LocalCorrespondence.lf w.1) D.N) : IsSupportedOnPlaces (IsAuxiliaryLevelPlace D n) (transportedLocalEmbedding₂ D w.1 a) := fun w' h =>
  localComponent_localEmbedding_of_ne₄ (fun e => h (by rw [e]; exact w.2)) a

theorem localEmbedding_mem_levelSubgroup_iff (hcc : 1 ≤ cc) (w : AuxiliaryLevelPlace D n) (a : G (LocalCorrespondence.lf w.1) D.N) :
    transportedLocalEmbedding₂ D w.1 a ∈ LevelSubgroup D n cc ↔ a ∈ J1g (x := LocalCorrespondence.lf w.1) (n := D.N) (B.b + 1) := by
  have hs : ((LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))) = LevelSubgroupConditions D n cc := (ArtinGalois.Fam.levelSubgroupOpenCompact_holds D n cc hcc).1
  constructor
  · intro h
    have := ArtinGaloisProofs.AuxiliaryPlaceOperator.localComponent_mem_parahoric_at_auxiliary_place hcc ⟨_, h⟩ w.2
    rw [localComponent_localEmbedding₂] at this
    exact (tau_mem a).1 this
  · intro h
    show _ ∈ (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))
    rw [hs]
    intro w'
    by_cases e : w' = w.1
    · subst e
      rw [localComponent_localEmbedding₂]
      obtain ⟨j, hj⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above w.2
      refine ⟨fun hi => ?_, fun hi => (ArtinGaloisProofs.AuxiliaryPlaceOperator.not_P hj hi).elim, fun _ => (tau_mem a).2 h, fun hi => ?_⟩
      · exfalso
        obtain ⟨v, hv, hov⟩ := hi
        rw [ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hj] at hv
        exact D.qS j n hv.1
      · exact ((tau_mem a).2 h).1
    · rw [localComponent_localEmbedding_of_ne₄ e]
      exact ⟨fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup (D := D), fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _,
        fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _, fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_integralPoints (D := D)⟩

theorem dec_rn (hcc : 1 ≤ cc) (w : AuxiliaryLevelPlace D n) (u : LevelSubgroup D n cc) :
    ∃ h ∈ J1g (x := LocalCorrespondence.lf w.1) (n := D.N) (B.b + 1), ∃ v : LevelSubgroup D n cc,
      (u : FiniteAdelicGL₁₁ D) = transportedLocalEmbedding₂ D w.1 h * v ∧ ∀ k, Commute (transportedLocalEmbedding₂ D w.1 k) (v : FiniteAdelicGL₁₁ D) := by
  set h : G (LocalCorrespondence.lf w.1) D.N := tau D w.1 (atW D w.1 u.1) with hh
  have hm : h ∈ J1g (x := LocalCorrespondence.lf w.1) (n := D.N) (B.b + 1) :=
    (tau_mem h).1 (by rw [hh, tau_tau]; exact ArtinGaloisProofs.AuxiliaryPlaceOperator.localComponent_mem_parahoric_at_auxiliary_place hcc u w.2)
  refine ⟨h, hm, ⟨(transportedLocalEmbedding₂ D w.1 h)⁻¹ * u.1, (LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).inv_mem ((localEmbedding_mem_levelSubgroup_iff hcc w h).2 hm)) u.2⟩,
    by simp, fun k => commute_localEmbedding₂ k ?_⟩
  rw [map_mul, map_inv, localComponent_localEmbedding₂, hh, tau_tau, inv_mul_cancel]

def locR (hcc : 1 ≤ cc)
    (H0 : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => inverseNebentypus D c 0 𝔞 u.1))
    (Hn : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1)
      (fun u => inverseNebentypus D c n (bI D c n 𝔞) u.1)) (w : AuxiliaryLevelPlace D n) :
    Loc (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) (LocalCorrespondence.lf w.1) D.N (B.b + 1) where
  jw := transportedLocalEmbedding₂ D w.1
  mem_iff := localEmbedding_mem_levelSubgroup_iff hcc w
  triv := fun a ha => rho_rn H0 Hn ⟨_, ha⟩ (supported_localEmbedding w a)
  dec := dec_rn hcc w

end ArtinGaloisProofs.TraceMapHeckeCommute
