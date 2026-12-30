import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.CompanionPairs
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneLocalComparison
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)
open Matrix

section LocalMultiplicity
variable {x : LocalCorrespondence.LF}

theorem isTwist_one_of_trace_eq_of_dims (ha : ArtinGalois.EL.WDa) {n m : ℕ} (V : WD x n) (U : WD x m) (h : V.tr = U.tr) : TwJ U V 1 := by
  obtain ⟨e, hj⟩ := exists_isTwist_one_of_trace_eq ha V U h
  subst e; exact hj

theorem mult_norm_eq_ip_twisted_class (ha : ArtinGalois.EL.WDa) (hb : ArtinGalois.EL.WDb) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {n m k l : ℕ} (V : WD x n) (U : WD x m)
    (Ud : WD x k) (T : WD x l) (hT : V.IsTensorProductWD Ud T) (hd : ∀ w, Ud.tr w = U.tr w⁻¹) (z : ℂ) :
    (mult T (unramifiedNormCharacter x z) : ℤ) = ip (cls ha V) (twC ha z (cls ha U)) := by
  let U2 := weilDeligneNormTwist U z
  obtain ⟨T2, hT2⟩ := exists_isTensor₂ V (dualOf U2)
  have h2 : T2.tr = fun w => LocalCorrespondence.LF.nrm (-z) w * T.tr w := by
    funext w
    rw [hR.2.2.2.1 x _ _ _ _ _ _ hT2, hR.2.2.2.1 x _ _ _ _ _ _ hT, Pi.mul_apply, Pi.mul_apply, dual_tr hR, hd w,
      norm_twist_trace, ← nrm_inv]; ring
  have hj : TwJ T T2 (LocalCorrespondence.LF.nrm (-z)) := by
    have := isTwist_trans (twJ_norm_twist T (-z)) (isTwist_one_of_trace_eq_of_dims ha T2 (weilDeligneNormTwist T (-z)) (by rw [h2, norm_twist_trace]))
    simpa using this
  have hm := mult_eq_of_isTwist hj (fun w => nrm_ne _ w) (unramifiedNormCharacter x z) 1 (fun w => by
    rw [unramifiedNormCharacter_apply, ← nrm_add]; simp [nrm_zero])
  rw [hm.symm, (hb x).2.2.1 n m (n * m) V U2 (dualOf U2) T2 (dualOf_spec U2) hT2, hom_eq_classInner,
    cls_tw ha z U U2 (norm_twist_trace U z)]

end LocalMultiplicity

section chi
variable {x : LocalCorrespondence.LF}

def normPowCharacter (x : LocalCorrespondence.LF) (z : ℂ) : x.Kˣ →* ℂˣ where
  toFun y := Units.mk0 (((‖(y : x.K)‖ : ℝ) : ℂ) ^ z) (by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd (by exact_mod_cast h) (norm_ne_zero_iff.2 y.ne_zero))
  map_one' := by ext; simp
  map_mul' y y' := by
    ext; simp only [Units.val_mul, Units.val_mk0, norm_mul]
    push_cast
    exact Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _) z

theorem normPowCharacter_cont (z : ℂ) : Continuous (normPowCharacter x z) := by
  have hv : Continuous fun y : x.Kˣ => (((‖(y : x.K)‖ : ℝ) : ℂ) ^ z) := by
    refine Continuous.cpow ?_ continuous_const fun y => ?_
    · exact Complex.continuous_ofReal.comp (continuous_norm.comp Units.continuous_val)
    · exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 y.ne_zero)
  refine Units.continuous_iff.2 ⟨hv, ?_⟩
  have : (fun y : x.Kˣ => (((normPowCharacter x z y)⁻¹ : ℂˣ) : ℂ)) = fun y : x.Kˣ => ((((‖(y : x.K)‖ : ℝ) : ℂ) ^ z))⁻¹ := by
    funext y; simp [normPowCharacter]
  rw [this]
  exact hv.inv₀ fun y => (normPowCharacter x z y).ne_zero

theorem normPowCharacter_artin_map {a : LocalCorrespondence.ArtinMapFamily} (hA : LocalCorrespondence.IsArt a) (z : ℂ) (w : x.W) : ((normPowCharacter x z (a x w) : ℂˣ) : ℂ) = LocalCorrespondence.LF.nrm z w := by
  simp only [normPowCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, (hA x).2.1 w, LocalCorrespondence.LF.nrm]
  have hq : (0 : ℝ) < x.q := by exact_mod_cast Nat.pos_of_ne_zero (q_ne x)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (zpow_pos hq _).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne')]
  rw [← Complex.ofReal_log (zpow_pos hq _).le, Real.log_zpow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hq.le]
  push_cast; ring_nf

end chi

theorem isSum_norm_twist {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) (z : ℂ) : WD.IsSum (fun _ : Unit => V) (fun _ => z) (weilDeligneNormTwist V z) := by
  refine ⟨by simp, fun _ => 1, ?_, fun _ => ⟨by simp [norm_twist_monodromy], fun w => by simp [norm_twist_rho]⟩⟩
  rw [iSup_unique]
  exact LinearMap.range_eq_top.2 fun y => ⟨y, by simp⟩

structure Hyps (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) : Prop where
  hL : LocalCorrespondence.IsLocalLanglandsData a ε r
  loc : ArtinGalois.DeligneLocalConstants.Loc
  M : Main
  B : Base
  O : Ops
  MF : MonoFun
  FG : FunGam
  FS : FunSum
  h22 : ParameterEqOfGammaFactorEq
  ha : ArtinGalois.EL.WDa
  hb : ArtinGalois.EL.WDb
  hR : ArtinGalois.FamilyRanksAndTraces.Ranks
  art : ArtinGalois.WeilDeligneLocalFacts.ArtinFamilyBounded
  sum : ArtinGalois.WeilDeligneLocalFacts.DirectSumDetLFactor
  lz : ArtinGalois.WeilDeligneLocalFacts.InverseLFactorZerosCountable

section cmp
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : Hyps a ε r) {F : Fld} [NumberField F]
include H

theorem det_cmp {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} {A X : Fam F} (h : IsCmp r F ρ A X) (v : RamanujanSelberg.Pl F) (w : (lf v).W) :
    ((A.fin v).ρ w).det = ((X.fin v).ρ w).det :=
  (localDetMultEq_of_companion H.hL H.h22 H.M H.O H.MF H.FG H.FS h v).1 w

theorem dual_tr_fam {A Ad : Fam F} (hd : Dual A Ad) (v : RamanujanSelberg.Pl F) (w : (lf v).W) :
    (Ad.fin v).tr w = (A.fin v).tr w⁻¹ := by
  obtain ⟨e, he, -⟩ := hd
  rw [H.hR.2.2.2.2.1 _ _ _ _ (he v) w, tr_cast]

theorem iso_cmp {n n' : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} {ρ' : AbsGaloisRat → GL (Fin n') ℂ} {A X A' X' : Fam F}
    (h : IsCmp r F ρ A X) (h' : IsCmp r F ρ' A' X') (v : RamanujanSelberg.Pl F) (z : ℂ) :
    ip (cls H.ha (A.fin v)) (twC H.ha z (cls H.ha (A'.fin v))) = ip (cls H.ha (X.fin v)) (twC H.ha z (cls H.ha (X'.fin v))) := by
  have E := H.O.1 a ε r H.hL F F
  obtain ⟨Ad, hd⟩ := (E.1 A' A').2.1
  obtain ⟨Xd, hdx⟩ := (E.1 X' X').2.1
  obtain ⟨φ, hφ⟩ := (E.1 A Ad).1
  obtain ⟨ψ, hψ⟩ := (E.1 X Xd).1
  have hm := (localDetMultEq_tensor_dual H.hL H.h22 H.M H.B H.O H.MF H.FG H.FS H.hR h h' hd hdx hφ hψ v).2.1 (unramifiedNormCharacter _ z) (isOpen_ker_unramifiedNormCharacter z)
  rw [← mult_norm_eq_ip_twisted_class H.ha H.hb H.hR (A.fin v) (A'.fin v) (Ad.fin v) (φ.fin v) (hφ.1 v) (dual_tr_fam H hd v) z,
    ← mult_norm_eq_ip_twisted_class H.ha H.hb H.hR (X.fin v) (X'.fin v) (Xd.fin v) (ψ.fin v) (hψ.1 v) (dual_tr_fam H hdx v) z, hm]

theorem frob_ex (v : RamanujanSelberg.Pl F) : ∃ Φ : (lf v).W, LocalCorrespondence.LF.deg Φ = -1 := (H.M.llc.2.1.1 (lf v)).2.2

theorem monodromy_eq_zero_of_companion {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} {A X : Fam F} (h : IsCmp r F ρ A X) (v : RamanujanSelberg.Pl F) : (A.fin v).N = 0 := by
  obtain ⟨Φ, hΦ⟩ := frob_ex H v
  exact N_of_bdd _ (H.art F n ρ A h.1 h.2.2.1 v) Φ hΦ

theorem monodromy_eq_zero_of_isCmp {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} {A X : Fam F} (h : IsCmp r F ρ A X) (v : RamanujanSelberg.Pl F) : (X.fin v).N = 0 := by
  obtain ⟨f, hf⟩ := h.2.2.2.1
  have hSA : Small A := (H.MF.1 a ε r H.hL F A (cmp_mono H.MF H.hL h)).1
  have hSX : Small X := H.M.small a ε r H.hL F (single f) X (isSum_single (sph_of_ofForm hf)) (ofSum_single H.O H.hL hf)
  have hBA := H.art F n ρ A h.1 h.2.2.1 v
  have keyA := ((H.hb (lf v)).2.2.2.2.2.1 _ (A.fin v) (hSA.1 v)).2.1 hBA
  have hBX : ArtinGalois.ConverseMainTheoremsReduction.Bdd (X.fin v) := by
    refine ((H.hb (lf v)).2.2.2.2.2.1 _ (X.fin v) (hSX.1 v)).2.2 fun t U ht hU => ?_
    have hA0 := keyA t (weilDeligneNormTwist (A.fin v) t) ht (isSum_norm_twist _ _)
    have e1 : (ArtinGalois.EL.hom (X.fin v) U : ℤ) = ip (cls H.ha (X.fin v)) (twC H.ha t (cls H.ha (X.fin v))) := by
      rw [hom_eq_classInner, cls_tw H.ha t (X.fin v) U (by funext w; exact trace_of_isTwist (isTwist_of_isSum_unique hU) w)]
    have e2 : (ArtinGalois.EL.hom (A.fin v) (weilDeligneNormTwist (A.fin v) t) : ℤ) = ip (cls H.ha (A.fin v)) (twC H.ha t (cls H.ha (A.fin v))) := by
      rw [hom_eq_classInner, cls_tw H.ha t (A.fin v) _ (norm_twist_trace _ _)]
    have hi := iso_cmp H h h v t
    have h0 : (ArtinGalois.EL.hom (X.fin v) U : ℤ) = 0 := by rw [e1, ← hi, ← e2, hA0]; rfl
    exact_mod_cast h0
  obtain ⟨Φ, hΦ⟩ := frob_ex H v
  exact N_of_bdd _ hBX Φ hΦ

theorem epsilonIsMonomial_of (v : RamanujanSelberg.Pl F) (D : LocalCorrespondence.Ms (lf v)) (Φ : (lf v).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) : EpsilonIsMonomial ε D Φ :=
  fun n V => (H.loc.2.1 a ε r H.hL (lf v) D n V Φ hΦ).1

theorem gam_cmp {n n' : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} {ρ' : AbsGaloisRat → GL (Fin n') ℂ} {A X A' X' : Fam F}
    (h : IsCmp r F ρ A X) (h' : IsCmp r F ρ' A' X') (v : RamanujanSelberg.Pl F) (D : LocalCorrespondence.Ms (lf v)) (Φ : (lf v).W)
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) (z : ℂ) :
    ∀ᶠ s in cocountable, Gam ε D Φ (VirtualTwistedTensor H.ha z (cls H.ha (A.fin v)) (cls H.ha (A'.fin v))) s =
      Gam ε D Φ (VirtualTwistedTensor H.ha z (cls H.ha (X.fin v)) (cls H.ha (X'.fin v))) s := by
  have E := H.O.1 a ε r H.hL F F
  obtain ⟨φ, hφ⟩ := (E.1 A A').1
  obtain ⟨ψ, hψ⟩ := (E.1 X X').1
  have E22 := (localDetMultEq_tensor H.hL H.h22 H.M H.O H.MF H.FG H.FS H.hR h h' hφ hψ v).2.2
  let U := weilDeligneNormTwist (φ.fin v) z
  let V := weilDeligneNormTwist (ψ.fin v) z
  have hTU : TwBy a (φ.fin v) (normPowCharacter (lf v) z) U := ⟨rfl, fun w => by rw [normPowCharacter_artin_map H.hL.1 z w]; rfl⟩
  have hTV : TwBy a (ψ.fin v) (normPowCharacter (lf v) z) V := ⟨rfl, fun w => by rw [normPowCharacter_artin_map H.hL.1 z w]; rfl⟩
  have hid := E22 D Φ (normPowCharacter (lf v) z) U (dualOf U) V (dualOf V) (normPowCharacter_cont z) hΦ hTU (dualOf_spec U) hTV (dualOf_spec V)
  have hUN : U.N = 0 := (norm_twist_monodromy _ _).trans (N_isTen (hφ.1 v) (monodromy_eq_zero_of_companion H h v) (monodromy_eq_zero_of_companion H h' v))
  have hVN : V.N = 0 := (norm_twist_monodromy _ _).trans (N_isTen (hψ.1 v) (monodromy_eq_zero_of_isCmp H h v) (monodromy_eq_zero_of_isCmp H h' v))
  have hG := Gam_of_gamma H.ha H.hR H.sum H.hL.2.1 (epsilonIsMonomial_of H v D Φ hΦ) H.lz hΦ U (dualOf U) V (dualOf V) hUN hVN
    (dualOf_spec U) (dualOf_spec V) hid
  rwa [class_twisted_tensor H.ha H.hR z (A.fin v) (A'.fin v) U (by
      rw [norm_twist_trace]; funext w; rw [H.hR.2.2.2.1 _ _ _ _ _ _ _ (hφ.1 v)]; rfl),
    class_twisted_tensor H.ha H.hR z (X.fin v) (X'.fin v) V (by
      rw [norm_twist_trace]; funext w; rw [H.hR.2.2.2.1 _ _ _ _ _ _ _ (hψ.1 v)]; rfl)] at hG

end cmp
end ArtinGaloisProofs.WeilDeligneLocalComparison
