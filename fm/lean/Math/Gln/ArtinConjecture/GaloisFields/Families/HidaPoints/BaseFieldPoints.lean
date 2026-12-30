import Gln.ArtinConjecture.GaloisFields.Families.HidaPoints.BaseChangePoints
import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.FamilyAtLevel
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SliceFamilyZeroChain
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.Iwasawa ArtinGalois.Fam Filter ArtinGaloisProofs.IwasawaFiniteOrderFactorization
open DworkFamily.St (Ql Gal)
open ArtinGalois.ZW (Reached IsOf IsBase IsBaseChangeFamily)

set_option maxHeartbeats 800000

theorem cuspidal_of_isOf {π : ArtinSoluble.Z.Form} {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (hi : IsOf π φ) :
    IsAlmostSphericalCuspForm φ := by
  obtain ⟨pos, cusp, odd, sph, k, inf, rfl⟩ := hi
  exact ⟨cusp, sph⟩

theorem exists_baseChange_isOf_of_field_eq {K K' : DworkFamily.St.Fld} {iK : NumberField K} {iK' : NumberField K'} (hK : K' = K) {n : ℕ} {π : ArtinSoluble.Z.Form}
    {φ : RamanujanSelberg.G K n → ℂ} (hi : IsOf π φ) : ∃ φ' : RamanujanSelberg.G K' n → ℂ, IsCuspidalBaseChange₃ φ φ' ∧ IsOf π φ' := by
  subst hK
  exact ⟨φ, ArtinGaloisProofs.UnramifiedAnchorFamily.baseChange_self₂ (cuspidal_of_isOf hi), hi⟩

section pt
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {a : Axis A 𝓕} {b : FiniteOrderDiamondBase D c}

theorem exists_baseChangePoint_and_same_of_field_eq {R : Reached D A} {Z : Over b 𝓕.A} {m : ℕ} {Zm : Over b (AbstractLevelHeckeAlgebra D c m)} {χ : Arith D}
    {y : Z.bar →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} (hZA : 𝓕.ZAppr Z χ y Fs) (hm2 : IsForm m χ (Fs m))
    {ynm : Zm.bar →+* Ql B.p} (hOnm : FormLiesOnHidaFamily Zm (y.comp Z.bB) χ (Fs m) ynm) {Ynm : Zm.ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]}
    (hYL : Ynm.comp (Zm.eL _) = (algebraMap (Ql B.p) ℂ_[B.p]).comp ynm)
    (hYR : ∀ o : b.c'.Br, Ynm (Zm.eR _ (algebraMap b.c'.Br _ o)) = o.1) {π : ArtinSoluble.Z.Form} (hm6 : IsOf π (Fs m))
    (hK : R.F R.m m = D.K) :
    (∃ π', ArtinGalois.LevelBaseChangePoints.IsPtBC 𝓕 R Z m Zm Ynm π') ∧ ∀ π', ArtinGalois.LevelBaseChangePoints.IsPtBC 𝓕 R Z m Zm Ynm π' → ArtinGalois.ZZ.Same π' π := by
  obtain ⟨φ', hφ1, hφ2⟩ := exists_baseChange_isOf_of_field_eq (K' := R.F R.m m) (iK' := R.inst m) hK hm6
  letI := R.inst m
  refine ⟨⟨π, χ, y, Fs, ynm, hZA, hm2, hOnm, hYL, hYR, φ', hφ1, hφ2⟩, ?_⟩
  rintro π' ⟨χ', y', Fs', yn', -, -, hOn', hL', -, φ'', hb'', hi''⟩
  have hyn : yn' = ynm := RingHom.ext fun e => (algebraMap (Ql B.p) ℂ_[B.p]).injective
    ((RingHom.congr_fun hL' e).symm.trans (RingHom.congr_fun hYL e))
  subst hyn
  exact same_of hOnm.2 hOn'.2 hK.symm.le hφ1 hb'' hφ2 hi''

theorem onHidaFamily_of_chain_length_zero (Sl : Slice a b) {Bz : ArtinSoluble.Z.Base B.p} {X : Family Bz (LimitField.ofField _ D.K) Sl.Λ}
    (hX : IsBase Sl X) {Z : Over b 𝓕.A} {z : Z.ext (oW b.c') →+* Sl.Λ}
    (hzL : ∀ t : 𝓕.A, z (Z.eL (oW b.c') (Z.bT t)) = Sl.s (𝓕.toW (algebraMap _ _ t)))
    (hzR : ∀ u, z (Z.eR (oW b.c') u) = algebraMap _ Sl.Λ (ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 u))
    {R : Reached D A} (hR : R.m = 0) {x : Sl.Λ →+* PadicComplexUltrapower B.p} (hxX : x ∈ X.pts) :
    ArtinGalois.LevelBaseChangePoints.LiesOverApproximantForm 𝓕 Sl R Z z x (X.π x) := by
  have hFo : Sl.IsFiniteOrderSlicePoint x := ((hX.pts x).1 hxX).1
  obtain ⟨χ, yx, Fs, hAp, hExt, hIsOf⟩ := hX.forms x hxX
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := y_ex hzR hFo hExt hzL
  have hZA : 𝓕.ZAppr Z χ y Fs := classicalPoint_of hAp y hy2 hy4
  refine ⟨χ, y, Fs, hZA, hy1, fun o => ?_, fun Zn _ hF11c => ?_⟩
  · rw [hzR]
    have : ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 (algebraMap b.c'.WW _ o) = algebraMap b.c'.WW (A.IW b.c') o := by
      simp [ArtinGalois.Fam.iwasawaAlgebraMap]
    rw [this]; exact hFo.1 o
  have := ArtinGaloisProofs.f6_64.WeightGroup_isFiniteZpModule D
  have := ArtinGaloisProofs.f6_64.CoefficientRing_pComplete b.c'
  have hfin : ∀ g : WeightGroup D, IsOfFinOrder (((algebraMap (Ql B.p) ℂ_[B.p]).comp (y.comp Z.bB)) (of _ g)) := fun g => by
    have h1 : IsOfFinOrder (cstQ B.p (y (Z.bB (of _ g)))) := by rw [hy3]; exact isOfFinOrder_slicePointWeightMap_of hFo g
    have h2 : IsOfFinOrder (y (Z.bB (of _ g))) := finOrder_of_inj (cstQ B.p).toMonoidHom (constantEmbedding_injective B.p) h1
    obtain ⟨n, hn, e⟩ := (isOfFinOrder_iff_pow_eq_one).1 h2
    exact (isOfFinOrder_iff_pow_eq_one).2 ⟨n, hn, by rw [RingHom.comp_apply, RingHom.comp_apply, ← map_pow, e, map_one]⟩
  obtain ⟨ev, hev1, -, hev3⟩ := exists_eval (p := B.p) (integersToCompletedUnramified b.c') ((algebraMap (Ql B.p) ℂ_[B.p]).comp (y.comp Z.bB))
    hfin (Obr (Oof B b.c'.Ep)).subtype fun o => by
      show ((integersToCompletedUnramified b.c' o : b.c'.Br) : ℂ_[B.p]) = algebraMap (Ql B.p) ℂ_[B.p] (y (Z.bB (algebraMap _ _ o)))
      rw [hy4]; rfl
  classical
  let yn : ∀ n, (Zn n).bar →+* Ql B.p := fun n =>
    if h : ∃ yn, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn then h.choose else (bar_ex (Zn n) (y.comp Z.bB)).choose
  have hynB : ∀ n s, yn n ((Zn n).bB s) = y (Z.bB s) := fun n s => by
    by_cases h : ∃ yn, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn
    · simp only [yn, dif_pos h]; exact RingHom.congr_fun h.choose_spec.1 s
    · simp only [yn, dif_neg h]; exact RingHom.congr_fun (bar_ex (Zn n) (y.comp Z.bB)).choose_spec s
  have hcomp : ∀ n s, ev (mapCoeff (WeightGroup D) (integersToCompletedUnramified b.c') s) = algebraMap (Ql B.p) ℂ_[B.p] (yn n ((Zn n).bB s)) :=
    fun n s => by
      have h := RingHom.congr_fun hev3 s
      simp only [RingHom.comp_apply] at h
      rw [h, hynB]
  let Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p] := fun n => Ypt (Zn n) (yn n) ev (hcomp n)
  have hYL : ∀ n, (Yn n).comp ((Zn n).eL _) = (algebraMap (Ql B.p) ℂ_[B.p]).comp (yn n) := fun n =>
    RingHom.ext fun e => extendedPoint_includeLeft (Zn n) (yn n) ev (hcomp n) e
  have hYR : ∀ n (o : b.c'.Br), Yn n ((Zn n).eR _ (algebraMap b.c'.Br _ o)) = o.1 := fun n o =>
    (extendedPoint_includeRight (Zn n) (yn n) ev (hcomp n) _).trans (hev1 o)
  refine ⟨yn, Yn, ?_⟩
  have hL : LimOf χ (yx.comp 𝓕.πT) Fs := hAp.2.1
  obtain ⟨fL, hfL, -⟩ := hL
  have t1 : ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), ∃! yn, FormLiesOnHidaFamily (Zn m) (y.comp Z.bB) χ (Fs m) yn := hF11c χ y Fs hZA
  have t2 : ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), IsForm m χ (Fs m) := hfL.mono fun m h => h.1
  have t6 : ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), IsOf (X.π x m) (Fs m) := hIsOf
  filter_upwards [t1, t2, R.chain, t6] with m hm1 hm2 hm3 hm6
  have hOnm : FormLiesOnHidaFamily (Zn m) (y.comp Z.bB) χ (Fs m) (yn m) := by
    simp only [yn, dif_pos hm1.exists]; exact hm1.exists.choose_spec
  have hK : R.F R.m m = D.K := by rw [hR]; exact hm3.1
  exact ⟨hOnm, hYL m, hYR m, exists_baseChangePoint_and_same_of_field_eq hZA hm2 hOnm (hYL m) (hYR m) hm6 hK⟩
end pt
end ArtinGaloisProofs.SliceFamilyZeroChain
