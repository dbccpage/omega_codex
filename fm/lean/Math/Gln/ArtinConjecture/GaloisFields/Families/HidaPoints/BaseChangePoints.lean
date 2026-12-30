import Gln.ArtinConjecture.GaloisFields.Families.HidaPoints.BaseChangeSinglePoint
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.IwasawaFiniteOrderFactorization
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.Iwasawa ArtinGalois.Fam Filter
open DworkFamily.St (Ql Gal)
open ArtinGalois.ZW (Reached IsOf IsBase IsBaseChangeFamily)

set_option maxHeartbeats 800000
section pt
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {a : Axis A 𝓕} {b : FiniteOrderDiamondBase D c}

theorem onHidaFamily_of_isBaseChangeFamily (Sl : Slice a b) {Bz : ArtinSoluble.Z.Base B.p} {X : Family Bz (LimitField.ofField _ D.K) Sl.Λ}
    (hX : IsBase Sl X) {Z : Over b 𝓕.A} {z : Z.ext (oW b.c') →+* Sl.Λ}
    (hzL : ∀ t : 𝓕.A, z (Z.eL (oW b.c') (Z.bT t)) = Sl.s (𝓕.toW (algebraMap _ _ t)))
    (hzR : ∀ u, z (Z.eR (oW b.c') u) = algebraMap _ Sl.Λ (ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 u))
    {R : Reached D A} {Y : Family Bz R.L Sl.Λ} (hY : IsBaseChangeFamily X R Y)
    (hBB : ∀ χ y Fs, 𝓕.Appr χ y Fs → ∀ (R : Reached D A), ∀ᶠ n in (ArtinSoluble.NatHyperfilter : Filter ℕ), letI := R.inst n;
      ∀ π π' : Form, IsOf π (Fs n) → π'.G = Gal (R.F R.m n) → π.IsBC π' →
        ∃ φ' : RamanujanSelberg.G (R.F R.m n) D.N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ (Fs n) φ' ∧ IsOf π' φ')
    {x : Sl.Λ →+* PadicComplexUltrapower B.p} (hx : x ∈ Y.pts) : ArtinGalois.LevelBaseChangePoints.LiesOverApproximantForm 𝓕 Sl R Z z x (Y.π x) := by
  obtain ⟨d, -, hd⟩ := hY.d
  have hxX : x ∈ X.pts := ((hd x).1 hx).1
  have hFo : Sl.IsFiniteOrderSlicePoint x := ((hX.pts x).1 hxX).1
  obtain ⟨χ, yx, Fs, hAp, hExt, hIsOf⟩ := hX.forms x hxX
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := y_ex hzR hFo hExt hzL
  have hZA : 𝓕.ZAppr Z χ y Fs := classicalPoint_of hAp y hy2 hy4
  refine ⟨χ, y, Fs, hZA, hy1, fun o => ?_, fun Zn _ hF11c => ?_⟩
  · rw [hzR]
    have : ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 (algebraMap b.c'.WW _ o) = algebraMap b.c'.WW (A.IW b.c') o := by
      simp [ArtinGalois.Fam.iwasawaAlgebraMap]
    rw [this]; exact hFo.1 o
  haveI := ArtinGaloisProofs.f6_64.WeightGroup_isFiniteZpModule D
  haveI := ArtinGaloisProofs.f6_64.CoefficientRing_pComplete b.c'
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
  have t4 : ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), (X.π x m).IsBC (Y.π x m) := hY.bc x hx
  have t5 : ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), (Y.π x m).G = Gal (R.F R.m m) := fieldSeq_eq (Y.field x hx) R.seq
  have t6 : ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), IsOf (X.π x m) (Fs m) := hIsOf
  filter_upwards [t1, t2, hBB χ yx Fs hAp R, t4, t5, t6] with m hm1 hm2 hm3 hm4 hm5 hm6
  have hOnm : FormLiesOnHidaFamily (Zn m) (y.comp Z.bB) χ (Fs m) (yn m) := by
    simp only [yn, dif_pos hm1.exists]; exact hm1.exists.choose_spec
  letI := R.inst m
  have h3 : ∃ φ' : RamanujanSelberg.G (R.F R.m m) D.N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ (Fs m) φ' ∧ IsOf (Y.π x m) φ' := hm3 (X.π x m) (Y.π x m) hm6 hm5 hm4
  obtain ⟨φ', hφ1, hφ2⟩ := h3
  have hPt : ArtinGalois.LevelBaseChangePoints.IsPtBC 𝓕 R Z m (Zn m) (Yn m) (Y.π x m) :=
    ⟨χ, y, Fs, yn m, hZA, hm2, hOnm, hYL m, hYR m, φ', hφ1, hφ2⟩
  refine ⟨hOnm, hYL m, hYR m, ⟨_, hPt⟩, ?_⟩
  rintro π' ⟨χ', y', Fs', yn', -, -, hOn', hL', -, φ'', hb'', hi''⟩
  have hyn : yn' = yn m := RingHom.ext fun e => (algebraMap (Ql B.p) ℂ_[B.p]).injective
    ((RingHom.congr_fun hL' e).symm.trans (RingHom.congr_fun (hYL m) e))
  subst hyn
  have hle : D.K ≤ R.F R.m m := by
    refine le_of_G' ?_
    obtain ⟨p1, c1, o1, s1, k1, i1, eX⟩ := hm6
    obtain ⟨p2, c2, o2, s2, k2, i2, eY⟩ := hφ2
    have := hm4.le
    rw [eX, eY] at this
    exact this
  exact same_of hOnm.2 hOn'.2 hle hφ1 hb'' hφ2 hi''
end pt
end ArtinGaloisProofs.IwasawaFiniteOrderFactorization
