import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.SameSatakeParameters
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main

set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
noncomputable section
namespace ArtinGaloisProofs.F9_two
open ArtinGalois.Fam

theorem bad_elem {S A : Type} [CommRing S] [Nontrivial S] [CommRing A] [IsDomain A] [Algebra S A]
    [Algebra.IsIntegral S A] {x : A} (hx : x ≠ 0) : ∃ s : S, algebraMap S A s ∈ Ideal.span {x} ∧ s ≠ 0 := by
  by_contra hc
  push Not at hc
  refine hx (Ideal.span_singleton_eq_bot.1 (Ideal.eq_bot_of_comap_eq_bot (R := S) ?_))
  exact eq_bot_iff.2 fun s hs => (Submodule.mem_bot S).2 (hc s hs)

theorem surj_of_frac {S A' A T' T : Type} [CommRing S] [CommRing A'] [IsDomain A'] [CommRing A] [IsDomain A]
    [CommRing T'] [IsDomain T'] [IsIntegrallyClosed T'] [CommRing T] [IsDomain T] (a' : A' →+* T') (a : A →+* T)
    (s' : S →+* T') (f : T' →+* T) (g : A' →+* A) (hf : Function.Injective f) (ha' : Function.Injective a')
    (hfg : ∀ x, f (a' x) = a (g x)) (key : ∀ x : A, ∃ u v : A', g v ≠ 0 ∧ g v * x = g u)
    (frac : ∀ t : T, ∃ x d : A, d ≠ 0 ∧ t * a d = a x) (hint : ∀ t : T, (f.comp s').IsIntegralElem t) :
    Function.Surjective f := by
  intro t
  obtain ⟨x, d, hd, e1⟩ := frac t
  obtain ⟨u1, v1, hv1, eu1⟩ := key x
  obtain ⟨u2, v2, hv2, eu2⟩ := key d
  have hu2 : u2 ≠ 0 := fun z => by
    rw [z, map_zero] at eu2
    exact mul_ne_zero hv2 hd eu2
  have hv1' : v1 ≠ 0 := fun z => hv1 (by rw [z, map_zero])
  have et : t * f (a' (u2 * v1)) = f (a' (u1 * v2)) := by
    have e2 : a (g v1 * x) = a (g u1) := congrArg a eu1
    have e3 : a (g v2 * d) = a (g u2) := congrArg a eu2
    simp only [map_mul, hfg] at e2 e3 ⊢
    rw [← e3, ← e2, ← e1]
    ring
  let F' := FractionRing T'
  let fK : F' →+* FractionRing T := IsFractionRing.map hf
  have mp : ∀ z, fK (algebraMap _ _ z) = algebraMap _ _ (f z) := fun z => IsLocalization.map_eq _ z
  let q : F' := algebraMap _ _ (a' (u1 * v2)) / algebraMap _ _ (a' (u2 * v1))
  have den : f (a' (u2 * v1)) ≠ 0 := by
    rw [map_ne_zero_iff _ hf, map_ne_zero_iff _ ha']
    exact mul_ne_zero hu2 hv1'
  have hq : fK q = algebraMap _ _ t := by
    rw [map_div₀, mp, mp, div_eq_iff, ← map_mul, et]
    rw [map_ne_zero_iff _ (IsFractionRing.injective _ _)]
    exact den
  have intq : IsIntegral T' q := by
    obtain ⟨P, hP, hPe⟩ := hint t
    refine ⟨P.map s', hP.map _, fK.injective ?_⟩
    rw [map_zero, Polynomial.eval₂_map, Polynomial.hom_eval₂, hq]
    have hc : fK.comp ((algebraMap T' F').comp s') = (algebraMap T _).comp (f.comp s') :=
      RingHom.ext fun z => mp (s' z)
    rw [hc, ← Polynomial.hom_eval₂, hPe, map_zero]
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff F').1 inferInstance intq
  refine ⟨r, IsFractionRing.injective T (FractionRing T) ?_⟩
  rw [← mp, hr, hq]

variable [CanP] {B : Base}

theorem sr_noeth (D : Datum B) (c : Coef B) : IsNoetherianRing (WeightDiamondIwasawaAlgebra D c) := by
  obtain ⟨_, _⟩ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree D
  obtain ⟨_, _, _⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c
  infer_instance

theorem evSr_char (hS : WeightRingProperties) {D : Datum B} {c : Coef B} {χ χ' : Arith D} {e : WeightDiamondIwasawaAlgebra D c →+* Ql B.p}
    (h : EvSr χ e) (h' : EvSr χ' e) : χ = χ' := by
  have k : ∀ g : WeightGroup D × Dg D, ((χ.μ g.1 : Ql B.p) * χ.δ g.2) = (χ'.μ g.1 : Ql B.p) * χ'.δ g.2 :=
    fun g => (h.2.1 g).symm.trans (h'.2.1 g)
  exact (hS B D c).2.2.2.2.1 χ χ' (MonoidHom.ext fun g => Units.ext (by simpa using k (g, 1)))
    (MonoidHom.ext fun g => Units.ext (by simpa using k (1, g)))

variable {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}

theorem alg_inj (𝓕 : FamilyThroughAnchor 𝔊 φ0) : Function.Injective (algebraMap 𝓕.A 𝓕.TT) := fun _ _ e =>
  IsFractionRing.injective 𝓕.A (FractionRing 𝓕.A) (congrArg Subtype.val e)

theorem tt_inj (𝓕 : FamilyThroughAnchor 𝔊 φ0) : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) := (alg_inj 𝓕).comp 𝓕.inj

theorem tt_frac (𝓕 : FamilyThroughAnchor 𝔊 φ0) (t : 𝓕.TT) : ∃ x d : 𝓕.A, d ≠ 0 ∧ t * algebraMap _ _ d = algebraMap _ _ x := by
  obtain ⟨⟨u, v⟩, e⟩ := IsLocalization.surj (nonZeroDivisors 𝓕.A) (show FractionRing 𝓕.A from t.1)
  exact ⟨u, v.1, nonZeroDivisors.coe_ne_zero v, Subtype.ext e⟩

theorem facts (hUp : Up) (hF : FamilyThroughAnchorTheorems) (𝓕 : FamilyThroughAnchor 𝔊 φ0) :
    Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT ∧ IsIntegrallyClosed 𝓕.TT ∧
    (∃ J : Ideal 𝓕.A, (∃ a ∈ J, 𝓕.x0 a ≠ 0) ∧
      (∀ (L : Type) [Field L] (y : 𝓕.A →+* L), 𝔊.good L (y.comp 𝓕.π) ↔ ∃ a ∈ J, y a ≠ 0) ∧
      ∀ a ∈ J, Algebra.Etale (WeightDiamondIwasawaAlgebra D c) (Localization.Away a)) ∧
    (∀ (L : Type) [Field L] (y : 𝓕.A →+* L), 𝔊.good L (y.comp 𝓕.π) →
      ∃! x : 𝓕.TT →+* L, x.comp (algebraMap _ _) = y) ∧
    (∀ χ (y : 𝓕.TT →+* Ql B.p), 𝓕.Cl χ y → ∃ Fs, 𝓕.Appr χ y Fs) ∧
    ∀ χ (y y' : 𝓕.TT →+* Ql B.p) Fs Fs', 𝓕.Appr χ y Fs → 𝓕.Appr χ y' Fs' →
      y.comp (algebraMap _ _) = y'.comp (algebraMap 𝓕.A _) →
      ∀ᶠ n in NatHyperfilter₂, ∀ f f' : AbstractLevelHeckeAlgebra D c n →+* Ql B.p, EvF n χ (Fs n) f → EvF n χ (Fs' n) f' → f = f' := by
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨P, -, -, -, hg, fin, ic, -, lift, -⟩ := (hF B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨-, -, -, -, x1, -, ⟨J, -, -, hJ, het⟩, -, hc, -⟩ := P
  refine ⟨fin, ic, ⟨J, (hJ _ _).1 hg, hJ, het⟩, lift, fun χ y hy => ?_, fun χ y y' Fs Fs' hy hy' e => ?_⟩
  · obtain ⟨Fs, hA⟩ := (hc χ (y.comp (algebraMap 𝓕.A 𝓕.TT)) ⟨hy.1, hy.2.1, hy.2.2⟩).1
    exact ⟨Fs, hy, hA.1, hA.2.mono fun n hn => hn.2⟩
  · have apx : ∀ {z : 𝓕.TT →+* Ql B.p} {Gs}, 𝓕.Appr χ z Gs → 𝓕.toCmp.IsApproximantSequence χ (z.comp (algebraMap 𝓕.A 𝓕.TT)) Gs := by
      intro z Gs hz
      refine ⟨hz.2.1, ?_⟩
      obtain ⟨f, hf, -⟩ := hz.2.1
      exact (hz.2.2.and hf).mono fun n hn => ⟨(cuspidal_of_isForm hn.2.1).2, hn.1⟩
    refine (hc χ (y.comp (algebraMap 𝓕.A 𝓕.TT)) ⟨hy.1.1, hy.1.2.1, hy.1.2.2⟩).2 _ _ (apx hy) ?_
    rw [e]
    exact apx hy'

theorem sep (hUp : Up) (hS : WeightRingProperties) (hF : FamilyThroughAnchorTheorems) (𝓕 : FamilyThroughAnchor 𝔊 φ0) {D' : Datum B}
    {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} (𝓕' : FamilyThroughAnchor 𝔊' φ0') (f : 𝓕'.TT →+* 𝓕.TT) (eK : D'.K = D.K)
    (h : 𝓕.A) (hh : ∀ χ x Fs, 𝓕.Appr χ x Fs → x (algebraMap _ _ h) ≠ 0 →
      ∃ χ' Fs', 𝓕'.Appr χ' (x.comp f) Fs' ∧ ∀ᶠ n in NatHyperfilter₂, IsCuspidalBaseChange₃ (Fs n) (Fs' n))
    (g : 𝓕'.A →+* 𝓕.A) (hg : ∀ x, f (algebraMap _ _ x) = algebraMap _ _ (g x))
    {χ : Arith D} {e : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hμ : IsOfFinOrder χ.μ) (hev : EvSr χ e)
    {y y' : 𝓕.A →+* Ql B.p} (hy : y.comp (algebraMap _ _) = e) (hy' : y'.comp (algebraMap _ _) = e)
    (gy : 𝔊.good _ (y.comp 𝓕.π) ∧ y h ≠ 0) (gy' : 𝔊.good _ (y'.comp 𝓕.π) ∧ y' h ≠ 0)
    (hyy : y.comp g = y'.comp g) : y = y' := by
  obtain ⟨-, -, -, -, -, uniq'⟩ := facts hUp hF 𝓕'
  obtain ⟨-, -, -, lift, cl, -⟩ := facts hUp hF 𝓕
  have mk : ∀ z : 𝓕.A →+* Ql B.p, z.comp (algebraMap _ _) = e → 𝔊.good _ (z.comp 𝓕.π) ∧ z h ≠ 0 →
      ∃ (Z : 𝓕.TT →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ) (χ' : Arith D') (Fs' : ℕ → RamanujanSelberg.G D'.K D'.N → ℂ),
      Z.comp (algebraMap _ _) = z ∧ 𝓕.Appr χ Z Fs ∧ 𝓕'.Appr χ' (Z.comp f) Fs' ∧ ∀ᶠ n in NatHyperfilter₂, IsCuspidalBaseChange₃ (Fs n) (Fs' n) := by
    intro z hz hgz
    obtain ⟨Z, hZ, -⟩ := lift _ z hgz.1
    have hcl : 𝓕.Cl χ Z := by
      refine ⟨?_, hμ, ?_⟩
      · show 𝔊.good _ ((Z.comp (algebraMap 𝓕.A 𝓕.TT)).comp 𝓕.π)
        rw [hZ]; exact hgz.1
      · show EvSr χ ((Z.comp (algebraMap 𝓕.A 𝓕.TT)).comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A))
        rw [hZ, hz]; exact hev
    obtain ⟨Fs, hFs⟩ := cl χ Z hcl
    obtain ⟨χ', Fs', h', hbc⟩ := hh χ Z Fs hFs (by rw [← RingHom.comp_apply, hZ]; exact hgz.2)
    exact ⟨Z, Fs, χ', Fs', hZ, hFs, h', hbc⟩
  obtain ⟨Y, Fs, χ', Fs', hY, hYA, hYA', hbc⟩ := mk y hy gy
  obtain ⟨Y2, Gs, χ'', Gs', hY2, hY2A, hY2A', hbc2⟩ := mk y' hy' gy'
  have ea : (Y.comp f).comp (algebraMap 𝓕'.A _) = (Y2.comp f).comp (algebraMap 𝓕'.A _) := RingHom.ext fun t => by
    have e1 : Y (algebraMap _ _ (g t)) = y (g t) := DFunLike.congr_fun hY _
    have e2 : Y2 (algebraMap _ _ (g t)) = y' (g t) := DFunLike.congr_fun hY2 _
    show Y (f _) = Y2 (f _)
    rw [hg, e1, e2]
    exact DFunLike.congr_fun hyy t
  have eχ : χ' = χ'' := evSr_char hS hYA'.1.2.2 (by
    show EvSr χ'' (((Y.comp f).comp (algebraMap 𝓕'.A _)).comp (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.A))
    rw [ea]; exact hY2A'.1.2.2)
  subst eχ
  obtain ⟨f1, hf1, hl1⟩ := hYA.2.1
  obtain ⟨f2, hf2, hl2⟩ := hY2A.2.1
  obtain ⟨f1', hf1', -⟩ := hYA'.2.1
  obtain ⟨f2', hf2', -⟩ := hY2A'.2.1
  have ev : ∀ᶠ n in NatHyperfilter₂, f1 n = f2 n := by
    filter_upwards [hf1, hf2, hf1', hf2', hbc, hbc2, uniq' _ _ _ _ _ hYA' hY2A' ea] with n a1 a2 b1 b2 c1 c2 u
    have e1 := u _ _ b1.2 b2.2
    exact eigensystem_eq_of_span_eq (pair eK c1 c2 (sat_eq (cuspidal_of_isForm b1.1) (cuspidal_of_isForm b2.1) b1.2 (e1 ▸ b2.2))) a1.1 a1.2 a2.2
  have hπ := isLim_unique hl1 hl2 ev
  refine RingHom.ext fun t => ?_
  obtain ⟨t, rfl⟩ := 𝓕.surj t
  rw [← hY, ← hY2]
  exact DFunLike.congr_fun hπ t

set_option maxHeartbeats 400000 in
theorem part1 (hUp : Up) (hS : WeightRingProperties) (hF : FamilyThroughAnchorTheorems) (hdeg : ArtinGalois.FA.F_degree) (𝓕 : FamilyThroughAnchor 𝔊 φ0) {D' : Datum B}
    (L : DatumLiesOver D D') {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} (𝓕' : FamilyThroughAnchor 𝔊' φ0') (f : 𝓕'.TT →+* 𝓕.TT)
    (eF : D'.F = D.F) (eK : D'.K = D.K) (hf : IsFamilyBaseChangeMap 𝓕' 𝓕 L f) : Function.Bijective f := by
  obtain ⟨fin', ic', -, -, -, -⟩ := facts hUp hF 𝓕'
  obtain ⟨fin, -, ⟨J, ⟨a, haJ, ha0⟩, hJ, het⟩, -, -, -⟩ := facts hUp hF 𝓕
  obtain ⟨hm, hA, -, h, hh0, hh⟩ := hf
  have hσ : Function.Bijective (L.sm c) := sm_bijective_of_field_eq L c eF
  have := (ArtinGaloisProofs.f6_65.sr_normal (D := D) c).1
  have := (ArtinGaloisProofs.f6_65.sr_normal (D := D) c).2
  have := (ArtinGaloisProofs.f6_65.sr_normal (D := D') c).1
  have := sr_noeth D c
  have int' : Algebra.IsIntegral (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT := Algebra.IsIntegral.of_finite _ _
  have inj : Function.Injective f := by
    rw [RingHom.injective_iff_ker_eq_bot]
    have hp : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
    refine Ideal.eq_bot_of_comap_eq_bot (R := WeightDiamondIwasawaAlgebra D' c) (eq_bot_iff.2 fun s hs => (Submodule.mem_bot _).2 ?_)
    rw [Ideal.mem_comap, RingHom.mem_ker, hm.1, map_eq_zero_iff _ (tt_inj 𝓕)] at hs
    exact (map_eq_zero_iff _ hσ.1).1 hs
  choose g0 hg0 using hA
  let g : 𝓕'.A →+* 𝓕.A :=
    { toFun := g0
      map_one' := alg_inj 𝓕 (by rw [← hg0, map_one, map_one, map_one])
      map_mul' := fun x y => alg_inj 𝓕 (by rw [← hg0, map_mul, map_mul, map_mul, hg0, hg0])
      map_zero' := alg_inj 𝓕 (by rw [← hg0, map_zero, map_zero, map_zero])
      map_add' := fun x y => alg_inj 𝓕 (by rw [← hg0, map_add, map_add, map_add, hg0, hg0]) }
  have hg : ∀ x, f (algebraMap _ _ x) = algebraMap _ _ (g x) := hg0
  have ginj : Function.Injective g := fun x y e => alg_inj 𝓕' (inj (by rw [hg, hg, e]))
  let σi : WeightDiamondIwasawaAlgebra D c →+* WeightDiamondIwasawaAlgebra D' c := (RingEquiv.ofBijective (L.sm c) hσ).symm.toRingHom
  have σσ : ∀ s, L.sm c (σi s) = s := fun s => (RingEquiv.ofBijective (L.sm c) hσ).apply_symm_apply s
  let alg' : Algebra (WeightDiamondIwasawaAlgebra D c) 𝓕'.A := ((algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.A).comp σi).toAlgebra
  have := 𝓕.fin
  have finA' : Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕'.A := by
    have h1 : (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.A).Finite := RingHom.finite_algebraMap.2 𝓕'.fin
    have h2 : σi.Finite := RingHom.Finite.of_surjective _ (RingEquiv.ofBijective (L.sm c) hσ).symm.surjective
    exact h1.comp h2
  have fA : FaithfulSMul (WeightDiamondIwasawaAlgebra D c) 𝓕.A := (faithfulSMul_iff_algebraMap_injective _ _).2 𝓕.inj
  have fA' : FaithfulSMul (WeightDiamondIwasawaAlgebra D c) 𝓕'.A := (faithfulSMul_iff_algebraMap_injective _ _).2
    (𝓕'.inj.comp (RingEquiv.ofBijective (L.sm c) hσ).symm.injective)
  let gS : 𝓕'.A →ₐ[WeightDiamondIwasawaAlgebra D c] 𝓕.A :=
    { g with
      commutes' := fun s => alg_inj 𝓕 ((hg _).symm.trans ((hm.1 (σi s)).trans
        (congrArg (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) (σσ s)))) }
  have intA : Algebra.IsIntegral (WeightDiamondIwasawaAlgebra D c) 𝓕.A := Algebra.IsIntegral.of_finite _ _
  have hah : a * h ≠ 0 := mul_ne_zero (fun e => ha0 (by rw [e, map_zero])) fun e => hh0 (by rw [e, map_zero])
  obtain ⟨s, hs, hs0⟩ := bad_elem (S := WeightDiamondIwasawaAlgebra D c) hah
  obtain ⟨χ, e, hμ, hev, hes⟩ := char_ex hS hs0
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 hs
  have ne : ∀ y : 𝓕.A →+* Ql B.p, y.comp (algebraMap _ _) = e → 𝔊.good _ (y.comp 𝓕.π) ∧ y h ≠ 0 := fun y hy => by
    rw [← hy, RingHom.comp_apply, hb, map_mul, map_mul] at hes
    exact ⟨(hJ _ y).2 ⟨a, haJ, fun z => hes (by rw [z, zero_mul, zero_mul])⟩,
      fun z => hes (by rw [z, mul_zero, zero_mul])⟩
  have key : ∀ x : 𝓕.A, ∃ u v : 𝓕'.A, g v ≠ 0 ∧ g v * x = g u := by
    refine hdeg (WeightDiamondIwasawaAlgebra D c) 𝓕'.A 𝓕.A (Ql B.p) gS e ginj ?_ ?_
    · intro Q hQ hQc
      have haQ : a ∉ Q := fun hin => by
        have : algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A s ∈ Q := by
          rw [hb]
          exact Q.mul_mem_right _ (Q.mul_mem_right _ hin)
        exact hes (RingHom.mem_ker.1 (hQc ▸ Ideal.mem_comap.2 this))
      have et : Algebra.Etale (WeightDiamondIwasawaAlgebra D c) (Localization.Away a) := het a haJ
      exact (Algebra.basicOpen_subset_etaleLocus_iff (R := WeightDiamondIwasawaAlgebra D c) (f := a)).2 et.formallyEtale
        (show (⟨Q, hQ⟩ : PrimeSpectrum 𝓕.A) ∈ PrimeSpectrum.basicOpen a from haQ)
    · exact fun y y' hy hy' hyy => sep hUp hS hF 𝓕 𝓕' f eK h hh g hg hμ hev hy hy' (ne y hy) (ne y' hy') hyy
  refine ⟨inj, surj_of_frac (algebraMap 𝓕'.A 𝓕'.TT) (algebraMap 𝓕.A 𝓕.TT)
    ((algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT).comp σi) f g inj (alg_inj 𝓕') hg key (tt_frac 𝓕) fun t => ?_⟩
  have hc : f.comp ((algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT).comp σi) = algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT := RingHom.ext fun z => by
    show f _ = _
    rw [RingHom.comp_apply, hm.1, σσ]
  rw [hc]
  exact (Algebra.IsIntegral.of_finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT).isIntegral t

end ArtinGaloisProofs.F9_two
