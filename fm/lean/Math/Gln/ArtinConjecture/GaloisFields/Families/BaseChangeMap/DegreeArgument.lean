import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.Statement
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.ClassicalDensity
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeFractionField
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

theorem frac_range (hFd : ArtinGalois.FA.F_degree) {S T R L : Type} [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [IsNoetherianRing S] [CommRing T] [IsDomain T] [Algebra S T] [Module.Finite S T] [CommRing R]
    [Field L] [IsAlgClosed L]
    (hinj : Function.Injective (algebraMap S T)) (t : R →+* T)
    (hS : ∀ s, ∃ r, t r = algebraMap S T s) (x : S →+* L)
    (het : ∀ (Q : Ideal T) [Q.IsPrime], Q.comap (algebraMap S T) = RingHom.ker x → Algebra.IsEtaleAt S Q)
    (hsep : ∀ y y' : T →+* L, y.comp (algebraMap S T) = x → y'.comp (algebraMap S T) = x →
      y.comp t = y'.comp t → y = y') :
    ∀ a : T, ∃ u v, t v ≠ 0 ∧ t v * a = t u := by
  let A' : Subalgebra S T :=
    { t.range with
      algebraMap_mem' := fun s => by
        obtain ⟨r, hr⟩ := hS s
        exact ⟨r, hr⟩ }
  haveI : IsNoetherian S T := isNoetherian_of_isNoetherianRing_of_finite S T
  haveI : Module.Finite S A' := Module.Finite.of_injective (A'.val.toLinearMap) Subtype.val_injective
  haveI : FaithfulSMul S T := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : FaithfulSMul S A' := (faithfulSMul_iff_algebraMap_injective _ _).2
    (fun a b h => hinj (congrArg Subtype.val h))
  intro a
  obtain ⟨u, v, hv, huv⟩ := hFd S A' T L A'.val x Subtype.val_injective (fun Q _ hQ => het Q hQ)
    (fun y y' hy hy' h => hsep y y' hy hy' (RingHom.ext fun r => RingHom.congr_fun h ⟨t r, r, rfl⟩)) a
  obtain ⟨u0, hu0⟩ := u.2
  obtain ⟨v0, hv0⟩ := v.2
  refine ⟨u0, v0, ?_, ?_⟩
  · rw [hv0]; exact hv
  · rw [hv0, hu0]; exact huv

end ArtinGaloisProofs.HeckeFractionField

namespace ArtinGaloisProofs.HeckeFractionField
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

set_option maxHeartbeats 800000 in
theorem exists_char [CanP] (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hD : FinOrderCharsZariskiDense) {B : Base} (D : Datum B) (c : Coef B) (k : WeightDiamondIwasawaAlgebra D c)
    (hk : k ≠ 0) : ∃ χ : Arith D, IsOfFinOrder χ.μ ∧ ∃ fS : WeightDiamondIwasawaAlgebra D c →+* Ql B.p, EvSr χ fS ∧ fS k ≠ 0 := by
  have : ArtinSoluble.PComplete B.p c.O := ArtinGaloisProofs.F9_germ.coefficientRing_padicComplete hO c
  obtain ⟨⟨_, _, -, -, huO, -, ⟨_, _, hcW, hmW, -, -⟩⟩, -⟩ := hO B c
  have : IsAdicComplete (IsLocalRing.maximalIdeal c.WW) c.WW := hcW
  have : ArtinSoluble.PComplete B.p c.WW := by
    refine ArtinSoluble.PComplete.of_mem (IsLocalRing.maximalIdeal c.WW) ?_
    rw [← hmW, show (B.p : c.WW) = oW c (B.p : c.O) from (map_natCast _ _).symm]
    exact Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 fun hu =>
      (ArtinGaloisProofs.F8_zero.norm_p_lt c).ne ((huO _).1 hu))
  obtain ⟨m, ⟨eW⟩⟩ := (hS B D c).1
  obtain ⟨eP⟩ : Nonempty ((WeightGroup D × Dg D) ≃ₜ* Multiplicative (Fin (m + D.r) → ℤ_[B.p])) :=
    ArtinGaloisProofs.F8_zero.exists_torusEquiv eW
  have : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D × Dg D) := ArtinGaloisProofs.F8_zero.zpFinite eP
  let P := ArtinSoluble.Iwasawa.pushEquiv (A := c.O) eP
  obtain ⟨ev, hevA, hevG, hevk⟩ := (hD B c (m + D.r)).1 (P k) ((map_ne_zero_iff _ P.injective).2 hk)
  let F : WeightDiamondIwasawaAlgebra D c →+* Ql B.p := ev.comp P.toRingEquiv.toRingHom
  have hFA : ∀ o : c.O, F (algebraMap c.O _ o) = o := fun o => (congrArg ev (P.commutes o)).trans (hevA o)
  have hFG : ∀ g, IsOfFinOrder (F (ArtinSoluble.Iwasawa.of c.O g)) := fun g => by
    have : P (ArtinSoluble.Iwasawa.of c.O g) = ArtinSoluble.Iwasawa.of c.O (eP g) := ArtinSoluble.Iwasawa.push_of _ g
    show IsOfFinOrder (ev (P _))
    rw [this]; exact hevG _
  obtain ⟨θ, hθ, hθF⟩ := ArtinGaloisProofs.F8_zero.exists_fin_char (K := Ql B.p) (RingHom.id (Ql B.p)) eP F hFG
  obtain ⟨χ, hχ, fS, hfS, hfSG⟩ := ArtinGaloisProofs.F8_zero.exists_char_point (c := c) hS θ hθ
  obtain ⟨M, hM, hθM⟩ := isOfFinOrder_iff_pow_eq_one.1 hθ
  have hFf : F = fS := by
    refine ArtinGaloisProofs.F8_zero.ringHom_ext_open
      (ArtinGaloisProofs.F8_zero.kerOpenSubgroup θ (ArtinGaloisProofs.F8_zero.isOpen_ker_of_pow eP hM θ hθM)) (fun g hg => ?_) (fun o => ?_) fun g => ?_
    · rw [← hθF g]
      show ((θ g : (Ql B.p)ˣ) : Ql B.p) = 1
      rw [show θ g = 1 from hg, Units.val_one]
    · exact (hFA o).trans (hfS.1 o).symm
    · exact (hθF g).symm.trans (hfSG g).symm
  exact ⟨χ, hχ, fS, hfS, by rw [← hFf]; exact hevk⟩

section
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}

theorem alg_inj (𝓕 : FamilyThroughAnchor 𝔊 φ0) : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) := fun _ _ h =>
  𝓕.inj ((FaithfulSMul.algebraMap_injective 𝓕.A (integralClosure 𝓕.A (FractionRing 𝓕.A))) h)

theorem dvd_sr [IsDomain (WeightDiamondIwasawaAlgebra D c)] (𝓕 : FamilyThroughAnchor 𝔊 φ0) {a : 𝓕.A} (ha : a ≠ 0) :
    ∃ k : WeightDiamondIwasawaAlgebra D c, k ≠ 0 ∧ a ∣ algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A k :=
  ArtinGaloisProofs.ClassicalPointsDense.exists_dvd _ (RingHom.Finite.to_isIntegral (RingHom.finite_algebraMap.2 𝓕.fin)) a ha

theorem good_et [IsDomain (WeightDiamondIwasawaAlgebra D c)] (hUp : Up) (hAF : FamilyThroughAnchorTheorems) (𝓕 : FamilyThroughAnchor 𝔊 φ0) :
    ∃ k : WeightDiamondIwasawaAlgebra D c, k ≠ 0 ∧ ∀ x : WeightDiamondIwasawaAlgebra D c →+* Ql B.p, x k ≠ 0 →
      (∀ (Q : Ideal 𝓕.TT) [Q.IsPrime], Q.comap (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) = RingHom.ker x →
        Algebra.IsEtaleAt (WeightDiamondIwasawaAlgebra D c) Q) ∧
      ∀ y : 𝓕.TT →+* Ql B.p, y.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) = x → 𝓕.Good y := by
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨hP, hFK, -⟩ := (hAF B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨-, -, -, -, x0, -, ⟨J, -, ⟨a, haJ, hxa⟩, hJg, hJe⟩, -⟩ := hP
  have ha : a ≠ 0 := fun h => hxa (by rw [h, map_zero])
  obtain ⟨k, hk, q, hq⟩ := dvd_sr 𝓕 ha
  refine ⟨k, hk, fun x hx => ?_⟩
  have key : ∀ (Q : Ideal 𝓕.TT), Q.comap (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) = RingHom.ker x →
      algebraMap 𝓕.A 𝓕.TT a ∉ Q := by
    intro Q hQ haQ
    apply hx
    have h1 : algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT k ∈ Q := by
      show algebraMap 𝓕.A 𝓕.TT (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A k) ∈ Q
      rw [hq, map_mul]; exact Q.mul_mem_right _ haQ
    have h2 : k ∈ Q.comap (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) := h1
    rw [hQ] at h2; exact h2
  refine ⟨fun Q _ hQ => ?_, fun y hy => ?_⟩
  · have hbij := hFK.2 J hJg a haJ
    have : Algebra.Etale (WeightDiamondIwasawaAlgebra D c) (Localization.Away a) := hJe a haJ
    let e : Localization.Away a ≃ₐ[WeightDiamondIwasawaAlgebra D c] Localization.Away (algebraMap 𝓕.A 𝓕.TT a) :=
      AlgEquiv.ofBijective ⟨Localization.awayMap (algebraMap 𝓕.A 𝓕.TT) a, fun s => by
        rw [IsScalarTower.algebraMap_apply (WeightDiamondIwasawaAlgebra D c) 𝓕.A (Localization.Away a),
          IsScalarTower.algebraMap_apply (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (Localization.Away (algebraMap 𝓕.A 𝓕.TT a))]
        show Localization.awayMap (algebraMap 𝓕.A 𝓕.TT) a
          (algebraMap 𝓕.A (Localization.Away a) (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A s)) = _
        rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
        rfl⟩ hbij
    have : Algebra.FormallyEtale (WeightDiamondIwasawaAlgebra D c) (Localization.Away (algebraMap 𝓕.A 𝓕.TT a)) :=
      Algebra.FormallyEtale.of_equiv e
    have hsub := (Algebra.basicOpen_subset_etaleLocus_iff (R := WeightDiamondIwasawaAlgebra D c) (A := 𝓕.TT)
      (f := algebraMap 𝓕.A 𝓕.TT a)).2 this
    exact hsub (show (⟨Q, inferInstance⟩ : PrimeSpectrum 𝓕.TT) ∈
      PrimeSpectrum.basicOpen (algebraMap 𝓕.A 𝓕.TT a) from key Q hQ)
  · show C.Good ((y.comp (algebraMap 𝓕.A 𝓕.TT)).comp 𝓕.π)
    refine (hJg (Ql B.p) (y.comp (algebraMap 𝓕.A 𝓕.TT))).2 ⟨a, haJ, fun h => ?_⟩
    have hQ : (RingHom.ker y).comap (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) = RingHom.ker x := by
      rw [RingHom.comap_ker, hy]
    exact key _ hQ h

end
end ArtinGaloisProofs.HeckeFractionField
