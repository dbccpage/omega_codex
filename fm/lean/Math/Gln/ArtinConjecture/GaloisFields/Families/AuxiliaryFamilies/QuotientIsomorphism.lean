import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.SimplePoints.UniquePointOfForm
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.UnramifiedCharacters
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.UniquenessThroughGoodPoint
set_option autoImplicit false
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AnchorFamilyExistence
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem smallU (hI : InLev) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hok : D.SatisfiesStandingConditions) (hf : IsForm 0 χ φ)
    (htor : ∀ w, Toral w φ) (w : RamanujanSelberg.Pl D.K) (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) : SmallU w φ := by
  intro ar ε r hL V hV
  obtain ⟨U, hU⟩ := htor w ar ε r hL V hV
  refine ⟨U, hU, fun i x z hx hn hz => ?_⟩
  obtain ⟨g, hg⟩ := (hL.1 (LocalCorrespondence.lf w)).1 x
  have hd : LocalCorrespondence.LF.deg g = 0 := (ArtinGaloisProofs.f43.deg_zero hL.1 g).2 (by rw [hg]; exact hx)
  have h1 := (hI B D φ ⟨hf.1, ArtinGaloisProofs.F8F_rec.sph_of_form hf⟩ hok.1 htor).1 hf.2.2.2.2.1 ar ε r hL w hw V U hV hU g i
    (by rw [hg]; exact hn) hd
  exact (hz g hg).symm.trans h1

theorem lim_unique {χ : Arith D} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} {y y' : bT D c →+* Ql B.p}
    (h : LimOf χ y Fs) (h' : LimOf χ y' Fs) : y = y' := by
  obtain ⟨f, hf, hl⟩ := h
  obtain ⟨f', hf', hl'⟩ := h'
  refine RingHom.ext fun t => tendsto_nhds_unique ((hl t).congr' ?_) (hl' t)
  filter_upwards [hf, hf'] with n hn hn'
  rw [ArtinGalois.Fam.formPointUnique_holds B D c n χ (Fs n) (f n) (f' n) hn.1 (ArtinGaloisProofs.F8F_rec.sph_of_form hn.1) hn.2 hn'.2]

theorem exists_iso (Z Z' : Cmp D c) (hS : WeightRingProperties) (h : RingHom.ker Z.π = RingHom.ker Z'.π) :
    ∃ e : Z.A ≃+* Z'.A, (∀ t, e (Z.π t) = Z'.π t) ∧ ∀ a, e (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A a) = algebraMap (WeightDiamondIwasawaAlgebra D c) Z'.A a := by
  let e : Z.A ≃+* Z'.A := (RingHom.quotientKerEquivOfSurjective Z.surj).symm.trans
    ((Ideal.quotEquivOfEq h).trans (RingHom.quotientKerEquivOfSurjective Z'.surj))
  have he : ∀ t, e (Z.π t) = Z'.π t := fun t => by
    have : (RingHom.quotientKerEquivOfSurjective Z.surj).symm (Z.π t) = Ideal.Quotient.mk _ t :=
      (RingEquiv.symm_apply_eq _).2 rfl
    simp only [e, RingEquiv.trans_apply, this]
    rfl
  obtain ⟨-, ⟨l, lsurj, hl⟩, -⟩ := hS B D c
  refine ⟨e, he, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := lsurj a
  rw [← Z.compat s _ ((hl s _).2 rfl), ← Z'.compat s _ ((hl s _).2 rfl), he]

theorem adic_of_equiv {R S : Type} [CommRing R] [CommRing S] (E : R ≃+* S) {I : Ideal R} (h : IsAdicComplete I R) :
    IsAdicComplete (I.map E.toRingHom) S := (IsAdicComplete.congr_ringEquiv (I := I) E).2 h

theorem away_of_equiv {R R' S S' : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing S'] [Algebra R S]
    [Algebra R' S'] (e : R ≃+* R') (E : S ≃+* S') (hE : ∀ a, E (algebraMap R S a) = algebraMap R' S' (e a)) (b : R')
    (h : Function.Bijective (Localization.awayMap (algebraMap R S) (e.symm b))) :
    Function.Bijective (Localization.awayMap (algebraMap R' S') b) := by
  let L1 : Localization.Away (e.symm b) ≃+* Localization.Away b :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (e.symm b)) (T := Submonoid.powers b)
      (Localization.Away (e.symm b)) (Localization.Away b) e (by simp [Submonoid.map_powers])
  let L2 : Localization.Away (algebraMap R S (e.symm b)) ≃+* Localization.Away (algebraMap R' S' b) :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (algebraMap R S (e.symm b)))
      (T := Submonoid.powers (algebraMap R' S' b)) (Localization.Away (algebraMap R S (e.symm b)))
      (Localization.Away (algebraMap R' S' b)) E (by simp [Submonoid.map_powers, hE])
  have key : (Localization.awayMap (algebraMap R' S') b).comp L1.toRingHom =
      L2.toRingHom.comp (Localization.awayMap (algebraMap R S) (e.symm b)) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (e.symm b)) (RingHom.ext fun a => ?_)
    simp [L1, L2, Localization.awayMap, IsLocalization.Away.map, hE]
  have : (Localization.awayMap (algebraMap R' S') b : _ → _) =
      L2 ∘ Localization.awayMap (algebraMap R S) (e.symm b) ∘ L1.symm := funext fun z => by
    simpa using RingHom.congr_fun key (L1.symm z)
  rw [this]
  exact L2.bijective.comp (h.comp L1.symm.bijective)

variable (Z Z' : Cmp D c) (e : Z.A ≃+* Z'.A)

theorem comp_e (he : ∀ t, e (Z.π t) = Z'.π t) {L : Type} [CommRing L] (x : Z'.A →+* L) :
    (x.comp e.toRingHom).comp Z.π = x.comp Z'.π := RingHom.ext fun t => congrArg x (he t)

theorem symm_e (he : ∀ t, e (Z.π t) = Z'.π t) (t : bT D c) : e.symm (Z'.π t) = Z.π t := by
  rw [← he, RingEquiv.symm_apply_apply]

theorem cls_e (C : Cx D c H) (he : ∀ t, e (Z.π t) = Z'.π t) (ha : ∀ a, e (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A a) = algebraMap (WeightDiamondIwasawaAlgebra D c) Z'.A a)
    (χ : Arith D) (x : Z'.A →+* Ql B.p) : Z.Cls C χ (x.comp e.toRingHom) ↔ Z'.Cls C χ x := by
  unfold Cmp.Cls
  rw [comp_e Z Z' e he, show (x.comp e.toRingHom).comp (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A) = x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) Z'.A) from
    RingHom.ext fun a => congrArg x (ha a)]

theorem approximates_comp_equiv_iff (he : ∀ t, e (Z.π t) = Z'.π t) (χ : Arith D) (x : Z'.A →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ) :
    Z.IsApproximantSequence χ (x.comp e.toRingHom) Fs ↔ Z'.IsApproximantSequence χ x Fs := by
  unfold Cmp.IsApproximantSequence
  rw [comp_e Z Z' e he]

theorem etale_e (ha : ∀ a, e (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A a) = algebraMap (WeightDiamondIwasawaAlgebra D c) Z'.A a) (a : Z.A)
    (h : Algebra.Etale (WeightDiamondIwasawaAlgebra D c) (Localization.Away a)) : Algebra.Etale (WeightDiamondIwasawaAlgebra D c) (Localization.Away (e a)) := by
  let E : Localization.Away a ≃+* Localization.Away (e a) :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers a) (T := Submonoid.powers (e a))
      (Localization.Away a) (Localization.Away (e a)) e (by rw [Submonoid.map_powers]; rfl)
  let E' : Localization.Away a ≃ₐ[WeightDiamondIwasawaAlgebra D c] Localization.Away (e a) :=
    AlgEquiv.ofRingEquiv (f := E) fun r => by
        show E (algebraMap (WeightDiamondIwasawaAlgebra D c) (Localization.Away a) r) = _
        rw [IsScalarTower.algebraMap_apply (WeightDiamondIwasawaAlgebra D c) Z.A (Localization.Away a),
          IsScalarTower.algebraMap_apply (WeightDiamondIwasawaAlgebra D c) Z'.A (Localization.Away (e a))]
        simp only [E, IsLocalization.ringEquivOfRingEquiv_eq, ha]
  exact Algebra.Etale.of_equiv E'

theorem isFamilyThroughForm_e (C : Cx D c H) (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (he : ∀ t, e (Z.π t) = Z'.π t)
    (ha : ∀ a, e (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A a) = algebraMap (WeightDiamondIwasawaAlgebra D c) Z'.A a) (h : IsFamilyThroughForm C χ0 φ0 Z) : IsFamilyThroughForm C χ0 φ0 Z' := by
  obtain ⟨hloc, hinj, hfin, hgal, x0, hx0, ⟨J, hJp, ⟨a0, ha0, hne⟩, hgood, het⟩, hsinf, happ, hd⟩ := h
  haveI := hloc
  haveI := hfin
  let ε : Z.A →ₗ[WeightDiamondIwasawaAlgebra D c] Z'.A :=
    ({ e.toRingHom with commutes' := ha } : Z.A →ₐ[WeightDiamondIwasawaAlgebra D c] Z'.A).toLinearMap
  have cc : ∀ {L : Type} [CommRing L] (x : Z.A →+* L), (x.comp e.symm.toRingHom).comp e.toRingHom = x := fun x =>
    RingHom.ext fun a => congrArg x (e.symm_apply_apply a)
  refine ⟨e.isLocalRing, ?_, Module.Finite.of_surjective ε e.surjective, fun g hg t t' ht => ?_,
    x0.comp e.symm.toRingHom, ⟨?_, fun a => hx0.2 _⟩, ⟨J.map e.toRingHom, ?_, ⟨e a0, Ideal.mem_map_of_mem _ ha0, ?_⟩,
      fun L _ y => ?_, fun b hb => ?_⟩, ?_, fun χ x hx => ?_, fun χ x Fs hx hF => ?_⟩
  · intro u v huv
    rw [← ha, ← ha] at huv
    exact hinj (e.injective huv)
  · rw [← he, ← he, hgal g hg t t' ht]
  · rw [← comp_e Z Z' e he, cc]; exact hx0.1
  · refine Ideal.map_le_iff_le_comap.2 (hJp.trans fun b hb => ?_)
    obtain ⟨k, hk⟩ := hb
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.1 hk
    exact ⟨k, Ideal.mem_span_singleton.2 ⟨e u, by rw [← map_pow, hu, map_mul, map_natCast]; rfl⟩⟩
  · rwa [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e.symm_apply_apply]
  · rw [← comp_e Z Z' e he, hgood L]
    constructor
    · rintro ⟨a, haJ, hy⟩; exact ⟨e a, Ideal.mem_map_of_mem _ haJ, hy⟩
    · rintro ⟨b, hb, hy⟩
      obtain ⟨a, haJ, rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).1 hb
      exact ⟨a, haJ, hy⟩
  · obtain ⟨a, haJ, rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).1 hb
    exact etale_e Z Z' e ha a (het a haJ)
  · refine eq_bot_iff.2 fun b hb => ?_
    rw [Submodule.mem_sInf] at hb
    have : e.symm b ∈ (⊥ : Ideal Z.A) := by
      rw [← hsinf, Submodule.mem_sInf]
      rintro P ⟨χ, x, hx, rfl⟩
      exact hb _ ⟨χ, x.comp e.symm.toRingHom, (cls_e Z Z' e C he ha χ _).1 (by rw [cc]; exact hx), rfl⟩
    rw [Ideal.mem_bot] at this ⊢
    rw [← e.apply_symm_apply b, this, map_zero]
  · obtain ⟨⟨Fs, hFs⟩, hu⟩ := happ χ _ ((cls_e Z Z' e C he ha χ x).2 hx)
    exact ⟨⟨Fs, (approximates_comp_equiv_iff Z Z' e he χ x Fs).1 hFs⟩,
      fun Fs Fs' h h' => hu Fs Fs' ((approximates_comp_equiv_iff Z Z' e he χ x Fs).2 h) ((approximates_comp_equiv_iff Z Z' e he χ x Fs').2 h')⟩
  · exact hd χ _ Fs ((cls_e Z Z' e C he ha χ x).2 hx) ((approximates_comp_equiv_iff Z Z' e he χ x Fs).2 hF)

theorem exists_iso_closure : ∃ E : integralClosure Z.A (FractionRing Z.A) ≃+* integralClosure Z'.A (FractionRing Z'.A),
    ∀ a, E (algebraMap Z.A _ a) = algebraMap Z'.A _ (e a) := by
  let E0 : FractionRing Z.A ≃+* FractionRing Z'.A := IsFractionRing.ringEquivOfRingEquiv e
  have hE : ∀ a, E0 (algebraMap Z.A _ a) = algebraMap Z'.A _ (e a) := fun a => by simp [E0]
  have hE' : ∀ b, E0.symm (algebraMap Z'.A _ b) = algebraMap Z.A _ (e.symm b) := fun b => by
    rw [RingEquiv.symm_apply_eq, hE, e.apply_symm_apply]
  have h1 : ∀ x : integralClosure Z.A (FractionRing Z.A), IsIntegral Z'.A (E0 x.1) := fun x =>
    IsIntegral.map_of_comp_eq e.toRingHom E0.toRingHom (RingHom.ext fun a => (hE a).symm) x.2
  have h2 : ∀ x : integralClosure Z'.A (FractionRing Z'.A), IsIntegral Z.A (E0.symm x.1) := fun x =>
    IsIntegral.map_of_comp_eq e.symm.toRingHom E0.symm.toRingHom (RingHom.ext fun a => (hE' a).symm) x.2
  exact ⟨{ toFun := fun x => ⟨E0 x.1, h1 x⟩
           invFun := fun x => ⟨E0.symm x.1, h2 x⟩
           left_inv := fun x => Subtype.ext (E0.symm_apply_apply _)
           right_inv := fun x => Subtype.ext (E0.apply_symm_apply _)
           map_mul' := fun x y => Subtype.ext (map_mul E0 _ _)
           map_add' := fun x y => Subtype.ext (map_add E0 _ _) }, fun a => Subtype.ext (hE a)⟩

set_option maxHeartbeats 800000 in
theorem normalisedFamilyProperties_e (C : Cx D c H) (he : ∀ t, e (Z.π t) = Z'.π t)
    (ha : ∀ a, e (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A a) = algebraMap (WeightDiamondIwasawaAlgebra D c) Z'.A a) (h : NormalisedFamilyProperties C Z) : NormalisedFamilyProperties C Z' := by
  obtain ⟨⟨hN, 𝔪, hm, huniq, hcomp, hres⟩, hbij⟩ := h
  obtain ⟨E, hE⟩ := exists_iso_closure Z Z' e
  haveI := hN
  haveI := hm
  haveI := hcomp
  have hS : ∀ a, E (algebraMap (WeightDiamondIwasawaAlgebra D c) _ a) = algebraMap (WeightDiamondIwasawaAlgebra D c) _ a := fun a => by
    rw [IsScalarTower.algebraMap_apply (WeightDiamondIwasawaAlgebra D c) Z.A (integralClosure Z.A (FractionRing Z.A)), hE, ha]
    rfl
  refine ⟨⟨isNoetherianRing_of_ringEquiv _ E, 𝔪.map E.toRingHom, Ideal.map_isMaximal_of_equiv E, fun M hM => ?_, ?_,
    fun b => ?_⟩, ?_⟩
  · have h1 := huniq (M.comap E.toRingHom) (Ideal.comap_isMaximal_of_surjective _ E.surjective)
    rw [← h1]; exact (Ideal.map_comap_of_surjective E.toRingHom E.surjective M).symm
  · exact adic_of_equiv E hcomp
  · obtain ⟨o, ho⟩ := hres (E.symm b)
    refine ⟨o, ?_⟩
    have := Ideal.mem_map_of_mem E.toRingHom ho
    rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_sub, E.apply_symm_apply, hS] at this
  · intro J hJ b hb
    have hb' : e.symm b ∈ J.comap e.toRingHom := by
      show e (e.symm b) ∈ J
      rw [e.apply_symm_apply]; exact hb
    have := hbij (J.comap e.toRingHom) (fun L _ y => ?_) _ hb'
    · exact away_of_equiv e E hE b this
    · have hc : (y.comp e.symm.toRingHom).comp Z'.π = y.comp Z.π := RingHom.ext fun t => congrArg y (symm_e Z Z' e he t)
      rw [← hc, hJ L]
      constructor
      · rintro ⟨a, haJ, hy⟩
        exact ⟨e.symm a, by show e (e.symm a) ∈ J; rw [e.apply_symm_apply]; exact haJ, hy⟩
      · rintro ⟨a, haJ, hy⟩
        exact ⟨e a, haJ, by simpa using hy⟩

end ArtinGaloisProofs.AnchorFamilyExistence
