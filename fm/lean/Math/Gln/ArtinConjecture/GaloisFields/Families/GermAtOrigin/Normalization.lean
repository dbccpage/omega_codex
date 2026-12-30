import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.EtaleLifting
import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.BaseMap
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F9_germ
open ArtinGalois.Fam ArtinSoluble ArtinSoluble.Iwasawa
open DworkFamily.St (Fld Qb Zb Ql)

set_option maxHeartbeats 800000
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝔊 : Loci D c} (𝓕 : FamilyThroughAnchor 𝔊 φ0)

theorem isPt_base (hS : WeightRingProperties) {Z : Cmp D c} {χ : Arith D} {x : Z.A →+* Ql B.p} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (h : Z.IsPt χ x φ) (ho : χ.IsOrigin) (z : WeightDiamondIwasawaAlgebra D c) :
    x (algebraMap _ Z.A z) = ((aug c.O _ z : c.O) : Ql B.p) := by
  obtain ⟨f, hf, hl⟩ := h.1.2
  obtain ⟨l, hlsur, hli⟩ := (hS B D c).2.1
  obtain ⟨s, rfl⟩ := hlsur z
  have hs : IsLimS D c s (l s) := (hli s (l s)).2 rfl
  rw [← Z.compat s _ hs]
  refine lim_base hS (χ := χ) ?_ ?_ hl (aug_evSr χ ho) hs
  · rw [ho.1]; exact IsOfFinOrder.one
  · filter_upwards [hf] with n hn using ⟨hn.1.2.1, hn.2.1⟩

def toCoeffField {A : Type} [CommRing A] (x : A →+* Ql B.p) (h : ∀ a, x a ∈ Oof B c.Ep) : A →+* c.Ep :=
  x.codRestrict c.Ep fun a => (h a).1

structure Data : Prop where
  hO : CoefficientRingProperties
  hS : WeightRingProperties
  inv : ∃ a : 𝓕.A, 𝓕.x0 a ≠ 0 ∧ Algebra.Etale (WeightDiamondIwasawaAlgebra D c) (Localization.Away a) ∧
    Function.Bijective (Localization.awayMap (algebraMap 𝓕.A (integralClosure 𝓕.A (FractionRing 𝓕.A))) a)
  uniq : ∃! x : 𝓕.TT →+* Ql B.p, 𝓕.LiesOverAnchor x

theorem data_of (hU : Up) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hF : FamilyThroughAnchorTheorems) : Data 𝓕 := by
  obtain ⟨H, C, hC, h0, -⟩ := hU.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  subst hC
  obtain ⟨h21, hfk, -, -, hg, -, -, -, hu, -⟩ := (hF B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨-, -, -, -, x0, -, ⟨J, -, -, hJ, het⟩, -⟩ := h21
  obtain ⟨a, ha, hax⟩ := (hJ _ 𝓕.x0).1 hg
  exact ⟨hO, hS, ⟨a, hax, het a ha, hfk.2 J hJ a ha⟩, hu (Ql B.p) 𝓕.x0 hg⟩

variable {𝓕}

theorem existsUnique_toGerm₂ (h : Data 𝓕) (ho : 𝓕.χ0.IsOrigin) : ∃! g : 𝓕.A →+* Germ D c, ToGerm 𝓕.x0 g := by
  haveI := coefficientRing_padicComplete h.hO c
  haveI := zW h.hS D c
  obtain ⟨a, hax, het, -⟩ := h.inv
  haveI := het
  have hx : ∀ s, toCoeffField 𝓕.x0 𝓕.hx0.2 (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A s) = MvPowerSeries.constantCoeff (sig D c s) := fun s =>
    Subtype.ext ((isPt_base h.hS 𝓕.hx0 ho s).trans (sig_cc s).symm)
  obtain ⟨g, ⟨hg1, hg2⟩, hgu⟩ := lift a (sig D c) (toCoeffField 𝓕.x0 𝓕.hx0.2) hx (fun h0 => hax (congrArg Subtype.val h0))
  refine ⟨g, toGerm_of hg1 fun t => congrArg Subtype.val (hg2 t), fun g' hg' => hgu g' ⟨toGerm_sig hg', fun t => ?_⟩⟩
  exact Subtype.ext (hg'.2.2.2 t)

theorem existsUnique_toGerm (h : Data 𝓕) (ho : 𝓕.χ0.IsOrigin) {x : 𝓕.TT →+* Ql B.p} (hx : 𝓕.LiesOverAnchor x) :
    ∃! g : 𝓕.TT →+* Germ D c, ToGerm x g := by
  haveI := coefficientRing_padicComplete h.hO c
  haveI := zW h.hS D c
  obtain ⟨g, hg, hgu⟩ := existsUnique_toGerm₂ h ho
  obtain ⟨a, hax, -, hbij⟩ := h.inv
  have hga : IsUnit (g a) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    refine (Ne.isUnit fun h0 => hax ?_)
    rw [← hg.2.2.2 a, h0]
    rfl
  let ι : 𝓕.A →+* 𝓕.TT := algebraMap 𝓕.A 𝓕.TT
  let am : Localization.Away a →+* Localization.Away (ι a) := Localization.awayMap ι a
  let E : Localization.Away a ≃+* Localization.Away (ι a) := RingEquiv.ofBijective am hbij
  have hmap : ∀ b, am (algebraMap 𝓕.A _ b) = algebraMap 𝓕.TT _ (ι b) := fun b => by
    unfold am Localization.awayMap IsLocalization.Away.map
    exact IsLocalization.map_eq _ b
  let G : 𝓕.TT →+* Germ D c := ((IsLocalization.Away.lift (S := Localization.Away a) a hga).comp E.symm.toRingHom).comp
    (algebraMap 𝓕.TT (Localization.Away (ι a)))
  have hG : G.comp ι = g := by
    refine RingHom.ext fun b => ?_
    show IsLocalization.Away.lift a hga (E.symm (algebraMap 𝓕.TT _ (ι b))) = g b
    have hE : E (algebraMap 𝓕.A _ b) = algebraMap 𝓕.TT _ (ι b) := hmap b
    rw [← hE, RingEquiv.symm_apply_apply, IsLocalization.Away.lift_eq]
  have hc : ∀ t, ((MvPowerSeries.constantCoeff (G t) : c.Ep) : Ql B.p) = x t := by
    have := h.uniq.unique (y₁ := c.Ep.subtype.comp ((MvPowerSeries.constantCoeff).comp G)) (RingHom.ext fun b => ?_) hx
    · exact fun t => RingHom.congr_fun this t
    · show ((MvPowerSeries.constantCoeff (G (ι b)) : c.Ep) : Ql B.p) = 𝓕.x0 b
      rw [← RingHom.comp_apply G ι, hG, hg.2.2.2]
  refine ⟨G, toGerm_of (RingHom.ext fun s => ?_) hc, fun g' hg' => ?_⟩
  · show G (ι (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A s)) = _
    rw [← RingHom.comp_apply G ι, hG]
    exact RingHom.congr_fun (toGerm_sig hg) s
  · have h1 : g'.comp ι = g := hgu _ (toGerm_of (RingHom.ext fun s => RingHom.congr_fun (toGerm_sig hg') s) fun t =>
      (hg'.2.2.2 (ι t)).trans (RingHom.congr_fun hx t))
    ext1 t
    obtain ⟨y, hy⟩ := hbij.2 (algebraMap 𝓕.TT (Localization.Away (ι a)) t)
    obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers a) y
    have hs' := congrArg am hs
    rw [map_mul, show am y = algebraMap 𝓕.TT _ t from hy, hmap, hmap, ← map_mul] at hs'
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (ι a)) _).1 hs'
    simp only at hk
    have e1 := congrArg g' hk
    have e2 := congrArg G hk
    simp only [map_mul, map_pow] at e1 e2
    rw [show g' (ι b) = g b from RingHom.congr_fun h1 b, show g' (ι a) = g a from RingHom.congr_fun h1 a,
      show g' (ι s) = g s from RingHom.congr_fun h1 s] at e1
    rw [show G (ι b) = g b from RingHom.congr_fun hG b, show G (ι a) = g a from RingHom.congr_fun hG a,
      show G (ι s) = g s from RingHom.congr_fun hG s, ← e1] at e2
    obtain ⟨m, hm⟩ := s.2
    have hu : IsUnit (g s) := by rw [← hm, map_pow]; exact hga.pow m
    exact ((hu.mul_left_inj).1 ((hga.pow k).mul_right_inj.1 e2)).symm

end ArtinGaloisProofs.F9_germ
