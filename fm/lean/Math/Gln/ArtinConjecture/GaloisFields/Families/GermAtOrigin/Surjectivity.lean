import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.LimitTransfer
import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.Normalization
import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.FiniteOrderPoints
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F9_germ
open ArtinGalois.Fam ArtinSoluble ArtinSoluble.Iwasawa
open DworkFamily.St (Fld Qb Zb Ql)

set_option maxHeartbeats 800000
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}

theorem sph_anchor {χ : Arith D} (h : Anchor χ φ0) : ArtinGalois.Aut.Sph φ0 := by
  obtain ⟨H, hH, -⟩ := h.2.2.2.2.1
  exact hH.mono fun w hw => hw.imp fun a ha => ha.1

omit [CanP] in
theorem germMap_comp_datumChange [PComplete B.p c.O] (e : DatumChange D) [IsFiniteZpModule B.p (WeightGroup (d2 D e))] :
    ((sig D c).comp (iR e c) : WeightDiamondIwasawaAlgebra (d2 D e) c →+* Germ D c) = sig (d2 D e) c := by
  refine sig_unique (D := d2 D e) (c := c) _ (fun o => ?_) (fun w => ?_) (fun i => ?_)
  · rw [RingHom.comp_apply, iR_algebraMap]
    exact sig_alg o
  · rw [RingHom.comp_apply, iR_of_eq_of_one_snd]
    exact sig_w 1
  · rw [RingHom.comp_apply, iR_of_eq_of_one_snd]
    exact sig_d (D := D) (c := c) i

theorem germ_d2 (hU : Up) (hI : AutomorphicInputs) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hd : FinOrderCharsZariskiDense) (hF : FamilyThroughAnchorTheorems) (hR : ApiRec)
    {𝔊 : Loci D c} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (ho : 𝓕.χ0.IsOrigin) {g : 𝓕.A →+* Germ D c} (hg : ToGerm 𝓕.x0 g) (e : DatumChange D)
    {𝔊2 : Loci (d2 D e) c} (𝓕2 : FamilyThroughAnchor 𝔊2 φ0) (ho2 : 𝓕2.χ0.IsOrigin) {g2 : 𝓕2.A →+* Germ (d2 D e) c}
    (hg2 : ToGerm 𝓕2.x0 g2) (w : ℕ → RamanujanSelberg.Pl D.K) :
    ((𝓕.H w).map g : Polynomial (Germ D c)) = (𝓕2.H w).map g2 := by
  haveI := coefficientRing_padicComplete hO c
  haveI := zW hS D c
  haveI := zW hS (d2 D e) c
  have hD2 := data_of 𝓕2 hU hO hS hF
  obtain ⟨H, C, hC, hH0, -⟩ := hU.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  subst hC
  obtain ⟨h21, -, -, -, hgood, -⟩ := (hF B D c H C 𝓕.can hH0).2 φ0 𝓕
  obtain ⟨-, -, -, -, xa, -, ⟨J, -, -, hJ, -⟩, -, hAp, hd4⟩ := h21
  obtain ⟨a, ha, hax⟩ := (hJ _ 𝓕.x0).1 hgood
  let π' : 𝓕.A →+* g.range := g.rangeRestrict
  let φ : bT (d2 D e) c →+* g.range := π'.comp (𝓕.π.comp (iBT e c))
  let σ : WeightDiamondIwasawaAlgebra (d2 D e) c →+* g.range := π'.comp ((algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A).comp (iR e c))
  have hsig := toGerm_sig hg
  have hcompat : ∀ s x, IsLimS (d2 D e) c s x → φ (levelwiseAlgebraMap (d2 D e) c s) = σ x := fun s x hs => by
    show π' (𝓕.π (iBT e c (levelwiseAlgebraMap (d2 D e) c s))) = π' (algebraMap _ _ (iR e c x))
    rw [heckeProductMap_levelwiseAlgebraMap, 𝓕.compat _ _ (isLimS_map_iR e c hs)]
  have hga : g a ≠ 0 := fun h0 => hax (by rw [← hg.2.2.2 a, h0]; rfl)
  have hdens : ∀ r : g.range, r ≠ 0 → ∃ (L : Type) (_ : Field L) (y : g.range →+* L), y r ≠ 0 ∧ 𝔊2.occ L (y.comp φ) := by
    intro r hr
    let ps : WeightDiamondIwasawaAlgebra D c →+* Iwasawa c.O (Dg D) := (push c.O (ContinuousMonoidHom.snd (WeightGroup D) (Dg D))).toRingHom
    let ι : Iwasawa c.O (Dg D) →+* g.range :=
      π'.comp ((algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A).comp (push c.O (ContinuousMonoidHom.inr (WeightGroup D) (Dg D))).toRingHom)
    letI : Algebra (Iwasawa c.O (Dg D)) g.range := ι.toAlgebra
    have hι : ∀ z, (ι z : Germ D c) = iwasawaToGerm D c z := fun z => by
      refine (RingHom.congr_fun hsig _).trans ?_
      show iwasawaToGerm D c (push c.O _ (push c.O _ z)) = _
      rw [push_push]
      exact congrArg _ (push_id (A := c.O) (G := Dg D) z)
    have hps : ∀ z, ι (ps z) = π' (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A z) := fun z =>
      Subtype.ext ((hι _).trans (RingHom.congr_fun hsig z).symm)
    haveI : Algebra.IsIntegral (Iwasawa c.O (Dg D)) g.range := ⟨fun y => by
      obtain ⟨b, rfl⟩ := g.rangeRestrict_surjective y
      haveI := 𝓕.fin
      obtain ⟨P, hP, hP0⟩ := Algebra.IsIntegral.isIntegral (R := WeightDiamondIwasawaAlgebra D c) b
      refine ⟨P.map ps, hP.map _, ?_⟩
      rw [Polynomial.eval₂_map, show (algebraMap (Iwasawa c.O (Dg D)) g.range).comp ps = π'.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A) from
        RingHom.ext hps, ← Polynomial.hom_eval₂, hP0, map_zero]⟩
    have hr' : r * π' a ≠ 0 := mul_ne_zero hr fun h0 => hga (congrArg Subtype.val h0)
    have hne : (Ideal.span {r * π' a}).comap ι ≠ ⊥ :=
      Ideal.comap_ne_bot_of_integral_mem (R := Iwasawa c.O (Dg D)) hr' (Ideal.mem_span_singleton_self _)
        (Algebra.IsIntegral.isIntegral _)
    obtain ⟨h, hh, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hh)
    obtain ⟨χ, ev, hμ, hev, hevs⟩ := char_pt hO hS hd hh0
    have hker : RingHom.ker (algebraMap (Iwasawa c.O (Dg D)) g.range) ≤ RingHom.ker ev := fun z hz => by
      have h1 : iwasawaToGerm D c z = 0 := (hι z).symm.trans (congrArg Subtype.val (RingHom.mem_ker.1 hz))
      rw [RingHom.mem_ker, iwasawaToGerm_injective (h1.trans (map_zero _).symm), map_zero]
    obtain ⟨y, hy⟩ := extend (R := g.range) ev hker
    have hyh : y (ι h) ≠ 0 := by
      rw [show y (ι h) = ev h from RingHom.congr_fun hy h]
      exact hev
    rw [← hq, map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hyh
    let x : 𝓕.A →+* Ql B.p := y.comp π'
    have hxb : x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A) = ev.comp ps := RingHom.ext fun z => by
      show y (π' (algebraMap _ _ z)) = _
      rw [← hps]
      exact RingHom.congr_fun hy _
    have hμf : IsOfFinOrder χ.μ := by rw [hμ]; exact IsOfFinOrder.one
    have hCls : 𝓕.toCmp.Cls C χ x := ⟨(hJ _ x).2 ⟨a, ha, hyh.2.2⟩, hμf, by rw [hxb]; exact hevs⟩
    obtain ⟨Fs, hFs⟩ := (hAp χ x hCls).1
    obtain ⟨χ2, hμ2, hδ2, -⟩ := (hS B (d2 D e) c).2.2.2.1 1 χ.δ IsOfFinOrder.one χ.fδ
    have hs : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ArtinGalois.Aut.Sph (Fs n) ∧ ∀ v, Toral v (Fs n) := by
      filter_upwards [hFs.2, hd4 χ x Fs hCls hFs] with n h1 h2 using ⟨h1.1, h2.2.2⟩
    refine ⟨Ql B.p, inferInstance, y, hyh.2.1, ?_⟩
    exact (hR B (d2 D e) c 𝔊2 φ0 𝓕2).1 χ2 _ Fs (by rw [hμ2]; exact IsOfFinOrder.one)
      (lim_d2 hI hS 𝓕.ok.1 hμ hμ2 hδ2 hs hFs.1)
  let y0 : g.range →+* Ql B.p := c.Ep.subtype.comp ((MvPowerSeries.constantCoeff).comp g.range.subtype)
  have hy0 : y0.comp φ = 𝓕2.x0.comp 𝓕2.π := by
    refine ArtinGaloisProofs.FamilyInductionBase.isOldFormLimitPoint_unique hS (φ := φ0) (χ := 𝓕2.χ0) ⟨𝓕2.hx0.1.1, ?_⟩ 𝓕2.hx0.1
    rw [show y0.comp φ = (𝓕.x0.comp 𝓕.π).comp (iBT e c) from RingHom.ext fun t => hg.2.2.2 _]
    exact lim_d2 hI hS 𝓕.ok.1 ho.1 ho2.1 (ho2.2.trans ho.2.symm)
      (Filter.Eventually.of_forall fun _ => ⟨sph_anchor 𝓕.anc, 𝓕.anc.2.2.2.2.2⟩) 𝓕.hx0.1.2
  obtain ⟨H2, C2, hC2, hH2, -⟩ := hU.spec B (d2 D e) c 𝔊2 𝓕2.ok.1 𝓕2.can
  subst hC2
  obtain ⟨-, -, -, -, hgood2, -⟩ := (hF B (d2 D e) c H2 C2 𝓕2.can hH2).2 φ0 𝓕2
  obtain ⟨⟨f, hf⟩, -⟩ := (hR B (d2 D e) c C2.loci φ0 𝓕2).2 g.range φ σ hcompat hdens
    ⟨Ql B.p, inferInstance, y0, by rw [hy0]; exact hgood2, by
      rw [hy0]; exact fun t ht => by rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.1 ht, map_zero]⟩
  let G : 𝓕2.A →+* Germ D c := g.range.subtype.comp f
  have hG : ToGerm (D := d2 D e) 𝓕2.x0 (G : 𝓕2.A →+* Germ (d2 D e) c) := by
    refine toGerm_of (D := d2 D e) ?_ fun t => ?_
    · refine RingHom.ext fun z => ?_
      obtain ⟨l, hlsur, hli⟩ := (hS B (d2 D e) c).2.1
      obtain ⟨s, rfl⟩ := hlsur z
      have hs : IsLimS (d2 D e) c s (l s) := (hli s (l s)).2 rfl
      show ((f (algebraMap (WeightDiamondIwasawaAlgebra (d2 D e) c) 𝓕2.A (l s)) : g.range) : Germ D c) = _
      rw [← 𝓕2.compat s _ hs, ← RingHom.comp_apply f 𝓕2.π, hf, hcompat s _ hs]
      exact (RingHom.congr_fun hsig _).trans (RingHom.congr_fun (germMap_comp_datumChange e) (l s))
    · obtain ⟨t, rfl⟩ := 𝓕2.surj t
      show y0 (f (𝓕2.π t)) = _
      rw [← RingHom.comp_apply f 𝓕2.π, hf]
      exact RingHom.congr_fun hy0 t
  have hGg : G = g2 := (existsUnique_toGerm₂ hD2 ho2).unique hG hg2
  rw [← hGg]
  unfold Cmp.H
  rw [← map_heckePolynomial_heckeProductMap (e := e) hO w, Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
  refine congrArg (fun q => Polynomial.map q (LimitHeckePolynomial₂ (d2 D e) c w)) ?_
  refine RingHom.ext fun t => ?_
  show g (𝓕.π (iBT e c t)) = g.range.subtype (f (𝓕2.π t))
  rw [← RingHom.comp_apply f 𝓕2.π, hf]
  rfl

end ArtinGaloisProofs.F9_germ
