import Gln.ArtinConjecture.GaloisFields.Families.BasePointBaseChange.HeckePolynomials
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
noncomputable section
namespace ArtinGaloisProofs.OldPointHeckePolynomials
open ArtinGalois.Fam ArtinGalois.ReciprocityTheoremAssembly
open DworkFamily.St (Fld Ql)

variable [CanP] {B : Base}

theorem evSr_x0 (hS : WeightRingProperties) {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) :
    EvSr 𝓕.χ0 (𝓕.x0.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)) := by
  obtain ⟨-, ⟨l, lsurj, hls⟩, hev, -⟩ := hS B D c
  obtain ⟨g, hg, -⟩ := (hev 𝓕.χ0).1
  have e : 𝓕.x0.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A) = g := by
    refine RingHom.ext fun z => ?_
    obtain ⟨s, rfl⟩ := lsurj z
    have hs : IsLimS D c s (l s) := (hls s (l s)).2 rfl
    show 𝓕.x0 (algebraMap _ _ (l s)) = g (l s)
    rw [← 𝓕.compat s _ hs]
    exact ArtinGaloisProofs.AnchorFamilyExistence.limit_levelwiseAlgebraMap hS 𝓕.anc.2.2.1 𝓕.hx0.1.2 hg hs
  rw [e]
  exact hg

theorem main {D D' : Datum B} {c : Coef B} {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} {𝔊 : Loci D c}
    {𝔊' : Loci D' c} (fi : FIn) (L : DatumLiesOver D D') (𝓕 : FamilyThroughAnchor 𝔊 φ) (𝓕' : FamilyThroughAnchor 𝔊' φ') (t₀ t : 𝓕'.TT →+* 𝓕.TT)
    (ht₀ : IsFamilyBaseChangeMap 𝓕' 𝓕 L t₀) (hts : ∀ s, t (algebraMap (WeightDiamondIwasawaAlgebra D' c) _ s) = t₀ (algebraMap _ _ s))
    (Z : Set (RamanujanSelberg.Pl D.K)) (hZ : Z.Finite)
    (hH : ∀ w' w, w ∉ Z → PlaceLiesAbove w' w → (𝓕'.FamilyHeckePolynomial fun _ => w').map t = (𝓕'.FamilyHeckePolynomial fun _ => w').map t₀)
    (x : 𝓕.TT →+* Ql B.p) (hx : 𝓕.LiesOverAnchor x) : 𝓕'.LiesOverAnchor (x.comp t) := by
  obtain ⟨H, C, rfl, h0, -⟩ := fi.up.spec B D' c 𝔊' 𝓕'.ok.1 𝓕'.can
  obtain ⟨h21, -, -, hOH, -⟩ := (fi.familyThroughAnchorTheorems₂ B D' c H C 𝓕'.can h0).2 φ' 𝓕'
  have hsph' : ArtinGalois.Aut.Sph φ' := ArtinGaloisProofs.F8F_rec.sph_of_form 𝓕'.hx0.1.1.1
  have hc' : RamanujanSelberg.IsCuspForm φ' := 𝓕'.hx0.1.1.1.1
  set y : 𝓕'.A →+* Ql B.p := (x.comp t).comp (algebraMap 𝓕'.A 𝓕'.TT) with hy
  have hy0 : (x.comp t₀).comp (algebraMap 𝓕'.A 𝓕'.TT) = 𝓕'.x0 := ht₀.2.2.1 x hx
  have hyS : y.comp (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.A) = 𝓕'.x0.comp (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.A) := by
    rw [← hy0]
    refine RingHom.ext fun s => ?_
    exact congrArg x (hts s)
  have hev : EvSr 𝓕'.χ0 (y.comp (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.A)) := hyS ▸ evSr_x0 fi.weightRingProperties₂ 𝓕'
  have hK : D.K ≤ D'.K := ArtinGaloisProofs.F8T_form.reach_le L.reach
  have hsys : ∀ᶠ w in cofinite, 𝓕'.toCmp.sys y w = 𝓕'.toCmp.sys 𝓕'.x0 w := by
    filter_upwards [fin_over (K' := D'.K) Z hZ] with w hw
    have hu : AutomorphicTensorProduct.und hK w ∉ Z := fun hz => hw _ hz (ArtinGaloisProofs.F8T_form.place_liesOver_placeBelow hK w)
    have e := congrArg (Polynomial.map x) (hH w _ hu (ArtinGaloisProofs.F8T_form.place_liesOver_placeBelow hK w))
    rw [← hy0]
    simp only [FamilyThroughAnchor.FamilyHeckePolynomial, FamilyThroughAnchor.πT, Polynomial.map_map] at e
    simp only [Cmp.sys, Cmp.H, Polynomial.map_map]
    rw [hy]
    simpa only [RingHom.comp_assoc] using e
  have hsx0 : ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w φ' a → 𝓕'.toCmp.sys 𝓕'.x0 w = hp B a := by
    filter_upwards [off_ae (D := D')] with w hw a ha
    rw [Cmp.sys, Cmp.H, Polynomial.map_map]
    exact map_HW_const_eq_satake_poly fi.coefficientRingProperties₂ 𝓕'.hx0.1.2 hw ⟨φ', ArtinGaloisProofs.FamilyInductionBase.self_mem_space_of_spherical hc' hsph', hc'.ne, ha⟩
  have hNA : NonAbS D'.N (𝓕'.toCmp.sys y) := by
    obtain ⟨Hs, hSys, hNAS⟩ := 𝓕'.anc.2.2.2.2.1
    refine nonAbS_congr hNAS ?_
    filter_upwards [hsys, hsx0, hSys] with w h1 h2 h3
    obtain ⟨a, ha, h4⟩ := h3
    rw [h1, h2 a ha, h4]
  obtain ⟨-, ⟨φ'', -, hsph'', hold''⟩, -⟩ := (fi.up.f22 B D' c H C h0 𝓕'.ok.1 𝓕'.ok.2 𝓕'.χ0 φ' 𝓕'.anc hsph' hOH
    𝓕'.toCmp h21).1 𝓕'.χ0 y 𝓕'.anc.2.2.1 𝓕'.anc.2.2.2.1 hev hNA
  have hc'' : RamanujanSelberg.IsCuspForm φ'' := hold''.1.1.1
  have hsy : ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w φ'' a → 𝓕'.toCmp.sys y w = hp B a := by
    filter_upwards [off_ae (D := D')] with w hw a ha
    rw [Cmp.sys, Cmp.H, Polynomial.map_map]
    exact map_HW_const_eq_satake_poly fi.coefficientRingProperties₂ hold''.2 hw ⟨φ'', ArtinGaloisProofs.FamilyInductionBase.self_mem_space_of_spherical hc'' hsph'', hc''.ne, ha⟩
  have h1 : ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w φ' a → RamanujanSelberg.Sat w φ'' a := by
    filter_upwards [hsys, hsx0, hsy, hsph''] with w e hxw hyw hb a ha
    obtain ⟨b, hb⟩ := hb
    have hab := hp_inj w ha.1 hb.1 ((hxw a ha).symm.trans (e.symm.trans (hyw b hb)))
    rw [hab]
    exact hb
  have h2 : ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w φ'' a → RamanujanSelberg.Sat w φ' a := by
    filter_upwards [hsys, hsx0, hsy, hsph'] with w e hxw hyw hb a ha
    obtain ⟨b, hb⟩ := hb
    have hab := hp_inj w ha.1 hb.1 ((hyw a ha).symm.trans (e.trans (hxw b hb)))
    rw [hab]
    exact hb
  have hsp : ArtinGalois.Aut.SatakeSpan φ'' = ArtinGalois.Aut.SatakeSpan φ' :=
    le_antisymm (ArtinGaloisProofs.f7_71.sp_le_of_eventually_satake hsph' h1) (ArtinGaloisProofs.f7_71.sp_le_of_eventually_satake hsph'' h2)
  have hold' : IsOldFormLimitPoint 𝓕'.χ0 (y.comp 𝓕'.π) φ' := ArtinGaloisProofs.FamilyInductionBase.isConstantSequenceLimitPoint_of_sp_eq hc' hsph'' hsp hold''
  have e := ArtinGaloisProofs.FamilyInductionBase.isOldFormLimitPoint_unique fi.weightRingProperties₂ hold' 𝓕'.hx0.1
  show y = 𝓕'.x0
  refine RingHom.ext fun a => ?_
  obtain ⟨b, rfl⟩ := 𝓕'.surj a
  exact RingHom.congr_fun e b

end ArtinGaloisProofs.OldPointHeckePolynomials
