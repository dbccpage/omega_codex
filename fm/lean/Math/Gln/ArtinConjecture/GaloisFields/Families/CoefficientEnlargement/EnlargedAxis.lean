import Gln.ArtinConjecture.GaloisFields.Families.CoefficientEnlargement.UnramifiedAgreement
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientEnlargement.ConstantCoefficient
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientEnlargement.AxisPoints
import Gln.ArtinConjecture.GaloisFields.Families.HeckeRingBaseChange.CoordinatesAndPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_l4
open ArtinGalois.Fam (Base Datum Coef F0 Loci FamilyThroughAnchor Axis CanP WeightGroup Oof atv Seed)
open ArtinGalois.ReciprocityTheoremAssembly
open DworkFamily.St (Ql)

variable [CanP] {B : Base} {Δ : FamilySystemData B} {D₀ : Datum B} {𝓦 : FamilySystem B.p}

theorem ax_comp_enl_eq_map_comp_ax (hF : FIn) (hco : K_coord) (hW : IsPadicFamilySystem Δ D₀ 𝓦) (het : FamilySystemLaws.et 𝓦) (i : 𝓦.I) (k k' : 𝓦.Kf)
    (h : (𝓦.cf k).O ≤ (𝓦.cf k').O) :
    ((𝓦.ax i k').ax).comp (𝓦.enl i h) = (MvPowerSeries.map (Subring.inclusion h)).comp (𝓦.ax i k).ax := by
  have hOk := hW.hk k
  have hyp231 := hW.hk k'
  have hc : (hW.c k).Ep ≤ (hW.c k').Ep := coefficientField_le_of_integers_le (by rw [← hOk, ← hyp231]; exact h)
  obtain ⟨hd, eI, hco1, hax, -⟩ := hW.ax i k
  obtain ⟨hd', eI', hco1', hax', -⟩ := hW.ax i k'
  have hb : ∀ hd0 : (𝓦.D i).d = (hW.A i).dW, (fun y : PadicIntPower B.p (𝓦.D i).d =>
      (Multiplicative.ofAdd fun j => y.toAdd (Fin.cast hd0.symm j) : (hW.A i).Wax)) = ⇑(padicIntPiCastEquiv B.p hd0) :=
    fun hd0 => funext fun y => (padicIntPiCastEquiv_apply B.p hd0 y).symm
  rw [hb hd] at hco1
  rw [hb hd'] at hco1'
  have mcA : ∀ s, eI' (MvPowerSeries.map (Subring.inclusion h) s) =
      Iwasawa.mapCoeff _ (ArtinGalois.Fam.Coef.inc hc) (eI s) :=
    ArtinGalois.ReciprocityTheoremAssembly.m_coord_holds hF B (hW.c k) (hW.c k') (𝓦.cf k) (𝓦.cf k') hc h (hW.A i).Wax (𝓦.D i).d (padicIntPiCastEquiv B.p hd)
      eI eI' hOk hyp231 hco1 hco1'
  have mcS : ∀ s, hW.e i k' (MvPowerSeries.map (Subring.inclusion h) s) =
      Iwasawa.mapCoeff _ (ArtinGalois.Fam.Coef.inc hc) (hW.e i k s) :=
    ArtinGalois.ReciprocityTheoremAssembly.m_coord_holds hF B (hW.c k) (hW.c k') (𝓦.cf k) (𝓦.cf k') hc h _ (𝓦.m i) (hW.bas i).b (hW.e i k) (hW.e i k')
      hOk hyp231 (hW.he i k) (hW.he i k')
  have hj : (hW.a i k).j = (hW.a i k').j := j_eq (hW.A i) hF.ins.llc.2.2.1 (hW.a i k).hj (hW.a i k').hj
  let x : WeightAlgebra (𝓦.cf k') (𝓦.D i).d →+* Ql B.p := (e1 (hW.c k') (hW.A i)).comp eI'.toRingHom
  have obj66 : ∀ z, e1 (hW.c k') (hW.A i) (Iwasawa.mapCoeff _ (ArtinGalois.Fam.Coef.inc hc) z) = e1 (hW.c k) (hW.A i) z := by
    intro z
    simp only [e1, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Iwasawa.aug_mapCoeff]
    rfl
  have xg : ∀ b, x ((MvPowerSeries.map (Subring.inclusion h)) ((𝓦.ax i k).ax b)) =
      e1 (hW.c k) (hW.A i) ((hW.a i k).α ((hW.l₀ i k).eT b)) := by
    intro b
    show e1 _ _ (eI' _) = _
    rw [mcA, obj66, hax]
  have hs : ∀ k0, Seed (hW.A i) (hW.c k0) (hW.φ i) := fun k0 => hW.seed i (hW.c k0) (hW.big k0)
  have A0 := at0 hF (hW.𝓕 i k) (hs k) (hW.a i k)
  have A0' := at0 hF (hW.𝓕 i k') (hs k') (hW.a i k')
  have hpull := (hW.enl i k k' h).2.2 _ A0'.1
  have heq := A0.2 _ hpull
  have hx : ∀ b, x ((𝓦.ax i k').ax (𝓦.enl i h b)) = x ((MvPowerSeries.map (Subring.inclusion h)) ((𝓦.ax i k).ax b)) := by
    intro b
    rw [xg]
    have := RingHom.congr_fun heq ((hW.l₀ i k).eT b)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at this
    rw [← this]
    show e1 _ _ (eI' _) = _
    rw [hax']
  obtain ⟨⟨θ, hθ, -⟩, -⟩ := ((hco hF B).2.2.1 (hW.c k) (𝓦.cf k) hOk (hW.A i).Wax (𝓦.D i).d (padicIntPiCastEquiv B.p hd))
  have hcc : (e1 (hW.c k) (hW.A i)).comp eI.toRingHom =
      ((𝓦.cf k).O.subtype).comp MvPowerSeries.constantCoeff := by
    refine hom_eq_of_X _ _ (fun o => ?_) (fun j => ?_) (fun j => ?_)
    · have ho : o.1 ∈ Oof B (hW.c k).Ep := hOk ▸ o.2
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [hco1.1 o ⟨o.1, ho⟩ rfl]
      simp [e1]
    · have h1 : (MvPowerSeries.X j : WeightAlgebra (𝓦.cf k) (𝓦.D i).d) = (θ (Multiplicative.ofAdd (Pi.single j 1)) : WeightAlgebra _ _) - 1 := by
        rw [hθ.1 j]; ring
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [h1, map_sub, map_one, hco1.2 θ hθ, map_sub, map_one]
      simp [e1]
    · simp
  have hQ : ∀ b, b ∉ (𝓦.ax i k).seed → x ((𝓦.ax i k').ax (𝓦.enl i h b)) ≠ 0 := by
    intro b hb
    rw [hx, xg, ← hax]
    have := RingHom.congr_fun hcc ((𝓦.ax i k).ax b)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at this
    rw [this]
    intro h0
    apply hb
    show _ ∈ RingHom.ker _
    rw [RingHom.mem_ker, RingHom.comp_apply]
    exact Subtype.ext h0
  have hS : ∀ s, (𝓦.ax i k').ax (𝓦.enl i h (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i)) _ s)) =
      MvPowerSeries.map (Subring.inclusion h) ((𝓦.ax i k).ax (algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i)) _ s)) := by
    intro s
    apply eI'.injective
    have L : eI' ((𝓦.ax i k').ax (𝓦.enl i h (algebraMap _ _ s))) = ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _)
        ((hW.a i k').j.comp (MonoidHom.fst _ _)) ((hW.a i k').hj.1.comp continuous_fst)
        (Iwasawa.mapCoeff _ (ArtinGalois.Fam.Coef.inc hc) (hW.e i k s)) :=
      (congrArg (fun t => eI' ((𝓦.ax i k').ax t)) ((hW.enl i k k' h).1 s)).trans ((hax' _).trans
        ((congrArg (hW.a i k').α ((hW.l₀ i k').alg _)).trans
        ((congrArg (fun z => (hW.a i k').α (algebraMap _ _ z)) (mcS s)).trans ((hW.a i k').αS _))))
    have R : eI' (MvPowerSeries.map (Subring.inclusion h) ((𝓦.ax i k).ax (algebraMap _ _ s))) =
        Iwasawa.mapCoeff _ (ArtinGalois.Fam.Coef.inc hc) (ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _)
        ((hW.a i k).j.comp (MonoidHom.fst _ _)) ((hW.a i k).hj.1.comp continuous_fst) (hW.e i k s)) := by
      rw [mcA, hax, (hW.l₀ i k).alg, (hW.a i k).αS]
    refine L.trans (Eq.trans ?_ R.symm)
    exact (congrArg (fun F => F (Iwasawa.mapCoeff _ (ArtinGalois.Fam.Coef.inc hc) (hW.e i k s)))
      (iwasawaAlgebraMap_congr _ _ (congrArg (fun j => j.comp (MonoidHom.fst _ _)) hj.symm))).trans (iwasawaAlgebraMap_mapCoeff _ _ _ _)
  haveI : Algebra.FormallyUnramified (WeightAlgebra (𝓦.cf k) (𝓦.m i)) (Localization.AtPrime (𝓦.ax i k).seed) := by
    have := het i k; infer_instance
  exact agree_at (𝓦.ax i k).seed _ _ hS x hx hQ

end ArtinGaloisProofs.rk_l4
