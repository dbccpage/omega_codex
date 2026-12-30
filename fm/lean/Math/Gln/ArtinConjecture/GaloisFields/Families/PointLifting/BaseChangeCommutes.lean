import Gln.ArtinConjecture.GaloisFields.Families.LargeCoefficients.Statements
import Gln.ArtinConjecture.GaloisFields.Families.LargeCoefficients.FiniteSubfield
import Gln.ArtinConjecture.GaloisFields.Families.GroundFieldChange.BaseChangeUniqueness
import Gln.ArtinConjecture.GaloisFields.Families.HeckeRingBaseChange.CoordinatesAndPlaces
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AnchorLifting
open ArtinGalois.ReciprocityTheoremAssembly

theorem sm_mapCoeff {B : ArtinGalois.Fam.Base} {D D' : ArtinGalois.Fam.Datum B} (L : ArtinGalois.Fam.DatumLiesOver D D') {c c' : ArtinGalois.Fam.Coef B}
    (h : c.Ep ≤ c'.Ep) (s : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c) :
    L.sm c' (Iwasawa.mapCoeff _ (ArtinGalois.Fam.Coef.inc h) s) = Iwasawa.mapCoeff _ (ArtinGalois.Fam.Coef.inc h) (L.sm c s) := by
  simp only [ArtinGalois.Fam.DatumLiesOver.sm, ArtinGalois.Fam.iwasawaAlgebraMap, RingHom.comp_apply, Iwasawa.mapCoeff_id, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Iwasawa.push_mapCoeff]

variable [ArtinGalois.Fam.CanP]

theorem noeth (fi : FIn) {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {c : ArtinGalois.Fam.Coef B} {𝔊 : ArtinGalois.Fam.Loci D c}
    {φ : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ) : IsNoetherianRing 𝓕.TT := by
  obtain ⟨H, C, rfl, h0, -⟩ := fi.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  exact ((fi.familyThroughAnchorTheorems₂ B D c H C 𝓕.can h0).2 φ 𝓕).2.1.1.1

theorem rigid (fi : FIn) {B : ArtinGalois.Fam.Base} {D' : ArtinGalois.Fam.Datum B} {c : ArtinGalois.Fam.Coef B} {𝔊' : ArtinGalois.Fam.Loci D' c}
    {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} (𝓕' : ArtinGalois.Fam.FamilyThroughAnchor 𝔊' φ') {T : Type} [CommRing T] [IsDomain T] [IsNoetherianRing T]
    (t t₀ : 𝓕'.TT →+* T) (hts : ∀ s, t (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c) _ s) = t₀ (algebraMap _ _ s))
    (x : T →+* DworkFamily.St.Ql B.p) (hy : 𝓕'.LiesOverAnchor (x.comp t)) (hy₀ : 𝓕'.LiesOverAnchor (x.comp t₀)) : t = t₀ := by
  obtain ⟨H, C, rfl, h0, -⟩ := fi.up.spec B D' c 𝔊' 𝓕'.ok.1 𝓕'.can
  obtain ⟨hP, hK, -, -, hG, -⟩ := (fi.familyThroughAnchorTheorems₂ B D' c H C 𝓕'.can h0).2 φ' 𝓕'
  obtain ⟨-, -, -, -, -, -, ⟨J, -, -, hJ, het⟩, -⟩ := hP
  obtain ⟨a, haJ, ha⟩ := (hJ _ 𝓕'.x0).1 hG
  have hbij := hK.2 J hJ a haJ
  have := het a haJ
  have hxa : x (t (algebraMap 𝓕'.A 𝓕'.TT a)) ≠ 0 := by
    have := RingHom.congr_fun hy a
    simp only [RingHom.comp_apply] at this
    rw [this]; exact ha
  have hA' := ArtinGaloisProofs.FamilyBaseChangeExistence.agree (S := ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c) a (t.comp (algebraMap 𝓕'.A 𝓕'.TT))
    (t₀.comp (algebraMap 𝓕'.A 𝓕'.TT)) (fun s => hts s) x (fun b => by
      have := RingHom.congr_fun (hy.trans hy₀.symm) b
      simpa only [RingHom.comp_apply] using this) hxa
  exact ArtinGaloisProofs.FamilyBaseChangeExistence.agree_TT (algebraMap 𝓕'.A 𝓕'.TT) a hbij (fun h0 => hxa (by rw [h0, map_zero, map_zero])) t t₀
    (fun r => RingHom.congr_fun hA' r) (fun h0 => hxa (by rw [h0, map_zero]))

section world
variable {B : ArtinGalois.Fam.Base} {Δ : FamilySystemData B} {D₀ : ArtinGalois.Fam.Datum B} {𝓦 : FamilySystem B.p} (hW : IsPadicFamilySystem Δ D₀ 𝓦)

def eT (i : 𝓦.I) {k₀ k : 𝓦.Kf} (hk : (𝓦.cf k₀).O ≤ (𝓦.cf k).O) : (hW.𝓕 i k₀).TT →+* (hW.𝓕 i k).TT :=
  ((hW.l₀ i k).eT.toRingHom.comp (𝓦.enl i hk)).comp (hW.l₀ i k₀).eT.symm.toRingHom

theorem hc {k₀ k : 𝓦.Kf} (hk : (𝓦.cf k₀).O ≤ (𝓦.cf k).O) : (hW.c k₀).Ep ≤ (hW.c k).Ep :=
  ArtinGaloisProofs.LargeCoefficientRing.le_of_integerRing_le (by rw [← hW.hk, ← hW.hk]; exact hk)

set_option maxHeartbeats 800000 in
theorem eT_alg (fi : FIn) (i : 𝓦.I) {k₀ k : 𝓦.Kf} (hk : (𝓦.cf k₀).O ≤ (𝓦.cf k).O)
    (s : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k₀)) :
    eT hW i hk (algebraMap _ _ s) =
      algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k)) _ (Iwasawa.mapCoeff _ (ArtinGalois.Fam.Coef.inc (hc hW hk)) s) := by
  obtain ⟨u, rfl⟩ := (hW.e i k₀).surjective s
  have h1 : (hW.l₀ i k₀).eT.symm (algebraMap _ _ (hW.e i k₀ u)) = algebraMap _ _ u := by
    rw [RingEquiv.symm_apply_eq, (hW.l₀ i k₀).alg]
  have h2 := (hW.enl i k₀ k hk).1 u
  have h3 := (hW.l₀ i k).alg (MvPowerSeries.map (Subring.inclusion hk) u)
  have h4 := ArtinGalois.ReciprocityTheoremAssembly.m_coord_holds fi B (hW.c k₀) (hW.c k) (𝓦.cf k₀) (𝓦.cf k) (hc hW hk) hk _ (𝓦.m i) (hW.bas i).b
    (hW.e i k₀) (hW.e i k) (hW.hk k₀) (hW.hk k) (hW.he i k₀) (hW.he i k) u
  show (hW.l₀ i k).eT (𝓦.enl i hk ((hW.l₀ i k₀).eT.symm (algebraMap _ _ (hW.e i k₀ u)))) = _
  rw [h1, h2, h3, h4]

set_option maxHeartbeats 800000 in
theorem baseChange_comp_enlarge_comm (fi : FIn) {i' i : 𝓦.I} (h : 𝓦.le i' i) {k₀ k : 𝓦.Kf} (hk : (𝓦.cf k₀).O ≤ (𝓦.cf k).O) :
    (ArtinGaloisProofs.LargeCoefficientRing.bcT hW h k).comp (eT hW i' hk) = (eT hW i hk).comp (ArtinGaloisProofs.LargeCoefficientRing.bcT hW h k₀) := by
  have hs : ArtinGalois.Fam.Seed (hW.A i) (hW.c k) (hW.φ i) := hW.seed i (hW.c k) (hW.big k)
  have ho : (hW.𝓕 i k).χ0.IsOrigin :=
    (((fi.familyAxis B (hW.D i) (hW.A i) (hW.c k) (hW.φ i) hs).2 (hW.𝔊 i k) (hW.𝓕 i k).can).2 (hW.𝓕 i k)).1
  obtain ⟨x, hx, -⟩ := (fi.familyGermAtOrigin₂ B (hW.D i) (hW.c k) (hW.𝔊 i k) (hW.φ i) (hW.𝓕 i k) ho).2.1
  have := noeth fi (hW.𝓕 i k)
  refine rigid fi (hW.𝓕 i' k₀) _ _ ?_ x ?_ ?_
  · intro s
    show ArtinGaloisProofs.LargeCoefficientRing.bcT hW h k (eT hW i' hk (algebraMap _ _ s)) =
      eT hW i hk (ArtinGaloisProofs.LargeCoefficientRing.bcT hW h k₀ (algebraMap _ _ s))
    have e1 := (hW.bc h k).1.1 (Iwasawa.mapCoeff _ (ArtinGalois.Fam.Coef.inc (hc hW hk)) s)
    have e2 : ArtinGaloisProofs.LargeCoefficientRing.bcT hW h k₀ (algebraMap _ _ s) = algebraMap _ _ ((hW.L h).sm _ s) := (hW.bc h k₀).1.1 s
    rw [eT_alg hW fi i' hk]
    refine e1.trans ?_
    rw [sm_mapCoeff, e2, eT_alg hW fi i hk]
  · exact (hW.enl i' k₀ k hk).2.2 _ ((hW.bc h k).2.2.1 x hx)
  · exact (hW.bc h k₀).2.2.1 _ ((hW.enl i k₀ k hk).2.2 x hx)

end world
end ArtinGaloisProofs.AnchorLifting
