import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.PointDifferenceStatement
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.GenericPointStep
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.TrivialSpecialization
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.RigidRepresentative
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.EffectivePartStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.RationalSubgroup
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Difference

noncomputable section

open Classical

namespace PadicSections.G.PointDifference

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.TrivialSpecialization₇

theorem coP_of4 (hCo : PadicSections.G.EffectivePartStatement.CoCore2) : PadicSections.G.CorrespondenceOnPoints.CoP := by
  have hXt : PlaceDivisorEleventhStatement := placeDivisorEleventhStatement_of jR_holds
  have hJG : JacobianPointsPassToProducts := PadicSections.G.JacobianGenerationAssembly.generating_curves_of hXt rationalDivisorDifference_holds
  have hJ8 : J8 := placeSpecialization_of gn_holds₃ placeDivisorSecondStatement_holds
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ' Fk Fk' _ _ _ _ j e j' e'
    hMd hMd' hJd hJd' hF hF' hL hL' u hu
  have hcl := (c0_of p K k Ω hp hU).1
  obtain ⟨P, hP⟩ := (genericValuesStatement_holds p K k Ω hp hU C hMd.1 (k0 K k Ω)).1 hcl.2
  set z : T.M := iJ.symm ⟨C.pnt P - C.pnt C.inf, PadicSections.G.GenericPointStep.pnt_sub_pnt_mem_Div0 hU hMd P C.inf⟩ with hzdef
  have hz : (iJ z : C.Dv) = C.pnt P - C.pnt C.inf := by simp [hzdef]
  have hG := hJG.1 p K k Ω hp hU h T hT C Φ d η iJ hMd hJd P hP z hz
  have hl : ¬ p ∣ 1 := by
    intro h1; exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  obtain ⟨n, hn⟩ := (PadicSections.G.HomTorsionPoints.h0_of p K k Ω hp hU h h' T T' hT hT' 1 _ _ 1 hG hl).2.1 u hu
  have hu' := hn.1
  have hfl : ∀ y : T'.M, (p ^ n • u) (cl T z) = cl T' y →
      (T'.fl y : Set Ω) ⊆ IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) :=
    fun y hy => hn.2 0 y hy
  obtain ⟨y0, hy0⟩ := QuotientAddGroup.mk_surjective ((p ^ n • u) (cl T z))
  obtain ⟨y₁, D₁, m, hy₁, hD₁, hℓ, hiy⟩ :=
    PadicSections.G.RigidRepresentative.coR_of p K k Ω hp hU h' T' hT' C' Φ' d' η' iJ' hMd' hJd' y0
  have hzy : (p ^ n • u) (cl T z) = cl T' y₁ := by rw [hy₁]; exact hy0.symm
  obtain ⟨n₁, r, E, i1, i2, hE, a, b, c, hab, hmain⟩ := hCo p K k Ω hp hU h h' T T' hT hT' C C' Φ d η iJ
    Φ' d' η' iJ' Fk Fk' j e j' e' hMd hMd' hJd hJd' hF hF' hL hL' u hu n P z hP hz hu' hfl
    y₁ D₁ m hzy hD₁ hℓ hiy
  refine ⟨n₁ + n, r, E, i1, i2, hE, a, b, c, hab, ?_⟩
  intro q q₀ D' D'' X X' hX hPD hX'
  have hXtP := (hXt p K k Ω hp hU C hMd.1 (k0 K k Ω) P le_rfl hP).1
  obtain ⟨s, hs1, hs⟩ := hXtP spT (e q) (fun c _ => trivial_specialization_to_self c)
  obtain ⟨s', hs'1, hs'⟩ := hXtP spT (e q₀) (fun c _ => trivial_specialization_to_self c)
  have hsO : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hs1 c hc c (trivial_specialization_to_self c)
  have hs'O : s'.IsSpecializationOver (k0 K k Ω) := fun c hc => hs'1 c hc c (trivial_specialization_to_self c)
  obtain ⟨w, rd, rp, hRj, hred⟩ := hJd.2.2.2.2.2.2.2 s hsO
  obtain ⟨w₀, rd₀, rp₀, hRj₀, hred₀⟩ := hJd.2.2.2.2.2.2.2 s' hs'O
  obtain ⟨v, rv, rpv, hRjv, hredv⟩ := hJd'.2.2.2.2.2.2.2 s hsO
  obtain ⟨v₀, rv₀, rpv₀, hRjv₀, hredv₀⟩ := hJd'.2.2.2.2.2.2.2 s' hs'O
  have hPq : rp P = e q := hs w rd rp hRj
  have hPq₀ : rp₀ P = e q₀ := hs' w₀ rd₀ rp₀ hRj₀
  have hcore := hmain q q₀ s s' hsO hs'O w w₀ rd rd₀ rp rp₀ hRj hRj₀ hPq hPq₀ v v₀ rv rv₀ rpv rpv₀
    hRjv hRjv₀ D' D'' hPD
  have hinf : ∀ (C₁ : Cv K Ω), C₁.IsCurveModelWithThetaCharacteristic → ∀ (s₁ : Sp Ω), s₁.IsSpecializationOver (k0 K k Ω) →
      ∀ (w₁ : ValuationSubring C₁.F) (rd₁ : w₁ →+* C₁.F) (rp₁ : C₁.CurvePlace₂ → C₁.CurvePlace₂),
        C₁.IsCurveReductionAlong (k0 K k Ω) s₁ w₁ rd₁ rp₁ → rp₁ C₁.inf = C₁.inf := by
    intro C₁ hM₁ s₁ hs₁ w₁ rd₁ rp₁ hR₁
    have hPt : C₁.IsRationalPointOver (k0 K k Ω) C₁.inf :=
      rationalPlace_of_rationalPlace_bot placeDivisorSecondStatement_holds p K k Ω hp hU C₁ hM₁.1 C₁.inf hM₁.1.2.2.2.2.2.2.2.1
    exact (hJ8 p K k Ω hp hU C₁ hM₁.1 s₁ w₁ rd₁ rp₁ hs₁ hR₁).2.1 (k0 K k Ω) C₁.inf hs₁ hcl hPt
  have hXeq : X = T.red s z - T.red s' z := by
    apply iJ.injective
    apply Subtype.ext
    rw [map_sub, AddSubgroup.coe_sub, hred, hred₀, hz, hX]
    unfold Cv.pnt
    rw [finsupp_mapDomain_sub_int, finsupp_mapDomain_sub_int, finsupp_mapDomain_sub_int, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      hPq, hPq₀, hinf C hMd s hsO w rd rp hRj, hinf C hMd s' hs'O w₀ rd₀ rp₀ hRj₀]
    abel
  have hYdiv : (iJ' (p ^ n₁ • (T'.red s y₁ - T'.red s' y₁)) : C'.Dv) =
      p ^ n₁ • (Finsupp.mapDomain rpv D₁ - Finsupp.mapDomain rpv₀ D₁) := by
    rw [map_nsmul, AddSubgroup.coe_nsmul, map_sub, AddSubgroup.coe_sub, hredv, hredv₀, hiy, finsupp_mapDomain_sub_int, finsupp_mapDomain_sub_int,
      mapDomain_nInf rpv (hinf C' hMd' s hsO v rv rpv hRjv), mapDomain_nInf rpv₀ (hinf C' hMd' s' hs'O v₀ rv₀ rpv₀ hRjv₀)]
    congr 1
    abel
  have hXX : cl T' (p ^ n₁ • (T'.red s y₁ - T'.red s' y₁)) = cl T' X' := by
    apply QuotientAddGroup.eq.2
    apply (hJd'.2.2.2.2.1 _).2
    rw [map_add, map_neg, AddSubgroup.coe_add, AddSubgroup.coe_neg, hYdiv, hX']
    have := (B.Prin Ω C'.F).neg_mem hcore
    convert this using 1
    abel
  have h1 := (hu' z y₁ hzy).2 s hsO
  have h2 := (hu' z y₁ hzy).2 s' hs'O
  have e1 : cl T (T.red s z - T.red s' z) = cl T (T.red s z) - cl T (T.red s' z) :=
    QuotientAddGroup.mk_sub _ _ _
  have e2 : cl T' (T'.red s y₁ - T'.red s' y₁) = cl T' (T'.red s y₁) - cl T' (T'.red s' y₁) :=
    QuotientAddGroup.mk_sub _ _ _
  have e3 : cl T' (p ^ n₁ • (T'.red s y₁ - T'.red s' y₁)) = p ^ n₁ • cl T' (T'.red s y₁ - T'.red s' y₁) :=
    QuotientAddGroup.mk_nsmul _ _ _
  have hu2 : (p ^ n • u) (cl T X) = cl T' (T'.red s y₁ - T'.red s' y₁) := by
    rw [hXeq, e1, map_sub, h1, h2, e2]
  rw [← hXX, e3, ← hu2, pow_add, mul_smul]
  rfl

end PadicSections.G.PointDifference
