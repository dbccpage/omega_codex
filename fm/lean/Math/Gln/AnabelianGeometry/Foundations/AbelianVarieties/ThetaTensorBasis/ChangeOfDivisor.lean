import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorBasis.NormalizedData
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorClass.LinearEquivalenceInvariance
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.ZeroPlacesRational
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.TranslateCover
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.Main
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.ValueAtPlace
import Gln.AnabelianGeometry.Foundations.Curves.GeneralPoints.Avoidance
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaDataNormalization

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω}

theorem fine_of (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {C : Cv K Ω} (hC : C.IsCurveModel)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) {b : T.M} (hb : T.IsFixedOverSubfield (k0 K k Ω) b)
    (hw : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + b) ≠ 0) :
    ∀ (V : C.CurvePlace₂) (y : T.M), ¬ C.IsRationalPointOver (k0 K k Ω) V → π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) ≠ 0 := by
  obtain ⟨V₀, y₀, hV₀, hw₀⟩ := hw
  have hfin := thetaVanishingPlaces_finite p K k Ω hp hU C hC h T hT π hπ b V₀ y₀ hV₀ hw₀
  intro V y hV hy h0
  exact hV (rational_of_mem_thetaVanishingPlaces p K k Ω hp hU C hC h T hT π hπ b hb hfin V ⟨y, hy, h0⟩)

theorem pointField_le_constants {C : Cv K Ω} {V : C.CurvePlace₂} (hV : C.IsRationalPointOver (k0 K k Ω) V) : C.ptF (k0 K k Ω) V ≤ k0 K k Ω := by
  unfold Cv.ptF
  rw [IntermediateField.adjoin_le_iff]
  rintro x (hx | ⟨f, hf, hfV, rfl⟩)
  · exact hx
  · obtain ⟨a, ha, hlt⟩ := hV.2 f hf hfV
    rw [PlaceValueBasics.value_eq_of_valuation_sub_lt_one₂ V hlt]
    exact ha

theorem place_of (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {C : Cv K Ω} (hC : C.IsCurveModel)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) {β : T.M}
    (hw : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + β) ≠ 0) :
    ∃ (V : C.CurvePlace₂) (y : T.M), C.IsRationalPointOver (k0 K k Ω) V ∧ π V = ZarhinThetaJacobians.cl T y ∧ T.IsFixedOverSubfield (k0 K k Ω) y ∧
      T.ϑ (y + β) ≠ 0 := by
  have hk : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  obtain ⟨V₀, y₀, hV₀, hw₀⟩ := hw
  have hfin := thetaVanishingPlaces_finite p K k Ω hp hU C hC h T hT π hπ β V₀ y₀ hV₀ hw₀
  obtain ⟨Q, -, hQ, -⟩ := placeDivisorSixthStatement_of_genericValues genericValuesStatement_holds placeDivisorSecondStatement_holds p K k Ω hp hU C hC ∅ hfin.toFinset
  obtain ⟨hPt, hnb⟩ := hQ 0
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (π (Q 0))
  have hy' : π (Q 0) = ZarhinThetaJacobians.cl T y := hy.symm
  have hfl : T.fl y ≤ k0 K k Ω := ((hπ (Q 0) y hy').1).trans (pointField_le_constants hPt)
  obtain ⟨l, hl, hfx⟩ := hT.o6b _ hk y hfl
  have hcl : ZarhinThetaJacobians.cl T (y + l) = ZarhinThetaJacobians.cl T y := QuotientAddGroup.eq.2 (by
    rw [show -(y + l) + y = -l by abel]; exact T.Λ.neg_mem hl)
  refine ⟨Q 0, y + l, hPt, hy'.trans hcl.symm, hfx, fun h0 => hnb ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact ⟨y + l, hy'.trans hcl.symm, h0⟩

theorem thetaPullback_mul_change_divisor (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T}
    {a : T.M} {D D' : C.Dv} {e : T.M → C.F} {c : C.CurvePlace₂ → T.M → Ωˣ} (hc : Kvc C T π a D e c)
    {g : C.F} (hg : B.IsDivOf Ω C.F g (D - D')) :
    ∃ c' : C.CurvePlace₂ → T.M → Ωˣ, Kvc C T π a D' (fun b => e b * g) c' := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hu : ∀ V : C.CurvePlace₂, B.IsUnif V (un C V) := isUnif_chosenUniformizer C hC.1
  have hcf := fun V : C.CurvePlace₂ => laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) (hu V)
  have hgv : ∀ V : C.CurvePlace₂, V.1.valuation g =
      V.1.valuation (un C V) ^ (-(D' V - D V)) := by
    intro V
    rw [hg V _ (hu V), Finsupp.sub_apply]
    congr 1; ring
  have hne : ∀ V : C.CurvePlace₂, C.cf V (un C V) (D' V - D V) g ≠ 0 :=
    fun V => leadingCoeff_ne_zero_of_valuation_eq C (hu V) (hcf V).2.2.1 (hgv V)
  refine ⟨fun V y => c V y * Units.mk0 _ (hne V), ?_⟩
  intro V y b τ hV hτ hθ
  subst hτ
  obtain ⟨h1, h2⟩ := hc V y b _ hV rfl hθ
  have hv0 : V.1.valuation (un C V) ≠ 0 := B.Voc_unif_ne_zero V (hu V)
  refine ⟨?_, ?_⟩
  · rw [map_mul, hgv V]
    calc V.1.valuation (e b) * V.1.valuation (un C V) ^ (-(D' V - D V))
        ≤ V.1.valuation (un C V) ^ (-D V) * V.1.valuation (un C V) ^ (-(D' V - D V)) :=
          by gcongr
      _ = V.1.valuation (un C V) ^ (-D' V) := by
          rw [← zpow_add₀ hv0]; congr 1; ring
  · have hm := LeadingCoefficientMul₂.mul_lead C (hu V) (hcf V).1 (hcf V).2.1 (hcf V).2.2.1 h1 (le_of_eq (hgv V))
    rw [show D V + (D' V - D V) = D' V by ring] at hm
    rw [hm, h2, Units.val_mul, Units.val_mk0]
    ring

end ThetaDataNormalization

end PadicSections.G.Mv
