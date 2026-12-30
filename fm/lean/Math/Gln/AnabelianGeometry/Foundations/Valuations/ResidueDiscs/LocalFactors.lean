import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.ValuationReduction
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPlaces.Places
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open PadicSections.B PadicSections.V PadicSections.G.FrobeniusTraceConstantExtension PadicSections.G.UnramifiedGaloisCover

namespace PadicSections
namespace G
namespace ResidueDiscLocalFactors

section
variable {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Algebra K Om]
  [Algebra k Om] [IsScalarTower k K Om] [Field F] [Algebra Om F] [Algebra K F]
  {O : ValuationSubring Om} [Algebra (IsLocalRing.ResidueField O) K] {R : GoodReductionWithPlaces Om O F K ∅}

theorem red_sub (hRD : ConstantReductionData k K Om F O R) (a : K) {c : Om} (hc : O.valuation c < 1) :
    ∃ h : algebraMap K F a - algebraMap Om F c ∈ R.Gr.A, R.Gr.red (algebraMap K F a - algebraMap Om F c) = a := by
  obtain ⟨ha, hra⟩ := hRD.2.1 a
  have hcO : c ∈ O := (O.valuation_le_one_iff c).1 hc.le
  have hcA : algebraMap Om F c ∈ R.Gr.A := (R.Gr.int_iff c).2 hcO
  have hm : algebraMap K F a - algebraMap Om F c ∈ R.Gr.A := R.Gr.A.sub_mem ha hcA
  refine ⟨hm, ?_⟩
  rw [Defs_red_mem R.Gr hm]
  have e : (⟨algebraMap K F a - algebraMap Om F c, hm⟩ : R.Gr.A) =
      ⟨algebraMap K F a, ha⟩ - ⟨algebraMap Om F c, hcA⟩ := rfl
  rw [e, map_sub, hra, R.Gr.res_const c hcO]
  have hres : IsLocalRing.residue O ⟨c, hcO⟩ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    exact hc
  rw [hres, map_zero, sub_zero]

end

section
variable {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Field F] [Algebra Om F]
  [Algebra K F]

theorem exp_nonneg {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} (h0 : x ≠ 0) (h1 : x < 1)
    {m : ℤ} (h : x ^ m ≤ 1) : 0 ≤ m := by
  by_contra hm
  rw [not_le] at hm
  have : 1 < x ^ m := one_lt_zpow_of_neg₀ (zero_lt_iff.2 h0) h1 hm
  exact absurd h (not_le.2 this)

theorem zpow_le_one_of {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} (h1 : x ≤ 1)
    {m : ℤ} (hm : 0 ≤ m) : x ^ m ≤ 1 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  rw [zpow_natCast]
  exact pow_le_one₀ zero_le h1

theorem algebraMap_mem_prescribedPlaces (cP : HPlace k K → HPlace Om F) (hunifF : ∀ P : HPlace Om F, ∃ t : F, IsUnif P t)
    (hcPinj : Function.Injective cP)
    (hconDiv : ∀ (f : K) (D : HDiv k K), f ≠ 0 → IsDivOf k K f D →
      IsDivOf Om F (algebraMap K F f) (conDiv cP D))
    (hdivK : ∀ f : K, f ≠ 0 → ∃ D : HDiv k K, IsDivOf k K f D)
    (hunifK : ∀ X : HPlace k K, ∃ t : K, IsUnif X t) (X : HPlace k K) (a : K) (ha : a ∈ X.1)
    (PrescribedPlaces : HPlace Om F → Prop) (hW : ∀ Y, PrescribedPlaces (cP Y) → Y = X) :
    ∀ P' : HPlace Om F, PrescribedPlaces P' → algebraMap K F a ∈ P'.1 := by
  intro P' hP'
  by_cases ha0 : a = 0
  · rw [ha0, map_zero]; exact P'.1.zero_mem
  obtain ⟨D, hD⟩ := hdivK a ha0
  have hF := hconDiv a D ha0 hD
  obtain ⟨t', ht'⟩ := hunifF P'
  rw [← P'.1.valuation_le_one_iff, hF P' t' ht']
  apply zpow_le_one_of ht'.1.le
  by_cases hr : P' ∈ Set.range cP
  · obtain ⟨Y, rfl⟩ := hr
    have hY := hW Y hP'
    subst hY
    unfold conDiv
    rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_apply_of_injective hcPinj]
    obtain ⟨tX, htX⟩ := hunifK Y
    have h1 := hD Y tX htX
    have h2 : Y.1.valuation a ≤ 1 := (Y.1.valuation_le_one_iff a).2 ha
    rw [h1] at h2
    exact exp_nonneg (Voc_unif_ne_zero Y htX) htX.1 h2
  · unfold conDiv
    rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_notin_range _ _ hr]

end

section
variable {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Algebra K Om]
  [Algebra k Om] [IsScalarTower k K Om] [Field F] [Algebra Om F] [Algebra K F]
  {O : ValuationSubring Om} [Algebra (IsLocalRing.ResidueField O) K] {R : GoodReductionWithPlaces Om O F K ∅}

theorem theta_fac (hD2 : DiscParameterReduction) (hset : IsClosedEquicharRankOneValuedField Om O)
    (hRD : ConstantReductionData k K Om F O R) (cP : HPlace k K → HPlace Om F)
    (hunifF : ∀ P : HPlace Om F, ∃ t : F, IsUnif P t) (hcPinj : Function.Injective cP)
    (hconDiv : ∀ (f : K) (D : HDiv k K), f ≠ 0 → IsDivOf k K f D →
      IsDivOf Om F (algebraMap K F f) (conDiv cP D))
    (hdivK : ∀ f : K, f ≠ 0 → ∃ D : HDiv k K, IsDivOf k K f D)
    (hunifK : ∀ X : HPlace k K, ∃ t : K, IsUnif X t) (X : HPlace k K) {a : K} (ha : IsUnif X a)
    {c : Om} (hc : O.valuation c < 1) (W : HPlace (IsLocalRing.ResidueField O) K)
    (hWX : W.1 = X.1) (hcPW : ∀ Y, R.Gr.RedAt (cP Y) W → Y = X) (Z : HPlace Om F)
    (hZ : R.Gr.RedAt Z W) (hZ0 : Z.1.valuation (algebraMap K F a - algebraMap Om F c) < 1) :
    (algebraMap K F a - algebraMap Om F c) ∈ R.Gr.A ∧
      R.Gr.A.valuation (algebraMap K F a - algebraMap Om F c) = 1 ∧
      IsUnif Z (algebraMap K F a - algebraMap Om F c) ∧
      ∀ P' : HPlace Om F, R.Gr.RedAt P' W → P' ≠ Z →
        P'.1.valuation (algebraMap K F a - algebraMap Om F c) = 1 := by
  obtain ⟨hA, hred⟩ := red_sub hRD a hc
  have hWu : IsUnif W (R.Gr.red (algebraMap K F a - algebraMap Om F c)) := by
    rw [hred]; unfold IsUnif; rw [hWX]; exact ha
  have haX : a ∈ X.1 := (X.1.valuation_le_one_iff a).1 ha.1.le
  have hnp : ∀ P' : HPlace Om F, R.Gr.RedAt P' W →
      (algebraMap K F a - algebraMap Om F c) ∈ P'.1 := by
    intro P' hP'
    exact P'.1.sub_mem (algebraMap_mem_prescribedPlaces cP hunifF hcPinj hconDiv hdivK hunifK X a haX
      (fun P => R.Gr.RedAt P W) hcPW P' hP') (P'.2.1 c)
  obtain ⟨a', -, ha'1, ha'2, ha'3, -, ha'5, ha'6⟩ := hD2 Om O F K ∅ hset R _ hA W hWu hnp Z hZ
  have h0 : a' = 0 := by
    refine (valueAtPlace_unique (V := Z) ha'1 ?_)
    show Z.1.valuation (_ - algebraMap Om F 0) < 1
    rw [map_zero, sub_zero]; exact hZ0
  subst h0
  simp only [map_zero, sub_zero] at ha'2 ha'3 ha'5 ha'6
  exact ⟨ha'2, ha'3, ha'5, ha'6⟩

end

end ResidueDiscLocalFactors
end G
end PadicSections
