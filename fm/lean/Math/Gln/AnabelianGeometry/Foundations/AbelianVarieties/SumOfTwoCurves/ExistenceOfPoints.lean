import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.IdentitySpecialization
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.FamilyOfTwoForms.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.PointFieldFinitelyGenerated
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.AutomorphyFactorRational

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem SumOfTwoCurvesPointExistence.rpU (hJ8 : J8) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {s : Sp Ω} (hs : s.IsSpecializationOver (k0 K k Ω))
    {u u' : ValuationSubring C.F} {rd : u →+* C.F} {rd' : u' →+* C.F} {rp rp' : C.CurvePlace₂ → C.CurvePlace₂}
    (h1 : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) (h2 : C.IsCurveReductionAlong (k0 K k Ω) s u' rd' rp') : rp = rp' := by
  funext V
  have a := ((hJ8 p K k Ω hp hU C hC s u rd rp hs h1).1 V (rp V)).mp rfl
  exact (((hJ8 p K k Ω hp hU C hC s u' rd' rp' hs h2).1 V (rp V)).mpr a).symm

theorem SumOfTwoCurvesPointExistence.alg {G : Type} [AddCommGroup G] (a b X : G) (h : a + -b = X) :
    b = a + -X := by rw [← h]; abel

theorem SumOfTwoCurvesPointExistence.eq_add_of_neg_add_eq_left {G : Type} [AddCommGroup G] (a b X : G) (h : -a + b = X) :
    b = a + X := by rw [← h]; abel

theorem sumOfTwoCurvesSecondPart_of_infiniteFibre (hFi : InfiniteFibreProperty) (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hJ8 : J8) : SumOfTwoCurvesSecondPart := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C hC Δ π hM hI hN hR n hn x
  by_contra hinf
  obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨L, hL, hFx⟩ := hT.o5h x'
  have hk : k0 K k Ω ≤ L := PadicSections.G.ThetaMultiplierRationality.k0_le hU L hL
  have hM₁ : Mor k C T (fun V => n • π V) := IntegerMultipleMorphism.morphism_zsmul hT n hM
  have hM₂ : Mor k C T (fun V => (-n) • π V) := IntegerMultipleMorphism.morphism_zsmul hT (-n) hM
  have hsub : {V : C.CurvePlace₂ × C.CurvePlace₂ | V.1 ≠ V.2 ∧ n • (π V.1 + (-π) V.2) = ZarhinThetaJacobians.cl T x'} ⊆
      {V | (fun V => n • π V) V.1 + (fun V => (-n) • π V) V.2 = ZarhinThetaJacobians.cl T x'} := by
    rintro V ⟨_, hV⟩
    simp only [Set.mem_setOf_eq]
    rw [← hV, Pi.neg_apply, smul_add, smul_neg, neg_smul]
  obtain ⟨W₁, W₂, hsum, hgen, V, hV, s, hsL, u, rd, rp, u₂, rd₂, rp₂, hRj, hRj₂, e1, e2⟩ :=
    hFi p K k Ω hp hU h T hT C C hC hC _ _ hM₁ hM₂ L x' _ hL hFx hsub hinf
  have hsk : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
  have hrp : rp = rp₂ := SumOfTwoCurvesPointExistence.rpU hJ8 hp hU hC hsk hRj hRj₂
  have hW : W₁ ≠ W₂ := by
    intro hEq
    apply hV.1
    rw [← e1, ← e2, hrp, hEq]
  obtain ⟨hI1, hI2⟩ := hI n hn
  rcases hgen with hg | hg
  · have hsp := exists_add_eq_class hXt hJR hp hU hT hC hC hM₁ hM₂ hL hk hFx hg hsum
    have ht : -ZarhinThetaJacobians.cl T x' = 0 := by
      refine hI2 _ fun V₁ => ?_
      obtain ⟨V₂, hV₂⟩ := hsp V₁
      refine ⟨V₂, SumOfTwoCurvesPointExistence.alg _ _ _ ?_⟩
      simpa only [neg_smul] using hV₂
    rw [neg_eq_zero] at ht
    rw [ht] at hsum
    have : n • π W₂ = n • π W₁ := by
      have := SumOfTwoCurvesPointExistence.alg _ _ _ (by simpa only [neg_smul] using hsum)
      rw [this, neg_zero, add_zero]
    exact hW (hI1 W₁ W₂ (generic_place_anti C hk W₁ hg) this.symm).symm
  · have hsum' : (fun V => (-n) • π V) W₂ + (fun V => n • π V) W₁ = ZarhinThetaJacobians.cl T x' := by
      rw [add_comm]; exact hsum
    have hsp := exists_add_eq_class hXt hJR hp hU hT hC hC hM₂ hM₁ hL hk hFx hg hsum'
    have ht : ZarhinThetaJacobians.cl T x' = 0 := by
      refine hI2 _ fun V₁ => ?_
      obtain ⟨V₂, hV₂⟩ := hsp V₁
      refine ⟨V₂, ?_⟩
      exact SumOfTwoCurvesPointExistence.eq_add_of_neg_add_eq_left _ _ _ (by simpa only [neg_smul] using hV₂)
    rw [ht] at hsum
    have : n • π W₁ = n • π W₂ := by
      have := SumOfTwoCurvesPointExistence.alg _ _ _ (by simpa only [neg_smul] using hsum)
      rw [this, neg_zero, add_zero]
    exact hW (hI1 W₂ W₁ (generic_place_anti C hk W₂ hg) this.symm)

end PadicSections.G.Mv
