import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.ExistenceOfPoints
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.RationalLift
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.GaloisActionValuation

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section E6B

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem SumFibreGenericPair.tr {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C₁ C₂ : Cv K Ω}
    {π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM₁ : Mor k C₁ T π₁) (hM₂ : Mor k C₂ T π₂)
    (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c) {A : C₁.CurvePlace₂} {B : C₂.CurvePlace₂} {y : T.M}
    (hs : π₁ A + π₂ B = ZarhinThetaJacobians.cl T y) :
    π₁ (C₁.gp σ A) + π₂ (C₂.gp σ B) = ZarhinThetaJacobians.cl T (σ • y) := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (π₁ A)
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (π₂ B)
  rw [(hM₁ A a ha.symm).2.1 σ hσ, (hM₂ B b hb.symm).2.1 σ hσ]
  have hΛ : -(a + b) + y ∈ T.Λ := by
    have : ZarhinThetaJacobians.cl T (a + b) = ZarhinThetaJacobians.cl T y := by rw [← hs, ← ha, ← hb]; rfl
    exact (QuotientAddGroup.eq (s := T.Λ)).mp this
  have h2 : σ • (-(a + b) + y) ∈ T.Λ := (hT.o4 σ).1 _ hΛ
  show ZarhinThetaJacobians.cl T (σ • a + σ • b) = ZarhinThetaJacobians.cl T (σ • y)
  refine (QuotientAddGroup.eq (s := T.Λ)).mpr ?_
  have e : -(σ • a + σ • b) + σ • y = σ • (-(a + b) + y) := by
    rw [smul_add, smul_neg, smul_add]
  rw [e]; exact h2

theorem SumFibreGenericPair.moves (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {W : C.CurvePlace₂} (hW : C.IsGenericPointOver L W)
    (hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → C.gp σ W = W) : False := by
  obtain ⟨t, ht0, htc⟩ := Cv.exists_nonconstant_of_Md0 C hC
  have htW : t ∈ W.1 := RationalPointLift.base_function_mem_generic_place hp hU hC hW ht0
  have htr : Transcendental L (C.vl W t) := (RationalPointLift.gpT hp hU hC L W ht0 htc htW).mp hW
  have hmem : C.vl W t ∈ L := by
    refine ((PadicSections.G.Products₂.c0 p K k Ω hp hU).2.1 L hL).2 _ fun σ hσ => ?_
    have e := placeValue_gp_lift C σ (hC.2.2.2.2.2.2.1 σ) W t
    rw [(hC.2.2.2.2.2.2.1 σ).2 t ht0, hfix σ hσ] at e
    exact e.symm
  exact htr (isAlgebraic_algebraMap (⟨_, hmem⟩ : L))

theorem SumFibreGenericPair.generic_of_generic_of_sum_eq (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {C₁ C₂ : Cv K Ω} (hC₁ : C₁.IsCurveModel) (hC₂ : C₂.IsCurveModel)
    {π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM₁ : Mor k C₁ T π₁) (hM₂ : Mor k C₂ T π₂)
    (hinj : ∀ P V : C₁.CurvePlace₂, C₁.IsGenericPointOver (k0 K k Ω) P → π₁ P = π₁ V → V = P)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {x : T.M} (hx : T.IsFixedOverSubfield L x)
    {W₁ : C₁.CurvePlace₂} {W₂ : C₂.CurvePlace₂} (hW : C₁.IsGenericPointOver L W₁) (hs : π₁ W₁ + π₂ W₂ = ZarhinThetaJacobians.cl T x) :
    C₂.IsGenericPointOver L W₂ := by
  have hk : k0 K k Ω ≤ L := PadicSections.G.ThetaMultiplierRationality.k0_le hU L hL
  by_contra hng
  obtain ⟨z, hz, hzF⟩ := RationalPointLift.lift hT hM₂ hL (RationalPointLift.pointField_le_of_not_generic hp hU hC₂ hL hk hng)
  have hw : π₁ W₁ = ZarhinThetaJacobians.cl T (x - z) := by
    have e : ZarhinThetaJacobians.cl T (x - z) = ZarhinThetaJacobians.cl T x - ZarhinThetaJacobians.cl T z := QuotientAddGroup.mk_sub _ x z
    rw [e, ← hs, hz]
    abel
  refine SumFibreGenericPair.moves hp hU hC₁ hL hW fun σ hσ => ?_
  have hσk : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => hσ c (hk hc)
  have e := (hM₁ W₁ (x - z) hw).2.1 σ hσk
  rw [smul_sub, hx σ hσ, hzF σ hσ, ← hw] at e
  exact hinj W₁ _ (generic_place_anti C₁ hk W₁ hW) e.symm

end E6B

end PadicSections.G.Mv
