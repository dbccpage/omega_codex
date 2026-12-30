import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.FactorsOnLines
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ContDiff
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false

def IsContinuousBounded₃ {U : Type} [TopologicalSpace U] (f : U → ℂ) : Prop := Continuous f ∧ ∃ C, ∀ t, ‖f t‖ ≤ C

theorem IsContinuousBounded₃.mul {U : Type} [TopologicalSpace U] {f g : U → ℂ} (hf : IsContinuousBounded₃ f) (hg : IsContinuousBounded₃ g) : IsContinuousBounded₃ fun t => f t * g t := by
  obtain ⟨hf, C, hC⟩ := hf; obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.mul hg, C * D, fun t => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC t) (hD t) (norm_nonneg _) ((norm_nonneg _).trans (hC t))

theorem IsContinuousBounded₃.const {U : Type} [TopologicalSpace U] (c : ℂ) : IsContinuousBounded₃ fun _ : U => c := ⟨continuous_const, ‖c‖, fun _ => le_rfl⟩

theorem IsContinuousBounded₃.monom {P : Places} {U : Type} [TopologicalSpace U] {A : U → P.P → ℂ} (hA : ∀ p, IsContinuousBounded₃ fun t => A t p)
    (ν : P.P →₀ ℕ) : IsContinuousBounded₃ fun t => ArtinGalois.AW.Places.mono (A t) ν := by
  unfold ArtinGalois.AW.Places.mono Finsupp.prod
  induction ν.support using Finset.induction_on with
  | empty => simpa using IsContinuousBounded₃.const (U := U) 1
  | insert p s hp ih =>
    simp only [Finset.prod_insert hp]
    refine IsContinuousBounded₃.mul ?_ ih
    obtain ⟨hc, C, hC⟩ := hA p
    refine ⟨hc.pow _, C ^ (ν p), fun t => ?_⟩
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hC t) _

theorem IsContinuousBounded₃.mon {P : Places} {U : Type} [TopologicalSpace U] {A Aφ Aψ : U → P.P → ℂ} (hA : ∀ p, IsContinuousBounded₃ fun t => A t p)
    (hAφ : ∀ p, IsContinuousBounded₃ fun t => Aφ t p) (hAψ : ∀ p, IsContinuousBounded₃ fun t => Aψ t p) (s : Shape P) :
    IsContinuousBounded₃ fun t => mon (A t) (Aφ t) (Aψ t) s :=
  ((IsContinuousBounded₃.monom hA s.1).mul (IsContinuousBounded₃.monom hAφ s.2.1)).mul (IsContinuousBounded₃.monom hAψ s.2.2)

theorem IsContinuousBounded₃.integrable {U : Type} [TopologicalSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {m : Measure U} {G f : U → ℂ} (hG : Integrable G m) (hf : IsContinuousBounded₃ f) : Integrable (fun t => G t * f t) m := by
  obtain ⟨hc, C, hC⟩ := hf
  exact hG.mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall hC)

section eta
variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

theorem ηlo_smooth : ContDiff ℝ ∞ (ηlo W i) := by
  unfold ηlo η₀
  have h1 : ContDiff ℝ ∞ fun ν : ℝ => Real.smoothTransition (ν + (2 * aa B + 3) * lX W i + 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).add contDiff_const)
  have h2 : ContDiff ℝ ∞ fun ν : ℝ => Real.smoothTransition (1 - (ν - lX W i / 20)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.sub contDiff_const))
  exact ofRealCLM.contDiff.comp (h1.mul h2)

theorem ηlo_support : HasCompactSupport (ηlo W i) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -((2 * aa B + 3) * lX W i + 1)) (b := lX W i / 20 + 1))
    fun ν hν => ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hν
  unfold ηlo η₀
  rcases hν with hν | hν
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · rw [Real.smoothTransition.zero_of_nonpos (x := 1 - (ν - lX W i / 20)) (by linarith)]; simp
end eta

section world
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form)
  (η : Fin h → ℝ → ℂ) (j : ℤ) (e₄ : ℝ)

theorem boundedContinuous_on_lines (hn : ∀ p : B.P, 2 ≤ nm p) (hι : 0 ≤ W.ι i) (y' : ℝ) (hy : 0 ≤ y') (u : ℂ) :
    (∀ p, IsContinuousBounded₃ fun t : LineParameters h => ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t p) ∧ (∀ p, IsContinuousBounded₃ fun t : LineParameters h => ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u t p) ∧
    (∀ p, IsContinuousBounded₃ fun t : LineParameters h => ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t p) ∧ (∀ p, IsContinuousBounded₃ fun t : LineParameters h => ArtinGalois.MonomialIntegralShift.φp W i y' u t p) := by
  have h1 : ∀ p, IsContinuousBounded₃ fun t : LineParameters h => ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t p := fun p =>
    ⟨cont_Θφ W i hn y' u p, _, fun t => norm_Θφ W i hn y' u t p hy hι⟩
  have h2 : ∀ p, IsContinuousBounded₃ fun t : LineParameters h => ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u t p := fun p =>
    ⟨cont_Θψ W i ψ hn y' u p, _, fun t => norm_Θψ W i ψ hn y' u t p hy hι⟩
  refine ⟨h1, h2, fun p => ⟨cont_Θ W i ψ hn y' u p, _, fun t => (norm_add_le _ _).trans
    (add_le_add ((h1 p).2.choose_spec t) ((h2 p).2.choose_spec t))⟩, fun p =>
    ⟨cont_φp W i hn y' u p, _, fun t => (norm_φp W i hn y' u t p).le⟩⟩

theorem side_valid (hn : ∀ p : B.P, 2 ≤ nm p) (hι : 0 ≤ W.ι i) (y' : ℝ) (u : ℂ) (hu : u.re = σ W) (hy : 0 ≤ y')
    (hyc : y' ≤ c.y) (L : ℝ) (TT : Finset (B.P →₀ ℕ)) (hTT : ∀ ν, ν ∈ TT ↔ ArtinGalois.MonomialIntegralShift.Kept W c i ν)
    (hK : ∀ (y' : ℝ) (u : ℂ) (ν κ μ₁ μ₂ : B.P →₀ ℕ), u.re = σ W → 0 ≤ y' → y' ≤ c.y →
      (∀ p ∈ ν.support, W.X i ^ (1 / 2 : ℝ) < nm p) →
      ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) ν * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) κ *
          mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i 0 u t) μ₁ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ 0 u t) μ₂ =
        if ArtinGalois.MonomialIntegralShift.Kept W c i ν then ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t) ν *
          mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t) κ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t) μ₁ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u t) μ₂ else 0)
    (hZ : ∀ (y' : ℝ) (u : ℂ) (ν κ μ₁ μ₂ : B.P →₀ ℕ), u.re = σ W → 0 ≤ y' → y' ≤ c.y →
      (∀ p ∈ ν.support, W.X i ^ (1 / 2 : ℝ) < nm p) → ¬ ArtinGalois.MonomialIntegralShift.Kept W c i ν →
      ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t * mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t) ν * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t) κ *
        mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i y' u t) μ₁ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ y' u t) μ₂ = 0)
    (hF : ∀ (u : ℂ) (κ μ₁ μ₂ : B.P →₀ ℕ), u.re = σ W → L < len (κ + μ₁ + μ₂) →
      ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) κ * mono (ArtinGalois.CoefficientwiseIntegralClaims.Θφ W i 0 u t) μ₁ *
        mono (ArtinGalois.CoefficientwiseIntegralClaims.Θψ W i ψ 0 u t) μ₂ = 0)
    (hI0 : Integrable (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u)) (hI1 : Integrable (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u)) :
    (side W i vdm ψ η j e₄ y' u).HasFactorAnalyticInputs volume (fun p => W.X i ^ (1 / 2 : ℝ) < nm p) TT L := by
  obtain ⟨a1, a2, a3, a4⟩ := boundedContinuous_on_lines W i ψ hn hι 0 le_rfl u
  obtain ⟨b1, b2, b3, b4⟩ := boundedContinuous_on_lines W i ψ hn hι y' hy u
  refine ⟨fun ν s hν => ?_, fun ν s hν hn' => ?_, fun ν s hl => ?_, fun ν s => ?_, fun ν s => ?_, fun ν hν => ?_⟩
  · have e := hK y' u ν s.1 s.2.1 s.2.2 hu hy hyc hν
    simp only [Side.m0, Side.m1, side, mon, ← mul_assoc]
    rw [e]
    by_cases hk : ArtinGalois.MonomialIntegralShift.Kept W c i ν
    · rw [if_pos hk, if_pos ((hTT ν).2 hk)]
    · rw [if_neg hk, if_neg (fun h' => hk ((hTT ν).1 h'))]
  · simp only [Side.m1, side, mon, ← mul_assoc]
    exact hZ y' u ν s.1 s.2.1 s.2.2 hu hy hyc hν (fun h' => hn' ((hTT ν).2 h'))
  · have e := hF u (ν + s.1) s.2.1 s.2.2 hu hl
    simp only [Side.m0, side, mon]
    rw [← e]; congr 1; funext t; rw [mono_add]; ring
  · refine (IsContinuousBounded₃.integrable hI0 ((IsContinuousBounded₃.monom a3 ν).mul (IsContinuousBounded₃.mon a3 a1 a2 s))).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [Side.m0, side]; ring
  · refine (IsContinuousBounded₃.integrable hI1 ((IsContinuousBounded₃.monom b4 ν).mul (IsContinuousBounded₃.mon b3 b1 b2 s))).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [Side.m1, side]; ring
  · intro p hp; exact (((hTT ν).1 hν).1 p hp).1

end world
end ArtinGaloisProofs.A6Flat
