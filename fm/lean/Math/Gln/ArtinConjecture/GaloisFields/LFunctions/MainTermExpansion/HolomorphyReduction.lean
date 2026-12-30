import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTermExpansion.Defs
import Gln.ArtinConjecture.GaloisFields.LFunctions.Moments.DirichletPolynomialTerms
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem differentiable_entireRankinSelberg {B : Base} (W : TowerWithFamilies B) (π π' : B.Form) : Differentiable ℂ (DEz W π π') := by
  unfold DEz
  by_cases h : ∃ G, IsEntireRankinSelbergExtension W π π' G
  · rw [dif_pos h]; exact h.choose_spec.1
  · rw [dif_neg h]; exact differentiable_const _

theorem differentiableOn_continuedMean {B : Base} (W : TowerWithFamilies B) (ϑ : ℝ) (i : W.Fam) (f : W.K → ℂ) {m : ℕ} (π : Fin m → B.Form)
    (M : ℝ) (hM : 0 ≤ M) :
    DifferentiableOn ℂ (fun s => ContinuedMean W ϑ i f π s) {s | ∀ j, |(s j).re - M| < ϑ / 8} := by
  unfold ContinuedMean
  by_cases h : ∃ G, IsMean W ϑ i f π (fun a => B.star (π a)) G
  · simp only [dif_pos h]
    refine h.choose_spec.1.comp (f := fun s : Fin m → ℂ => (s, -s)) ?_ ?_
    · exact differentiableOn_id.prodMk differentiableOn_id.neg
    · intro s hs
      refine ⟨M, hM, fun j => hs j, fun j => ?_⟩
      have := (abs_lt.1 (hs j)).2
      simp only [Pi.neg_apply, Complex.neg_re]
      linarith
  · simp only [dif_neg h]; exact differentiableOn_const _

theorem g0_diff {m : ℕ} (x : Fin m → ℂ) : Differentiable ℂ (fun u : Fin m → ℂ => g0 x u) := by
  unfold g0
  have h1 : Differentiable ℂ (fun u : Fin m → ℂ => ∏ a, ∏ b, if a ≤ b then u a + u b else (1 : ℂ)) := by
    have hf : ∀ a b : Fin m, Differentiable ℂ (fun v : Fin m → ℂ => if a ≤ b then v a + v b else (1 : ℂ)) := by
      intro a b; split_ifs
      · fun_prop
      · exact differentiable_const _
    fun_prop
  have h2 : Differentiable ℂ (fun u : Fin m → ℂ => exp (∑ a, (u a ^ 2 + x a * u a))) := by fun_prop
  exact h1.mul h2

theorem asaiProduct_ne_zero {B : Base} (c : ℤˣ) (a : B.P → ℂ) : Apm c a ≠ 0 := by
  unfold Apm; exact Complex.exp_ne_zero _

end ArtinGaloisProofs.ResidueExpansionBound

namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem differentiableOn_complexLeftIntegrand (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) {m : ℕ}
    (π : Fin m → Form k) (x : Fin m → ℂ) (S : Set (Fin m → ℂ))
    (hA : DifferentiableOn ℂ (fun u : Fin m → ℂ => Apm (-1) (∑ a, sh ((W0 T Tw n gc).dat (π a)) (u a))) S) :
    DifferentiableOn ℂ (fun u => ComplexLeftIntegrand T Tw n gc π x u) S := by
  unfold ComplexLeftIntegrand
  dsimp only
  have hD : ∀ a b : Fin m, Differentiable ℂ (fun u : Fin m → ℂ =>
      if a ≠ b then DEz (W0 T Tw n gc) (π a) (π b) (u a - u b) else (1 : ℂ)) := by
    intro a b; split_ifs
    · exact (differentiable_entireRankinSelberg _ _ _).comp (by fun_prop)
    · exact differentiable_const _
  have hg := g0_diff x
  have hnum : Differentiable ℂ (fun u : Fin m → ℂ => g0 x u * (∏ a, ((W0 T Tw n gc).Res (π a) : ℂ)) *
      ∏ a, ∏ b, if a ≠ b then DEz (W0 T Tw n gc) (π a) (π b) (u a - u b) else (1 : ℂ)) := by
    fun_prop
  simp only [div_eq_mul_inv]
  exact hnum.differentiableOn.mul (hA.inv fun u _ => asaiProduct_ne_zero _ _)

theorem differentiableOn_complexMatchedResidues (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) {m m' : ℕ}
    (π : Fin m → Form k) (π' : Fin m' → Form k) (x : Fin m → ℂ) (M₁ : ℝ)
    (hA : ∀ e ∈ FormMatchings π π', DifferentiableOn ℂ
      (fun u : Fin m → ℂ => Apm (-1) (∑ a, sh ((W0 T Tw n gc).dat (π a)) (u a))) {u | ∀ a, M₁ < (u a).re}) :
    DifferentiableOn ℂ (fun s => ComplexMatchedResidues T Tw n gc π π' x s) {s | ∀ j, M₁ < (s j).re} := by
  unfold ComplexMatchedResidues
  apply DifferentiableOn.fun_sum
  intro e he
  refine (differentiableOn_complexLeftIntegrand T Tw n gc π x _ (hA e he)).comp (f := fun s : Fin m' → ℂ => s ∘ e) ?_ ?_
  · have : Differentiable ℂ (fun s : Fin m' → ℂ => fun a => s (e a)) := by fun_prop
    exact this.differentiableOn
  · intro s hs a; exact hs (e a)

theorem sum_rank_eq_of_mem_matchings {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {m m' : ℕ} (π : Fin m → Form k) (π' : Fin m' → Form k)
    (e : Fin m ≃ Fin m') (he : e ∈ FormMatchings π π') : ∑ a, (base T).rank (π a) = ∑ b, (base T).rank (π' b) := by
  unfold FormMatchings at he
  rw [Finset.mem_filter] at he
  rw [← Equiv.sum_comp e (fun b => (base T).rank (π' b))]
  exact Finset.sum_congr rfl fun a _ => by rw [he.2 a]

theorem holomorphyImplication_holds : HolomorphyImplication := by
  intro hApm A
  have hTFE := A.functionalEquation₃
  unfold FamilyFunctionalEquation₃ ForallTwistData at hTFE
  unfold ForallTwistData
  intro k _ _ k' L K _ _ hSet T gc hb R
  have hA1 := hApm A
  unfold ForallTwistData at hA1
  obtain ⟨M₁, hM₁⟩ := hA1 k k' L K hSet T gc hb R
  refine ⟨R, |M₁| + 1, fun n hn Tw hTw i m π x Y m' π' hR M θ hM hθ hθR w hw => ?_⟩
  have hrk : ∀ b, (base T).rank (π' b) < Tw.N := fun b => by
    have h1 : (base T).rank (π' b) ≤ ∑ b, (base T).rank (π' b) :=
      Finset.single_le_sum (f := fun b => (base T).rank (π' b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    omega
  have hX : 0 < Tw.X i.1 := pow_pos (ArtinGaloisProofs.e_moments.T_pos _ _) _
  have hE : ∀ b, Differentiable ℂ (eps Tw i (π' b)) ∧ ∀ z, eps Tw i (π' b) z ≠ 0 := by
    intro b
    have h := (hTFE k k' L K hSet T gc hb Tw n (π' b) hTw (hrk b)).2
    refine ⟨((h 0).choose_spec.2 i).1, fun z => ?_⟩
    obtain ⟨K₁, hK₁, hK⟩ := h |z.re|
    have hz := ((hK i).2 z le_rfl).1
    intro h0
    rw [h0, norm_zero] at hz
    have : 0 < K₁⁻¹ * Tw.X i.1 ^ (-(((base T).rank (π' b) : ℝ) * z.re)) :=
      mul_pos (inv_pos.2 hK₁) (Real.rpow_pos_of_pos hX _)
    linarith
  have hth : 0 < th R := by unfold th; positivity
  have hth1 : th R ≤ 1 := by
    unfold th; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (R : ℝ)]
  refine ⟨fun s _ => Finset.prod_ne_zero_iff.2 fun b _ => (hE b).2 _,
    {s : Fin m' → ℂ | ∀ j, |(s j).re - M| < th R / 8}, ?_, ?_, ?_⟩
  · have e1 : {s : Fin m' → ℂ | ∀ j, |(s j).re - M| < th R / 8} =
        ⋂ j, {s : Fin m' → ℂ | |(s j).re - M| < th R / 8} := by
      ext s; simp
    rw [e1]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const
  · intro s hs j
    have h1 := Complex.abs_re_le_norm (s j - w j)
    rw [Complex.sub_re, hw j] at h1
    have h2 := hs j
    linarith
  · have hM0 : 0 ≤ M := by linarith [abs_nonneg M₁]
    have hsub : {s : Fin m' → ℂ | ∀ j, |(s j).re - M| < th R / 8} ⊆ {s | ∀ j, M₁ < (s j).re} := by
      intro s hs j
      have h2 := (abs_lt.1 (hs j)).1
      have h3 := le_abs_self M₁
      linarith
    have hMain := (differentiableOn_complexMatchedResidues T Tw n gc π π' x M₁ fun e he =>
      hM₁ n Tw m π (by rw [sum_rank_eq_of_mem_matchings π π' e he]; exact hR)).mono hsub
    have hEb : ∀ b, Differentiable ℂ (eps Tw i (π' b)) := fun b => (hE b).1
    have hP : Differentiable ℂ (fun s : Fin m' → ℂ => ∏ b, eps Tw i (π' b) (s b)) := by fun_prop
    have h2 : DifferentiableOn ℂ (fun s => ComplexMatchedResidues T Tw n gc π π' x s * (∏ b, eps Tw i (π' b) (s b))⁻¹)
        {s : Fin m' → ℂ | ∀ j, |(s j).re - M| < th R / 8} :=
      hMain.mul (hP.differentiableOn.inv fun s _ => Finset.prod_ne_zero_iff.2 fun b _ => (hE b).2 _)
    have h3 := (differentiableOn_continuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i π x Y) π' M hM0).sub h2
    have h4 : DifferentiableOn ℂ (fun s => ContinuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i π x Y) π' s -
        ComplexMatchedResidues T Tw n gc π π' x s * (∏ b, eps Tw i (π' b) (s b))⁻¹)
        {s : Fin m' → ℂ | ∀ j, |(s j).re - M| < th R / 8} := h3
    unfold XeG
    simpa only [div_eq_mul_inv] using h4
end ArtinGaloisProofs.ResidueExpansionBound
