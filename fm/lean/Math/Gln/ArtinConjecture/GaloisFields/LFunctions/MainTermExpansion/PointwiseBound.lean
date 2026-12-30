import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTermExpansion.SumSplitting
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem pt_bound (hRE : ResExp2) (hRest : UnmatchedResidueSmall) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ)
    (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R : ℕ) (i : Fam Tw) {m m' : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (Y : ℝ)
    (π' : Fin m' → Form k) (s : Fin m' → ℂ) (κ' σ κ ρ X A Err : ℝ)
    (hX : 1 ≤ X) (hρ : 0 < ρ) (hA : 0 ≤ A) (hκ'σ : κ' ≤ σ) (hσκ : σ < κ)
    (hsep : ∀ b b', b ≠ b' → ρ ≤ ‖s b - s b'‖) (hre : ∀ b, κ' + ρ ≤ (s b).re ∧ (s b).re ≤ σ)
    (hrank : ∑ a, (base T).rank (π a) = ∑ b, (base T).rank (π' b))
    (hMT : ‖ContinuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i π x Y) π' s -
      ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, TestMeanIntegrand T Tw n gc R i π x π' s (line κ t)‖ ≤ Err)
    (hU : ∃ U : Set (Fin m → ℂ), IsOpen U ∧ {u | ∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ} ⊆ U ∧
      DifferentiableOn ℂ (PsiE T Tw n gc R i π x π' s) U)
    (hline : ∀ t : Fin m → ℝ, PsiE T Tw n gc R i π x π' s (line κ t) =
      TestMeanIntegrand T Tw n gc R i π x π' s (line κ t) * MatchedPoleProduct π π' s (line κ t))
    (hbd : ∀ u : Fin m → ℂ, (∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ) → ‖PsiE T Tw n gc R i π x π' s u‖ ≤
      A * X ^ (∑ a, ((base T).rank (π a) : ℝ) * (u a).re) * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ))
    (hmain : ∀ e ∈ FormMatchings π π', PsiE T Tw n gc R i π x π' s (s ∘ e) /
        ∏ a, ∏ b, (if π a = π' b ∧ e a ≠ b then s (e a) - s b else 1) =
      ComplexLeftIntegrand T Tw n gc π x (s ∘ e) / ∏ b, eps Tw i (π' b) (s b)) :
    ‖XeG T Tw n gc R i π x Y π' s‖ ≤ Err + (((m' + 1) ^ m : ℕ) : ℝ) * ((4 * Real.pi) ^ m * (max 1 ρ⁻¹) ^ (m * m') * A *
      X ^ ((∑ a, ((base T).rank (π a) : ℝ)) * σ - (σ - κ'))) := by
  have hinj : Function.Injective s := by
    intro b b' h
    by_contra hne
    have := hsep b b' hne
    rw [h, sub_self, norm_zero] at this
    linarith
  have hrk1 : ∀ a, 1 ≤ ((base T).rank (π a) : ℝ) := fun a => by
    have h : 1 ≤ (base T).rank (π a) := (π a).out.1.pos
    exact_mod_cast h
  have hb'' : ∀ u : Fin m → ℂ, (∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ) → ‖PsiE T Tw n gc R i π x π' s u‖ ≤
      (A * X ^ ((∑ a, ((base T).rank (π a) : ℝ)) * κ)) * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ) := by
    intro u hu
    refine (hbd u hu).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA)
      (Finset.prod_nonneg fun a _ => by positivity)
    refine Real.rpow_le_rpow_of_exponent_le hX ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hu a).2 (by positivity)
  have hres := hRE m m' (fun a b => π a = π' b) s κ' κ (A * X ^ ((∑ a, ((base T).rank (π a) : ℝ)) * κ))
    (PsiE T Tw n gc R i π x π' s) hinj (by linarith)
    (fun b => ⟨by linarith [(hre b).1], by linarith [(hre b).2]⟩) hU hb''
  have hPhi0 : ∫ t, TestMeanIntegrand T Tw n gc R i π x π' s (line κ t) = ∫ t : Fin m → ℝ,
      PsiE T Tw n gc R i π x π' s (fun a => (κ : ℂ) + t a * I) /
        ∏ a, ∏ b, @ite ℂ (π a = π' b) (Classical.propDecidable _) ((κ : ℂ) + t a * I - s b) 1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have hP0 : MatchedPoleProduct π π' s (line κ t) ≠ 0 := by
      unfold MatchedPoleProduct
      refine Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b _ => ?_
      split_ifs
      · intro h0
        have := congrArg Complex.re h0
        simp [line] at this
        linarith [(hre b).2]
      · exact one_ne_zero
    have h1 := hline t
    have h2 : TestMeanIntegrand T Tw n gc R i π x π' s (line κ t) =
        PsiE T Tw n gc R i π x π' s (line κ t) / MatchedPoleProduct π π' s (line κ t) := by
      rw [h1, mul_div_cancel_right₀ _ hP0]
    simp only []
    rw [h2]
    unfold MatchedPoleProduct
    congr 1
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    simp only [line]
    split_ifs <;> rfl
  have hBd : 0 ≤ (4 * Real.pi) ^ m * (max 1 ρ⁻¹) ^ (m * m') * A *
      X ^ ((∑ a, ((base T).rank (π a) : ℝ)) * σ - (σ - κ')) := by positivity
  refine pt_finish T Tw n gc R i π x Y π' s κ Err _ hBd hrank _ (hPhi0.trans hres) ?_ ?_ ?_ hMT
  · intro μ hc; exact if_neg hc
  · intro e he
    have he' := he
    unfold FormMatchings at he'
    rw [Finset.mem_filter] at he'
    simp only []
    rw [if_pos (fun a b h => by simp only [Option.some.injEq] at h; rw [← h, he'.2 a])]
    have hcard : (Finset.univ.filter fun a : Fin m => (some (e a)).isSome).card = m := by simp
    rw [hcard, ← hmain e he]
    haveI : IsEmpty {a : Fin m // some (e a) = none} := ⟨fun ⟨a, h⟩ => by simp at h⟩
    rw [integral_empty _ (fun _ => 0)]
    congr 1
    simp only [reduceCtorEq, ↓reduceDIte, Option.get_some]
    congr 1
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    simp only [Function.comp, ne_eq, Option.some.injEq]
  · intro μ hQ
    simp only []
    by_cases hc : ∀ a b, μ a = some b → π a = π' b
    · rw [if_pos hc]
      convert hRest m m' (fun a b => π a = π' b) s κ' σ κ A X ρ (fun a => ((base T).rank (π a) : ℝ))
        (PsiE T Tw n gc R i π x π' s) μ hX hρ hA hrk1 hκ'σ hσκ.le hsep hre hbd
        (fun u a a' b haa' hab ha'b hu => psiE_eq_zero_of_eq_of_ne T Tw n gc R i π x π' s u a a' haa' (hab.trans ha'b.symm) hu)
        hc hQ
    · rw [if_neg hc, norm_zero]; exact hBd
end ArtinGaloisProofs.ResidueExpansionBound
