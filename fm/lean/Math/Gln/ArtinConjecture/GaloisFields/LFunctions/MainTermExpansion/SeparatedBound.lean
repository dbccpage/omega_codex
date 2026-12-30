import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTermExpansion.TailBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem W0_T (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : Fam Tw) :
    (W0 T Tw n gc).T i = Tw.T i.1 := rfl

theorem W0_X (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : Fam Tw) :
    (W0 T Tw n gc).X i = (W0 T Tw n gc).T i ^ (2 * n + 1) := rfl

end ArtinGaloisProofs.ResidueExpansionBound

namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem separatedBoundImplication_holds : SeparatedBoundImplication := by
  intro hMain hRest A hMO hCoef hTestPolynomialLengthBound hMT2 hRE hCP R r hr hp8
  have hm2 := hMT2 A R r hr hp8
  have hcp := hCP A
  have hmt := hMain A hMO
  unfold Fr ForallTwistData at hm2 ⊢
  unfold ForallTwistData at hcp hmt
  intro k _ _ k' L K _ _ hSet T gc hb η hη C
  obtain ⟨C₂, C₃, n₁, hcp'⟩ := hcp k k' L K hSet T gc hb R
  obtain ⟨n₂, M₂, hmt'⟩ := hmt k k' L K hSet T gc hb R
  obtain ⟨n₃, hm2'⟩ := hm2 k k' L K hSet T gc hb η hη C
  set C₂' : ℝ := max C₂ 1 with hC₂'
  have hC₂'1 : 1 ≤ C₂' := le_max_right _ _
  set η' : ℝ := min (η / (4 * C₂')) (1 / 2) with hη'def
  have hη'0 : 0 < η' := lt_min (by positivity) (by norm_num)
  have hη'1 : η' ≤ 1 / 2 := min_le_right _ _
  have hη'2 : C₂' * η' ≤ η / 4 := by
    have := min_le_left (η / (4 * C₂')) (1 / 2)
    calc C₂' * η' ≤ C₂' * (η / (4 * C₂')) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = η / 4 := by field_simp
  set n₄ : ℕ := Nat.ceil (2 * (|C| + 1) / η') with hn₄
  refine ⟨max (max n₁ n₂) (max n₃ n₄), fun n hn O => ?_⟩
  have hn1 : n ≥ n₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n ≥ n₂ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n ≥ n₃ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : n ≥ n₄ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  set Nr : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hNr
  have hNη : 2 * (|C| + 1) ≤ Nr * η' := by
    have h1 : 2 * (|C| + 1) / η' ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn4)
    have h2 : (n : ℝ) ≤ Nr := by rw [hNr]; push_cast; linarith
    rw [div_le_iff₀ hη'0] at h1
    nlinarith
  obtain ⟨M₃, hM₃⟩ := hm2' n hn3 O
  set Mb : ℝ := max (max (M₂ + 2) (2 / η')) (max (4 * C₂' / η) ((Nr * (1 + |O|) + |C₃| + 1) / 2 + 1)) with hMbdef
  refine ⟨max M₃ Mb, fun M₀ hM₀ => ?_⟩
  obtain ⟨g₀, hg₀⟩ := hM₃ M₀ (le_trans (le_max_left _ _) hM₀)
  refine ⟨g₀, fun Tw hTw hgap hfam G hsplit hLall M Ω hM hM' hL74 c x => ?_⟩
  obtain ⟨O₁, hO₁⟩ := hg₀ Tw hTw hgap hfam G hsplit hLall
  have hMb : Mb ≤ M := le_trans (le_max_right _ _) (le_trans hM₀ hM.le)
  have hM2 : M₂ + 2 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hMb
  have hMη : 2 / η' ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hMb
  have hMC : 4 * C₂' / η ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMb
  have hMO : (Nr * (1 + |O|) + |C₃| + 1) / 2 + 1 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hMb
  have hη'M : 2 ≤ η' * M := by rw [div_le_iff₀ hη'0] at hMη; linarith
  have hM4 : 4 ≤ M := by nlinarith
  have hC₂M : C₂' ≤ η * M / 4 := by rw [div_le_iff₀ hη] at hMC; linarith
  have hth : 0 < th R := by unfold th; positivity
  have hth1 : th R ≤ 1 := by
    unfold th; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (R : ℝ)]
  set θ : ℝ := min (th R / 100) (1 / ((r : ℝ) + 1)) with hθdef
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθR : θ ≤ th R / 100 := min_le_left _ _
  have hθr : ((r : ℝ) + 1) * θ ≤ 1 := by
    have := min_le_right (th R / 100) (1 / ((r : ℝ) + 1))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hθ1 : θ ≤ 1 / 100 := le_trans hθR (by linarith)
  set κ' : ℝ := M - η' * M with hκ'def
  set κ : ℝ := M + θ + 1 with hκdef
  set B : ℝ := max κ (5 * (((r : ℝ) + 6 / 5) * (M + θ + |O₁|) + η' * M)) with hBdef
  have hrc : ∑ a, (base T).rank (c.2.1 a) ≤ R := by rw [c.2.2]; omega
  obtain ⟨K₁, hK₁⟩ := hcp' n hn1 Tw hTw c.1 c.2.1 x M θ κ' κ hrc hθ0 hθR (by linarith)
    (by nlinarith) (by nlinarith) (by nlinarith) le_rfl
  obtain ⟨K₀, hK₀⟩ := hO₁ c x M θ κ B hθ0 hθR (by linarith) le_rfl (le_max_left _ _)
  have hParameterPos : ∀ i : Fam Tw, 0 < (W0 T Tw n gc).T i := fun i => by
    rw [W0_T]; exact ArtinGaloisProofs.e_moments.T_pos _ _
  have hT1 : ∀ i : Fam Tw, 1 ≤ (W0 T Tw n gc).T i := fun i => by
    rw [W0_T]; exact le_trans (one_le_pow₀ (by norm_num)) (two_pow_le_T Tw i.1)
  have hX1 : ∀ i : Fam Tw, 1 ≤ (W0 T Tw n gc).X i := fun i => by
    rw [W0_X]; exact one_le_pow₀ (hT1 i)
  refine ⟨θ, hθ0, hθR, fun i => ((W0 T Tw n gc).T i ^ C₃ + 1) *
    (W0 T Tw n gc).X i ^ (((r + 1 : ℕ) : ℝ) * (M + θ) - η' * M), fun i => ?_, ?_, ?_⟩
  · have := hParameterPos i; have := hX1 i; positivity
  · refine delta_tendsto Tw (fun i => (W0 T Tw n gc).T i) (fun i => (W0 T Tw n gc).X i) (2 * n + 1)
      (fun i => by rw [W0_T]; exact two_pow_le_T Tw i.1) (fun i => W0_X T Tw n gc i) C₃ _ _ _ ?_
    rw [← hNr]
    push_cast
    have h1 : Nr * (((r : ℝ) + 1) * (M + θ) - η' * M + (O - ((r : ℝ) + 1) * M)) ≤ Nr * (1 + |O|) - Nr * η' * M := by
      have hN0 : 0 ≤ Nr := by positivity
      have : ((r : ℝ) + 1) * (M + θ) - η' * M + (O - ((r : ℝ) + 1) * M) ≤ 1 + |O| - η' * M := by
        nlinarith [le_abs_self O]
      nlinarith
    have h2 : C * M ≤ |C| * M := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    have h3 : 2 * (|C| + 1) * M ≤ Nr * η' * M := mul_le_mul_of_nonneg_right hNη (by linarith)
    nlinarith [abs_nonneg C, abs_nonneg C₃]
  · intro ρ hρ
    set ρ' : ℝ := min ρ 1 with hρ'def
    have hρ'0 : 0 < ρ' := lt_min hρ one_pos
    set D : ℝ := max 1 ρ'⁻¹ with hDdef
    have hD1 : 1 ≤ D := le_max_left _ _
    set Kr : ℝ := (((r + 2) ^ (r + 1) : ℕ) : ℝ) * ((4 * Real.pi) ^ (r + 1) * D ^ ((r + 1) * (r + 1)) *
      (|K₁| * ((2 + M) ^ (r + 1)) ^ (η * M))) with hKrdef
    refine ⟨|K₀| + Kr, fun i c' t s hs hsep => ?_⟩
    have hbox : ∀ j, |(s j).re - M| ≤ θ := fun j => by
      have h1 := Complex.abs_re_le_norm (s j - line M t j)
      have h2 := hs j
      have h3 : (line M t j).re = M := by simp [line]
      rw [Complex.sub_re, h3] at h1
      linarith
    have hrc' : ∑ b, (base T).rank (c'.2.1 b) ≤ R := by rw [c'.2.2]; omega
    obtain ⟨hU, hline, hbd⟩ := hK₁ i c'.1 c'.2.1 hrc' s hbox
    have hY1 : 1 ≤ Ytr T Tw n gc r i := by unfold Ytr; exact Real.one_le_rpow (hX1 i) (by positivity)
    have hMT := hK₀ i (Ytr T Tw n gc r i) hY1 c'.1 c'.2.1 hrc' s hbox
    have hinj : Function.Injective s := by
      intro b b' h
      by_contra hne
      have := hsep b b' hne
      rw [h, sub_self, norm_zero] at this
      linarith
    have hcond0 : ∀ π : Form k, 0 ≤ (base T).cond π := fun π => ArtinGaloisProofs.NormSquareSeriesBound.cond_nonneg T π
    have hbase1 : 1 ≤ ∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖) :=
      Finset.one_le_prod₀ fun b _ => one_le_mul_of_one_le_of_one_le (ArtinGaloisProofs.a4c.cond_ge_one _) (by linarith [norm_nonneg (s b)])
    have hbase0 : 0 ≤ ∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖) := by linarith
    have hA0 : 0 ≤ |K₁| * (∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ (C₂ * (M + 1 - κ')) *
        (W0 T Tw n gc).T i ^ C₃ := by
      have := hParameterPos i; have := Real.rpow_nonneg hbase0 (C₂ * (M + 1 - κ')); positivity
    have hbd' : ∀ u : Fin c.1 → ℂ, (∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ) →
        ‖PsiE T Tw n gc R i c.2.1 x c'.2.1 s u‖ ≤ (|K₁| * (∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ (C₂ * (M + 1 - κ')) *
          (W0 T Tw n gc).T i ^ C₃) * (W0 T Tw n gc).X i ^ (∑ a, ((base T).rank (c.2.1 a) : ℝ) * (u a).re) *
          ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ) := by
      intro u hu
      have hnn : 0 ≤ (∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ (C₂ * (M + 1 - κ')) * (W0 T Tw n gc).T i ^ C₃ *
          (W0 T Tw n gc).X i ^ (∑ a, ((base T).rank (c.2.1 a) : ℝ) * (u a).re) * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ) := by
        have := hParameterPos i; have := hX1 i; have := Real.rpow_nonneg hbase0 (C₂ * (M + 1 - κ'))
        have : 0 ≤ ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ) := Finset.prod_nonneg fun a _ => by positivity
        positivity
      calc ‖PsiE T Tw n gc R i c.2.1 x c'.2.1 s u‖ ≤ _ := hbd u hu
        _ = K₁ * ((∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ (C₂ * (M + 1 - κ')) * (W0 T Tw n gc).T i ^ C₃ *
          (W0 T Tw n gc).X i ^ (∑ a, ((base T).rank (c.2.1 a) : ℝ) * (u a).re) * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ)) := by ring
        _ ≤ |K₁| * ((∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ (C₂ * (M + 1 - κ')) * (W0 T Tw n gc).T i ^ C₃ *
          (W0 T Tw n gc).X i ^ (∑ a, ((base T).rank (c.2.1 a) : ℝ) * (u a).re) * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hnn
        _ = _ := by ring
    have hrank : ∑ a, (base T).rank (c.2.1 a) = ∑ b, (base T).rank (c'.2.1 b) := by rw [c.2.2, c'.2.2]
    have hre : ∀ b, κ' + ρ' ≤ (s b).re ∧ (s b).re ≤ M + θ := fun b => by
      have := abs_le.1 (hbox b)
      have : ρ' ≤ 1 := min_le_right _ _
      constructor <;> nlinarith
    have hpt := pt_bound hRE hRest T Tw n gc R i c.2.1 x (Ytr T Tw n gc r i) c'.2.1 s κ' (M + θ) κ ρ' ((W0 T Tw n gc).X i)
      _ _ (hX1 i) hρ'0 hA0 (by nlinarith) (by linarith)
      (fun b b' h => le_trans (min_le_left _ _) (hsep b b' h)) hre hrank hMT hU hline hbd'
      (fun e he => hmt' n hn2 Tw hTw i c.1 c'.1 c.2.1 c'.2.1 x e he hrc' s hinj M (by linarith)
        (fun j => (hbox j).trans hθR))
    have hexp : C₂ * (M + 1 - κ') ≤ η * M := by
      have e1 : M + 1 - κ' = η' * M + 1 := by rw [hκ'def]; ring
      rw [e1]
      have h1 : C₂ * (η' * M + 1) ≤ C₂' * (η' * M + 1) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : C₂' * η' * M ≤ η / 4 * M := mul_le_mul_of_nonneg_right hη'2 (by linarith)
      have h3 : C₂' * (η' * M + 1) = C₂' * η' * M + C₂' := by ring
      have h4 : 0 ≤ η * M := mul_nonneg hη.le (by linarith)
      linarith
    exact tail_bound T Tw n gc R r i c c' x t s η η' C₂ C₃ K₀ K₁ M θ κ' B O₁ ρ' hpt (hX1 i) (hParameterPos i) hs hθ0 hθ1 hM4 hη
      hη'0 hκ'def hexp (le_max_right _ _)
end ArtinGaloisProofs.ResidueExpansionBound
