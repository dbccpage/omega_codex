import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.ResidueExpansion
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.PoleFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

def ComplexLeftIntegrand {m : ℕ} (π : Fin m → Form k) (x u : Fin m → ℂ) : ℂ := let W := W0 T Tw n gc
  g0 x u * (∏ a, (W.Res (π a) : ℂ)) *
    (∏ a, ∏ b, if a ≠ b then DEz W (π a) (π b) (u a - u b) else 1) /
    Apm (-1) (∑ a, sh (W.dat (π a)) (u a))
def ComplexMatchedResidues {m m' : ℕ} (π : Fin m → Form k) (π' : Fin m' → Form k) (x : Fin m → ℂ) (s : Fin m' → ℂ) : ℂ :=
  ∑ e ∈ FormMatchings π π', ComplexLeftIntegrand T Tw n gc π x (s ∘ e)
def XeG (R : ℕ) (i : Fam Tw) {m m' : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (Y : ℝ) (π' : Fin m' → Form k)
    (s : Fin m' → ℂ) : ℂ :=
  ContinuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i π x Y) π' s -
    ComplexMatchedResidues T Tw n gc π π' x s / ∏ b, eps Tw i (π' b) (s b)

def SeparatedDifferenceBound : Prop := Ana → ArtinGalois.BaseChangeLemmaOfInputs.MeanOne → ArtinGalois.SliceCentralCharacter.Coef → TestPolynomialLengthBound → MeanTest2 → ResExp2 → ContPsi2 →
  ∀ R r, r < R → P8 R r → Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ =>
  ∀ M (Ω : ConfigurationMeasure k), M₀ < M → M < 2 * M₀ → EpsilonIntegralIdentity T gc G R (r + 1) η C O M Ω → ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ),
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ th R / 100 ∧ ∃ δ₀ : Fam Tw → ℝ, (∀ i, 0 ≤ δ₀ i) ∧
      Tendsto (fun i => δ₀ i * (W0 T Tw n gc).X i ^ (O - ((r + 1 : ℕ) : ℝ) * M) * (W0 T Tw n gc).T i ^ (C * M))
        (GrowingLevelFilter Tw) (𝓝 0) ∧
      ∀ ρ > (0 : ℝ), ∃ K₂ : ℝ, ∀ (i : Fam Tw) (c' : Cf (base T) (r + 1)) (t : Fin c'.1 → ℝ) (s : Fin c'.1 → ℂ),
        (∀ j, ‖s j - line M t j‖ ≤ θ) → (∀ j j', j ≠ j' → ρ ≤ ‖s j - s j'‖) →
        ‖XeG T Tw n gc R i c.2.1 x (Ytr T Tw n gc r i) c'.2.1 s‖ ≤ K₂ * δ₀ i * Cc c'.2.1 t ^ (η * M)

def DifferenceHolomorphic : Prop := Ana → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ (n₀ : ℕ) (M₁ : ℝ), ∀ n ≥ n₀,
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (i : Fam Tw) (m : ℕ) (π : Fin m → Form k) (x : Fin m → ℂ) (Y : ℝ)
    (m' : ℕ) (π' : Fin m' → Form k), ∑ b, (base T).rank (π' b) ≤ R → ∀ M θ : ℝ, M₁ ≤ M → 0 < θ → θ ≤ th R / 100 →
    ∀ w : Fin m' → ℂ, (∀ j, (w j).re = M) →
      (∀ s : Fin m' → ℂ, (∀ j, ‖s j - w j‖ ≤ θ) → ∏ b, eps Tw i (π' b) (s b) ≠ 0) ∧
      ∃ U : Set (Fin m' → ℂ), IsOpen U ∧ {s | ∀ j, ‖s j - w j‖ ≤ θ} ⊆ U ∧
        DifferentiableOn ℂ (XeG T Tw n gc R i π x Y π') U

def AsaiMinusHolomorphic : Prop := Ana → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ M₁ : ℝ, ∀ (n : ℕ) (Tw : Tower2 k) (m : ℕ)
  (π : Fin m → Form k), ∑ a, (base T).rank (π a) ≤ R →
    DifferentiableOn ℂ (fun u : Fin m → ℂ => Apm (-1) (∑ a, sh ((W0 T Tw n gc).dat (π a)) (u a))) {u | ∀ a, M₁ < (u a).re}

def UnmatchedResidueSmall : Prop := ∀ (m k₀ : ℕ) (E : Fin m → Fin k₀ → Prop) (p : Fin k₀ → ℂ) (κ' σ κ A X ρ : ℝ) (rk : Fin m → ℝ)
    (Ψ : (Fin m → ℂ) → ℂ) (μ : Fin m → Option (Fin k₀)),
  1 ≤ X → 0 < ρ → 0 ≤ A → (∀ a, 1 ≤ rk a) → κ' ≤ σ → σ ≤ κ →
  (∀ b b', b ≠ b' → ρ ≤ ‖p b - p b'‖) → (∀ b, κ' + ρ ≤ (p b).re ∧ (p b).re ≤ σ) →
  (∀ u : Fin m → ℂ, (∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ) →
    ‖Ψ u‖ ≤ A * X ^ (∑ a, rk a * (u a).re) * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ)) →
  (∀ (u : Fin m → ℂ) (a a' : Fin m) (b : Fin k₀), a ≠ a' → E a b → E a' b → u a = u a' → Ψ u = 0) →
  (∀ a b, μ a = some b → E a b) → ¬ ((∀ a, (μ a).isSome) ∧ Function.Injective μ) →
  ‖(2 * Real.pi : ℂ) ^ (Finset.univ.filter fun a => (μ a).isSome).card *
      ∫ t : {a // μ a = none} → ℝ,
        (fun u : Fin m → ℂ => Ψ u / ∏ a, ∏ b, if E a b ∧ μ a ≠ some b then u a - p b else 1)
          (fun a => if h : μ a = none then (κ' : ℂ) + t ⟨a, h⟩ * I else p ((μ a).get (Option.ne_none_iff_isSome.1 h)))‖ ≤
    (4 * Real.pi) ^ m * (max 1 ρ⁻¹) ^ (m * k₀) * A * X ^ ((∑ a, rk a) * σ - (σ - κ'))

def MatchedResidueIdentity : Prop := Ana → ArtinGalois.BaseChangeLemmaOfInputs.MeanOne → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ (n₀ : ℕ) (M₁ : ℝ),
  ∀ n ≥ n₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (i : Fam Tw) (m m' : ℕ) (π : Fin m → Form k) (π' : Fin m' → Form k)
    (x : Fin m → ℂ) (e : Fin m ≃ Fin m'), e ∈ FormMatchings π π' → ∑ b, (base T).rank (π' b) ≤ R → ∀ s : Fin m' → ℂ, Function.Injective s →
    ∀ σ : ℝ, M₁ ≤ σ → (∀ j, |(s j).re - σ| ≤ th R / 100) →
    PsiE T Tw n gc R i π x π' s (s ∘ e) / ∏ a, ∏ b, (if π a = π' b ∧ e a ≠ b then s (e a) - s b else 1) =
      ComplexLeftIntegrand T Tw n gc π x (s ∘ e) / ∏ b, eps Tw i (π' b) (s b)

def MatchedMeanEqOne : Prop := Ana → ArtinGalois.BaseChangeLemmaOfInputs.MeanOne → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ (n₀ : ℕ) (M₁ : ℝ),
  ∀ n ≥ n₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (i : Fam Tw) (m m' : ℕ) (π : Fin m → Form k) (π' : Fin m' → Form k)
    (e : Fin m ≃ Fin m'), e ∈ FormMatchings π π' → ∑ b, (base T).rank (π' b) ≤ R → ∀ s : Fin m' → ℂ, ∀ σ : ℝ, M₁ ≤ σ →
    (∀ j, |(s j).re - σ| ≤ th R / 100) → ContinuedDifferenceMean T Tw n gc R i 1 π' (Fin.append (fun a => conjugateDualForm (π' a)) π) (s, Fin.append (-s) (s ∘ e)) = 1
def PairFactorValueEqResidue : Prop := Ana → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (Tw : Tower2 k) (n : ℕ) (π : Form k),
  DEz (W0 T Tw n gc) π π 0 = ((W0 T Tw n gc).Res π : ℂ)
def ExponentialProductIdentity : Prop := Ana → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ M₁ : ℝ, ∀ (n : ℕ) (Tw : Tower2 k) (m : ℕ)
  (π : Fin m → Form k), ∑ a, (base T).rank (π a) ≤ R → ∀ u : Fin m → ℂ, (∀ a, M₁ ≤ (u a).re) →
    (∏ a, 2 * AsC (W0 T Tw n gc) 1 (π a) (u a)) *
      (∏ a, ∏ b, if a < b then (if π a = conjugateDualForm (π b) then 1 else u a + u b) *
        DEz (W0 T Tw n gc) (π a) (conjugateDualForm (π b)) (u a + u b) else 1) *
      (∏ a, ∏ b, exp (-pr (sh ((W0 T Tw n gc).dat (π a)) (u a + u b)) ((W0 T Tw n gc).dat (π b)))) =
    (∏ a, ∏ b, if a ≤ b then u a + u b else 1) / Apm (-1) (∑ a, sh ((W0 T Tw n gc).dat (π a)) (u a))

def XeJ : Prop := SeparatedDifferenceBound → DifferenceHolomorphic → ArtinGalois.AutomorphicHeckeAnalysis.Pl.ExpansionOfRestrictedResidue
def MatchedResidueImplication : Prop := MatchedMeanEqOne → PairFactorValueEqResidue → ExponentialProductIdentity → MatchedResidueIdentity
def SeparatedBoundImplication : Prop := MatchedResidueIdentity → UnmatchedResidueSmall → SeparatedDifferenceBound
def HolomorphyImplication : Prop := AsaiMinusHolomorphic → DifferenceHolomorphic
end ArtinGalois.AutomorphicHeckeAnalysis

namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem xeJ : ArtinGalois.AutomorphicHeckeAnalysis.XeJ := by
  intro hSep hHol hMO hCoef hTestPolynomialLengthBound hMT hMT2 hRE hCP hMP A R r hr hp8
  have hs := hSep A hMO hCoef hTestPolynomialLengthBound hMT2 hRE hCP R r hr hp8
  have hh := hHol A
  unfold Fr ForallTwistData at hs ⊢
  unfold ForallTwistData at hh
  intro k _ _ k' L K _ _ hSet T gc hb η hη C
  obtain ⟨n₀, hn₀⟩ := hs k k' L K hSet T gc hb η hη C
  obtain ⟨n₁, M₂, hH⟩ := hh k k' L K hSet T gc hb R
  refine ⟨max n₀ n₁, fun n hn O => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hn₀ n (le_trans (le_max_left _ _) hn) O
  refine ⟨max M₁ M₂, fun M₀ hM₀ => ?_⟩
  obtain ⟨g₀, hg₀⟩ := hM₁ M₀ (le_trans (le_max_left _ _) hM₀)
  refine ⟨g₀, fun Tw hTw hgap hfam G hsplit hLall M Ω hM hM' hL74 c x => ?_⟩
  obtain ⟨θ, hθ, hθR, δ₀, hδ₀, hlim, hbd⟩ := hg₀ Tw hTw hgap hfam G hsplit hLall M Ω hM hM' hL74 c x
  choose ρf hρpos hρf using fun m' : ℕ => hMP m' θ hθ
  choose Kf hKf using fun m' : ℕ => hbd (ρf m') (hρpos m')
  set Kmax : ℝ := ∑ m' ∈ Finset.range (r + 2), |Kf m'| with hKmax
  have hKnn : 0 ≤ Kmax := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨fun i => Kmax * δ₀ i, fun i => mul_nonneg hKnn (hδ₀ i), ?_, ?_⟩
  · have h2 := hlim.const_mul Kmax
    rw [mul_zero] at h2
    exact h2.congr fun i => by ring
  · intro i c' t
    have hR1 : ∑ b, (base T).rank (c'.2.1 b) ≤ R := by rw [c'.2.2]; omega
    have hMM : M₂ ≤ M := le_trans (le_max_right _ _) (le_trans hM₀ hM.le)
    obtain ⟨hne, U, hU, hsub, hdiff⟩ := hH n (le_trans (le_max_right _ _) hn) Tw hTw i c.1 c.2.1 x
      (Ytr T Tw n gc r i) c'.1 c'.2.1 hR1 M θ hMM hθ hθR (line M t) (fun j => by simp [line])
    have hCc : 0 ≤ Cc c'.2.1 t ^ (η * M) := by
      apply Real.rpow_nonneg
      apply Finset.prod_nonneg
      intro a _
      apply mul_nonneg
      · exact le_trans zero_le_one (ArtinGaloisProofs.a4c.cond_ge_one _)
      · positivity
    have hKle : Kf c'.1 ≤ Kmax := by
      refine le_trans (le_abs_self _) ?_
      refine Finset.single_le_sum (f := fun m' => |Kf m'|) (fun _ _ => abs_nonneg _) ?_
      exact Finset.mem_range.2 (by have := c'.1.isLt; omega)
    have hG : ‖XeG T Tw n gc R i c.2.1 x (Ytr T Tw n gc r i) c'.2.1 (line M t)‖ ≤
        Kmax * δ₀ i * Cc c'.2.1 t ^ (η * M) := by
      refine hρf c'.1 _ (line M t) _ ⟨U, hU, hsub, hdiff⟩ ?_
      intro s hs hsep
      refine le_trans (hKf c'.1 i c' t s hs hsep) ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKle (hδ₀ i)) hCc
    have hE := hne (line M t) (fun j => by simp [hθ.le])
    have hmain : MatchedResidueSum₂ T Tw n gc c.2.1 c'.2.1 M x t = ComplexMatchedResidues T Tw n gc c.2.1 c'.2.1 x (line M t) := rfl
    rw [hmain]
    have hkey : (∏ a, eps Tw i (c'.2.1 a) (line M t a)) *
          ContinuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i)) c'.2.1 (line M t) -
        ComplexMatchedResidues T Tw n gc c.2.1 c'.2.1 x (line M t) =
        (∏ a, eps Tw i (c'.2.1 a) (line M t a)) * XeG T Tw n gc R i c.2.1 x (Ytr T Tw n gc r i) c'.2.1 (line M t) := by
      unfold XeG
      rw [mul_sub, mul_div_cancel₀ _ hE]
    rw [hkey, norm_mul, norm_prod]
    calc (∏ a, ‖eps Tw i (c'.2.1 a) (line M t a)‖) * ‖XeG T Tw n gc R i c.2.1 x (Ytr T Tw n gc r i) c'.2.1 (line M t)‖
        ≤ (∏ a, ‖eps Tw i (c'.2.1 a) (line M t a)‖) * (Kmax * δ₀ i * Cc c'.2.1 t ^ (η * M)) :=
          mul_le_mul_of_nonneg_left hG (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = Kmax * δ₀ i * (Cc c'.2.1 t ^ (η * M) * ∏ a, ‖eps Tw i (c'.2.1 a) (line M t a)‖) := by ring
end ArtinGaloisProofs.ResidueExpansionBound
