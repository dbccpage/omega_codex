import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.Basic
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.a13
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood

variable {k : Fld} [NumberField k] [IsCMField k]

def ArithmeticEntireContinuation (Tw : Tower k) (Sig : Finset (RamanujanSelberg.Pl k)) (φd : ArtinGalois.Pair.Dat k) (Gs : Finset (Multiset ℂ)) (J₀ : ℕ)
    (ϑ A₁ κ : ℝ) (qmax C₀ : ℕ) (e : ℕ) (t : Tw.Dat) : Prop :=
  ∃ (G : ℂ → ℂ) (Q : ℝ) (μ : Multiset ℂ) (J : ℕ) (α : Fin J → ℂ) (qq : Fin J → ℕ) (ω : ℂ),
    Differentiable ℂ G ∧ (∀ u : ℂ, 1 < u.re → G u = TwistedPartialEulerProduct Tw Sig φd t u) ∧
    (∀ u : ℂ, 1 ≤ u.re → ‖G u‖ ≤ A₁) ∧
    (∀ a b : ℝ, ∃ (C : ℝ) (n : ℕ), ∀ u : ℂ, a ≤ u.re → u.re ≤ b → ‖G u‖ ≤ C * (1 + |u.im|) ^ n) ∧
    μ ∈ Gs ∧ 1 ≤ Q ∧ 1 ≤ Tw.X e ∧ Q ^ 2 ≤ κ * Tw.X e ^ C₀ ∧ J ≤ J₀ ∧
    (∀ i, ∃ (p : ℕ) (j : ℕ), p.Prime ∧ 1 ≤ j ∧ qq i = p ^ j ∧
      ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ Sig) ∧ (p : 𝓞 k) ∈ w.asIdeal) ∧
    (∀ i, qq i ≤ qmax) ∧ (∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) ∧ ‖ω‖ = 1 ∧ FEs Q μ α qq G ω

end ArtinGaloisProofs.a13

namespace ArtinGaloisProofs.a13
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood

def ArithmeticHalf : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : Twist k k' L K hS) (Tw : Tower2 k), BaseField' k → T.d < Tw.N →
  ∃ (Gs : Finset (Multiset ℂ)) (J₀ : ℕ) (ϑ A₁ κ : ℝ) (qmax : ℕ),
    IsAllowedGammaShifts Gs Tw.N (T.d * Module.finrank ℚ k) ∧ 0 < ϑ ∧ ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t ∈ Tw.Floor e,
    WeakBCDat (hS.le1.trans hS.le2) t → (∀ (M : Fld) [NumberField M] (hM : k ≤ M), ALayer k' L M → WeakBCDat hM t) →
      ArithmeticEntireContinuation Tw.toTower T.Sig T.φd Gs J₀ ϑ A₁ κ qmax (T.d * Module.finrank ℚ k) e t

def ArN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.AutomorphicAnalyticInputs.GrunwaldWangSoluble → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality →
  ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → ArtinGalois.TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma → ArithmeticHalf

def AnalyticHalf : Prop := ArtinGalois.AutomorphicAnalyticInputs.StirlingGammaRatioBound → ∀ (k : Fld) [NumberField k] [IsCMField k] (Tw : Tower k)
  (Sig : Finset (RamanujanSelberg.Pl k)) (φd : ArtinGalois.Pair.Dat k) (Gs : Finset (Multiset ℂ)) (J₀ : ℕ) (ϑ A₁ κ : ℝ) (qmax C₀ d : ℕ),
  IsAllowedGammaShifts Gs Tw.N C₀ → 0 < ϑ → ∃ CM : ℕ → ℝ, ∀ (e : ℕ) (t : Tw.Dat),
    ArithmeticEntireContinuation Tw Sig φd Gs J₀ ϑ A₁ κ qmax C₀ e t → Good Tw Sig φd ⟨C₀, d, CM, Gs, J₀, ϑ⟩ e t

theorem join (har : ArN) (han : AnalyticHalf) : ArtinGalois.SolubleReductionOddPrimeRank.SolubleReductionOfOddPrimeRank := by
  intro hT hM hGW hMS hCT hE2 hA12 k k' L K _ _ _ _ hS T Tw hB hd
  obtain ⟨Gs, J₀, ϑ, A₁, κ, qmax, hGs, hϑ, e₁, he⟩ := har hT hM hGW hMS hCT hE2 hA12 k k' L K hS T Tw hB hd
  obtain ⟨CM, hCM⟩ := han hT.stirlingBound k Tw.toTower T.Sig T.φd Gs J₀ ϑ A₁ κ qmax (T.d * Module.finrank ℚ k) T.d hGs hϑ
  exact ⟨⟨T.d * Module.finrank ℚ k, T.d, CM, Gs, J₀, ϑ⟩, rfl, rfl, e₁, fun e hee t ht h1 h2 =>
    hCM e t (hee |> fun h => he e h t ht h1 h2)⟩

section
variable {k : Fld} [NumberField k]

lemma one_le_q (w : RamanujanSelberg.Pl k) : (1 : ℝ) ≤ RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  have h : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

end

lemma one_le_X {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower k) (e : ℕ) : 1 ≤ Tw.X e := by
  unfold Tower.X Tower.T
  apply one_le_pow₀
  calc (1 : ℝ) = ∏ _w ∈ Tw.Sd, (1 : ℝ) := by simp
    _ ≤ ∏ w ∈ Tw.Sd, RamanujanSelberg.q w ^ e :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun w _ => one_le_pow₀ (one_le_q w)

theorem of_nodes (hEnt : EntirenessOfAnalyticInputs) (hBnd : EulerProductBoundOfInputs) (hFE : FunctionalEquationOfInputs) : ArN := by
  intro hT hM hGW hMS hCT hE2 hA12 k k' L K _ _ _ _ hS T Tw hB hd
  obtain ⟨e1, h1⟩ := hEnt hT hM hGW hMS hCT hE2 hA12 k k' L K hS T Tw hB hd
  obtain ⟨A₁, e2, h2⟩ := hBnd hT hM hGW hMS hCT hE2 hA12 k k' L K hS T Tw hB hd
  obtain ⟨Gs, J₀, ϑ, κ, qmax, hGs, hϑ, e3, h3⟩ := hFE hT hM hGW hMS hCT hE2 hA12 k k' L K hS T Tw hB hd
  refine ⟨Gs, J₀, ϑ, A₁, κ, qmax, hGs, hϑ, max e1 (max e2 e3), ?_⟩
  intro e he t ht hb1 hb2
  have hm : IsMemberWithWeakBaseChange hS Tw e t := ⟨ht, hb1, hb2⟩
  have he1 : e ≥ e1 := le_trans (le_max_left _ _) he
  have he2 : e ≥ e2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) he
  have he3 : e ≥ e3 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) he
  obtain ⟨G, hGd, hGL⟩ := h1 e he1 t hm
  obtain ⟨hA, hgr⟩ := h2 e he2 t hm G hGd hGL
  obtain ⟨Q, μ, J, α, qq, ω, hμ, hQ1, hQX, hJ, hqq, hqm, hα, hω, hF⟩ := h3 e he3 t hm G hGd hGL
  exact ⟨G, Q, μ, J, α, qq, ω, hGd, hGL, hA, hgr, hμ, hQ1, one_le_X _ e, hQX, hJ, hqq, hqm, hα, hω, hF⟩

end ArtinGaloisProofs.a13
