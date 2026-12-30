import Gln.ArtinConjecture.GaloisFields.LFunctions.LowRankTerms.PolydiscWeight
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.ResidueExpansion
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowRankBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl

def c0 : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-2 : ℝ)

theorem int_one : Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)
  simpa [Real.norm_eq_abs] using this

theorem c0_nonneg : 0 ≤ c0 := integral_nonneg fun t => Real.rpow_nonneg (by positivity) _

theorem free_int {ι : Type} [Fintype ι] (f : (ι → ℝ) → ℂ) (Q : ℝ)
    (hf : ∀ t, ‖f t‖ ≤ Q * ∏ a, (1 + |t a|) ^ (-2 : ℝ)) : ‖∫ t, f t‖ ≤ Q * c0 ^ Fintype.card ι := by
  have hint : Integrable (fun t : ι → ℝ => ∏ a, (1 + |t a|) ^ (-2 : ℝ)) :=
    Integrable.fintype_prod (f := fun _ t => (1 + |t|) ^ (-2 : ℝ)) (μ := fun _ => volume) fun _ => int_one
  refine (norm_integral_le_of_norm_le (hint.const_mul Q) (Filter.Eventually.of_forall hf)).trans_eq ?_
  rw [integral_const_mul, integral_fintype_prod_volume_eq_pow (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ))]
  rfl

def uμ {m k₀ : ℕ} (μ : Fin m → Option (Fin k₀)) (p : Fin k₀ → ℂ) (κ' : ℝ) (t : {a // μ a = none} → ℝ) :
    Fin m → ℂ := fun a =>
  if h : μ a = none then (κ' : ℂ) + t ⟨a, h⟩ * I else p ((μ a).get (Option.ne_none_iff_isSome.1 h))

theorem den_ge {m k₀ : ℕ} (E : Fin m → Fin k₀ → Prop) (p : Fin k₀ → ℂ) (κ' d : ℝ) (hd1 : d ≤ 1) (hd : 0 ≤ d)
    (hre : ∀ b, d ≤ (p b).re - κ') (hsep : ∀ b b', b ≠ b' → d ≤ ‖p b - p b'‖)
    (μ : Fin m → Option (Fin k₀)) (t : {a // μ a = none} → ℝ) :
    d ^ (m * k₀) ≤ ‖∏ a, ∏ b, if E a b ∧ μ a ≠ some b then uμ μ p κ' t a - p b else 1‖ := by
  rw [norm_prod]
  have : d ^ (m * k₀) = ∏ _a : Fin m, ∏ _b : Fin k₀, d := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [this]
  refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => hd) fun a _ => ?_
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => hd) fun b _ => ?_
  split_ifs with h
  · by_cases hμ : μ a = none
    · have hu : uμ μ p κ' t a = (κ' : ℂ) + t ⟨a, hμ⟩ * I := by simp [uμ, hμ]
      rw [hu]
      refine (hre b).trans ((le_abs_self _).trans ?_)
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      simp [abs_sub_comm]
    · obtain ⟨b₀, hb₀⟩ := Option.ne_none_iff_exists'.1 hμ
      have hu : uμ μ p κ' t a = p b₀ := by simp [uμ, hb₀]
      rw [hu]
      refine hsep b₀ b fun hbb => h.2 ?_
      rw [hb₀, hbb]
  · simpa using hd1

theorem res_core (hRE : ResExp2) (m k₀ : ℕ) (E : Fin m → Fin k₀ → Prop) (p : Fin k₀ → ℂ) (κ' κ A : ℝ)
    (Ψ : (Fin m → ℂ) → ℂ) (hinj : Function.Injective p) (hκ : κ' ≤ κ) (hpre : ∀ b, κ' < (p b).re ∧ (p b).re < κ)
    (hU : ∃ U : Set (Fin m → ℂ), IsOpen U ∧ {u | ∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ} ⊆ U ∧ DifferentiableOn ℂ Ψ U)
    (hA : ∀ u : Fin m → ℂ, (∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ) → ‖Ψ u‖ ≤ A * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ))
    (d Q : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) (hQ : 0 ≤ Q)
    (hre : ∀ b, d ≤ (p b).re - κ') (hsep : ∀ b b', b ≠ b' → d ≤ ‖p b - p b'‖)
    (hzero : ∀ μ : Fin m → Option (Fin k₀), (∀ a b, μ a = some b → E a b) →
      ¬ (∀ a a', μ a = μ a' → (μ a).isSome → a = a') → ∀ t, Ψ (uμ μ p κ' t) = 0)
    (hval : ∀ μ : Fin m → Option (Fin k₀), (∀ a b, μ a = some b → E a b) →
      (∀ a a', μ a = μ a' → (μ a).isSome → a = a') → ∀ t : {a // μ a = none} → ℝ,
      ‖Ψ (uμ μ p κ' t)‖ ≤ Q * ∏ a : {a // μ a = none}, (1 + |t a|) ^ (-2 : ℝ)) :
    ‖∫ t : Fin m → ℝ, Ψ (fun a => (κ : ℂ) + t a * I) / ∏ a, ∏ b, (if E a b then (κ : ℂ) + t a * I - p b else 1)‖ ≤
      ((k₀ + 1) ^ m : ℕ) * ((2 * Real.pi) ^ m * max c0 1 ^ m * (1 / d) ^ (m * k₀) * Q) := by
  rw [hRE m k₀ E p κ' κ A Ψ hinj hκ hpre hU hA]
  refine (norm_sum_le _ _).trans ?_
  have hcard : ((k₀ + 1) ^ m : ℕ) = Fintype.card (Fin m → Option (Fin k₀)) := by simp
  rw [hcard, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun μ _ => ?_
  have h2π : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  have hB0 : 0 ≤ (2 * Real.pi) ^ m * max c0 1 ^ m * (1 / d) ^ (m * k₀) * Q := by positivity
  split_ifs with hE
  swap
  · simpa using hB0
  rw [norm_mul, norm_pow]
  have hn2π : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  rw [hn2π]
  have hk : (Finset.univ.filter fun a => (μ a).isSome).card ≤ m := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun a => (μ a).isSome = true)
  have hpow : (2 * Real.pi) ^ (Finset.univ.filter fun a => (μ a).isSome).card ≤ (2 * Real.pi) ^ m :=
    pow_le_pow_right₀ h2π hk
  have hint : ‖∫ t : {a // μ a = none} → ℝ, (fun u : Fin m → ℂ => Ψ u / ∏ a, ∏ b,
        if E a b ∧ μ a ≠ some b then u a - p b else 1) (uμ μ p κ' t)‖ ≤
      (1 / d) ^ (m * k₀) * Q * c0 ^ Fintype.card {a // μ a = none} := by
    refine free_int _ _ fun t => ?_
    dsimp only
    rw [norm_div]
    have hden := den_ge E p κ' d hd1 hd.le hre hsep μ t
    have hdpos : 0 < d ^ (m * k₀) := pow_pos hd _
    by_cases hI : ∀ a a', μ a = μ a' → (μ a).isSome → a = a'
    · have hv := hval μ hE hI t
      have hprod : 0 ≤ ∏ a : {a // μ a = none}, (1 + |t a|) ^ (-2 : ℝ) :=
        Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _
      rw [div_le_iff₀ (hdpos.trans_le hden)]
      calc ‖Ψ (uμ μ p κ' t)‖ ≤ Q * ∏ a : {a // μ a = none}, (1 + |t a|) ^ (-2 : ℝ) := hv
        _ = (1 / d) ^ (m * k₀) * Q * (∏ a : {a // μ a = none}, (1 + |t a|) ^ (-2 : ℝ)) * d ^ (m * k₀) := by
            rw [one_div, inv_pow]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
    · rw [hzero μ hE hI t, norm_zero, zero_div]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)
  have hc : c0 ^ Fintype.card {a // μ a = none} ≤ max c0 1 ^ m := by
    calc c0 ^ Fintype.card {a // μ a = none} ≤ max c0 1 ^ Fintype.card {a // μ a = none} :=
          pow_le_pow_left₀ c0_nonneg (le_max_left _ _) _
      _ ≤ max c0 1 ^ m := pow_le_pow_right₀ (le_max_right _ _) (by simpa using Fintype.card_subtype_le (fun a : Fin m => μ a = none))
  have h1 : 0 ≤ (1 / d) ^ (m * k₀) * Q := by positivity
  calc (2 * Real.pi) ^ (Finset.univ.filter fun a => (μ a).isSome).card * ‖∫ t : {a // μ a = none} → ℝ,
        (fun u : Fin m → ℂ => Ψ u / ∏ a, ∏ b, if E a b ∧ μ a ≠ some b then u a - p b else 1) (uμ μ p κ' t)‖
      ≤ (2 * Real.pi) ^ m * ((1 / d) ^ (m * k₀) * Q * max c0 1 ^ m) :=
        mul_le_mul hpow (hint.trans (mul_le_mul_of_nonneg_left hc h1)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end ArtinGaloisProofs.LowRankBound
