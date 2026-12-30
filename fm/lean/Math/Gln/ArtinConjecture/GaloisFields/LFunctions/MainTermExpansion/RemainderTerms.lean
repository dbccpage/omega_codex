import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTermExpansion.Defs
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis

theorem inv_sq_le (x : ℝ) : (1 + |x|) ^ (-2 : ℝ) ≤ (1 + x ^ 2)⁻¹ := by
  have h1 : 0 < 1 + |x| := by positivity
  rw [Real.rpow_neg h1.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  apply inv_anti₀ (by positivity)
  nlinarith [abs_nonneg x, sq_abs x]

theorem rest_den {m k₀ : ℕ} (E : Fin m → Fin k₀ → Prop) (p : Fin k₀ → ℂ) (κ' ρ : ℝ) (μ : Fin m → Option (Fin k₀))
    (hρ : 0 < ρ) (hsep : ∀ b b', b ≠ b' → ρ ≤ ‖p b - p b'‖) (hre : ∀ b, κ' + ρ ≤ (p b).re)
    (v : Fin m → ℂ) (hv : ∀ a, (μ a = none → (v a).re = κ') ∧ ∀ b, μ a = some b → v a = p b) :
    (min 1 ρ) ^ (m * k₀) ≤ ‖∏ a, ∏ b, (if E a b ∧ μ a ≠ some b then v a - p b else 1)‖ := by
  rw [norm_prod]
  have hm : (min 1 ρ) ^ (m * k₀) = ∏ a : Fin m, ∏ b : Fin k₀, min 1 ρ := by
    simp [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
  rw [hm]
  refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => le_min zero_le_one hρ.le) fun a _ => ?_
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => le_min zero_le_one hρ.le) fun b _ => ?_
  split_ifs with h
  · rcases hμ : μ a with _ | b₀
    · have h1 := Complex.abs_re_le_norm (v a - p b)
      rw [Complex.sub_re, (hv a).1 hμ] at h1
      have h2 := hre b
      have : ρ ≤ |κ' - (p b).re| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      exact le_trans (min_le_right _ _) (this.trans h1)
    · rw [(hv a).2 b₀ hμ]
      have hb : b₀ ≠ b := fun e => h.2 (by rw [hμ, e])
      exact le_trans (min_le_right _ _) (hsep b₀ b hb)
  · simp

end ArtinGaloisProofs.ResidueExpansionBound

namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis

theorem unmatchedResidueSmall_holds : UnmatchedResidueSmall := by
  intro m k₀ E p κ' σ κ A X ρ rk Ψ μ hX hρ hA hrk hκ'σ hσκ hsep hre hbd hvan hc hQ
  have hX0 : 0 < X := by linarith
  set D : ℝ := max 1 ρ⁻¹ with hD
  have hD0 : 0 ≤ D := le_trans zero_le_one (le_max_left _ _)
  have hdpos : 0 < min 1 ρ := lt_min one_pos hρ
  have hDm : D = (min 1 ρ)⁻¹ := by
    rcases le_total 1 ρ with h | h
    · rw [min_eq_left h, inv_one, hD, max_eq_left (inv_le_one_of_one_le₀ h)]
    · rw [min_eq_right h, hD, max_eq_right ((one_le_inv₀ hρ).2 h)]
  set Ee : ℝ := (∑ a, rk a) * σ - (σ - κ') with hEe
  have hXE : 0 ≤ X ^ Ee := Real.rpow_nonneg hX0.le _
  have hRHS : 0 ≤ (4 * Real.pi) ^ m * D ^ (m * k₀) * A * X ^ Ee := by positivity
  let u : ({a // μ a = none} → ℝ) → Fin m → ℂ := fun t a =>
    if h : μ a = none then (κ' : ℂ) + t ⟨a, h⟩ * I else p ((μ a).get (Option.ne_none_iff_isSome.1 h))
  have hu1 : ∀ t a (h : μ a = none), u t a = (κ' : ℂ) + t ⟨a, h⟩ * I := fun t a h => by simp only [u, dif_pos h]
  have hu2 : ∀ t a b, μ a = some b → u t a = p b := fun t a b h => by
    simp only [u, h, reduceCtorEq, ↓reduceDIte, Option.get_some]
  show ‖(2 * Real.pi : ℂ) ^ (Finset.univ.filter fun a => (μ a).isSome).card *
      ∫ t : {a // μ a = none} → ℝ, Ψ (u t) / ∏ a, ∏ b, (if E a b ∧ μ a ≠ some b then u t a - p b else 1)‖ ≤ _
  by_cases hcol : ∃ a a' b, a ≠ a' ∧ μ a = some b ∧ μ a' = some b
  · obtain ⟨a, a', b, haa', hab, ha'b⟩ := hcol
    have h0 : (fun t => Ψ (u t) / ∏ a, ∏ b, (if E a b ∧ μ a ≠ some b then u t a - p b else 1)) = fun _ => 0 := by
      funext t
      rw [hvan (u t) a a' b haa' (hc a b hab) (hc a' b ha'b) ((hu2 t a b hab).trans (hu2 t a' b ha'b).symm), zero_div]
    rw [h0, integral_zero, mul_zero, norm_zero]
    exact hRHS
  · obtain ⟨a₀, ha₀⟩ : ∃ a₀, μ a₀ = none := by
      by_contra hnf
      push_neg at hnf
      apply hQ
      refine ⟨fun a => Option.isSome_iff_ne_none.2 (hnf a), fun a a' h => ?_⟩
      by_contra hne
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hnf a)
      exact hcol ⟨a, a', b, hne, hb, h ▸ hb⟩
    have hstrip : ∀ t a, κ' ≤ (u t a).re ∧ (u t a).re ≤ κ := by
      intro t a
      rcases hμ : μ a with _ | b
      · rw [hu1 t a hμ]; simp; linarith
      · rw [hu2 t a b hμ]; exact ⟨by linarith [(hre b).1, hρ], by linarith [(hre b).2]⟩
    have hreσ : ∀ t a, (u t a).re ≤ σ := by
      intro t a
      rcases hμ : μ a with _ | b
      · rw [hu1 t a hμ]; simp; linarith
      · rw [hu2 t a b hμ]; exact (hre b).2
    have hexp : ∀ t, ∑ a, rk a * (u t a).re ≤ Ee := by
      intro t
      have h1 : (u t a₀).re = κ' := by rw [hu1 t a₀ ha₀]; simp
      have h2 : ∑ a ∈ Finset.univ.erase a₀, rk a * (u t a).re ≤ ∑ a ∈ Finset.univ.erase a₀, rk a * σ :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hreσ t a) (by linarith [hrk a])
      have e1 := Finset.add_sum_erase Finset.univ (fun a => rk a * (u t a).re) (Finset.mem_univ a₀)
      have e2 := Finset.add_sum_erase Finset.univ (fun a => rk a * σ) (Finset.mem_univ a₀)
      have e3 : (∑ a, rk a) * σ = ∑ a, rk a * σ := Finset.sum_mul _ _ _
      rw [hEe, e3, ← e1, ← e2, h1]
      nlinarith [hrk a₀]
    have hIm : ∀ t, ∏ a, (1 + |(u t a).im|) ^ (-2 : ℝ) ≤ ∏ f : {a // μ a = none}, (1 + (t f) ^ 2)⁻¹ := by
      intro t
      have hg0 : ∀ a, 0 ≤ (1 + |(u t a).im|) ^ (-2 : ℝ) := fun a => by positivity
      have hg1 : ∀ a, (1 + |(u t a).im|) ^ (-2 : ℝ) ≤ 1 := fun a =>
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (u t a).im]) (by norm_num)
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a => μ a = none)]
      have h1 : ∏ a ∈ Finset.univ.filter (fun a => ¬ μ a = none), (1 + |(u t a).im|) ^ (-2 : ℝ) ≤ 1 :=
        Finset.prod_le_one₀ (fun a _ => hg0 a) (fun a _ => hg1 a)
      have h2 : ∏ a ∈ Finset.univ.filter (fun a => μ a = none), (1 + |(u t a).im|) ^ (-2 : ℝ) =
          ∏ f : {a // μ a = none}, (1 + |(u t f.1).im|) ^ (-2 : ℝ) :=
        Finset.prod_subtype _ (fun a => by simp) _
      have h3 : ∏ f : {a // μ a = none}, (1 + |(u t f.1).im|) ^ (-2 : ℝ) ≤ ∏ f : {a // μ a = none}, (1 + (t f) ^ 2)⁻¹ := by
        refine Finset.prod_le_prod₀ (fun f _ => by positivity) fun f _ => ?_
        have : (u t f.1).im = t f := by rw [hu1 t f.1 f.2]; simp
        rw [this]; exact inv_sq_le _
      have h4 : 0 ≤ ∏ a ∈ Finset.univ.filter (fun a => μ a = none), (1 + |(u t a).im|) ^ (-2 : ℝ) :=
        Finset.prod_nonneg fun a _ => hg0 a
      calc (∏ a ∈ Finset.univ.filter (fun a => μ a = none), (1 + |(u t a).im|) ^ (-2 : ℝ)) *
            ∏ a ∈ Finset.univ.filter (fun a => ¬ μ a = none), (1 + |(u t a).im|) ^ (-2 : ℝ)
          ≤ (∏ a ∈ Finset.univ.filter (fun a => μ a = none), (1 + |(u t a).im|) ^ (-2 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left h1 h4
        _ ≤ _ := by rw [mul_one, h2]; exact h3
    have hpt : ∀ t, ‖Ψ (u t) / ∏ a, ∏ b, (if E a b ∧ μ a ≠ some b then u t a - p b else 1)‖ ≤
        (D ^ (m * k₀) * A * X ^ Ee) * ∏ f : {a // μ a = none}, (1 + (t f) ^ 2)⁻¹ := by
      intro t
      have hden := rest_den E p κ' ρ μ hρ hsep (fun b => (hre b).1) (u t)
        (fun a => ⟨fun h => by rw [hu1 t a h]; simp, fun b h => hu2 t a b h⟩)
      have hdp : 0 < ‖∏ a, ∏ b, (if E a b ∧ μ a ≠ some b then u t a - p b else 1)‖ :=
        lt_of_lt_of_le (pow_pos hdpos _) hden
      rw [norm_div, div_le_iff₀ hdp]
      have hΨ := hbd (u t) (hstrip t)
      have hXe : X ^ (∑ a, rk a * (u t a).re) ≤ X ^ Ee := Real.rpow_le_rpow_of_exponent_le hX (hexp t)
      have hP : 0 ≤ ∏ f : {a // μ a = none}, (1 + (t f) ^ 2)⁻¹ := Finset.prod_nonneg fun _ _ => by positivity
      have hΨ' : ‖Ψ (u t)‖ ≤ A * X ^ Ee * ∏ f : {a // μ a = none}, (1 + (t f) ^ 2)⁻¹ :=
        hΨ.trans (mul_le_mul (mul_le_mul_of_nonneg_left hXe hA) (hIm t) (Finset.prod_nonneg fun _ _ => by positivity)
          (by positivity))
      have hDd : 1 ≤ D ^ (m * k₀) * ‖∏ a, ∏ b, (if E a b ∧ μ a ≠ some b then u t a - p b else 1)‖ := by
        rw [hDm, inv_pow]
        rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos hdpos _), one_mul]
        exact hden
      calc ‖Ψ (u t)‖ ≤ A * X ^ Ee * ∏ f : {a // μ a = none}, (1 + (t f) ^ 2)⁻¹ := hΨ'
        _ ≤ (A * X ^ Ee * ∏ f : {a // μ a = none}, (1 + (t f) ^ 2)⁻¹) *
            (D ^ (m * k₀) * ‖∏ a, ∏ b, (if E a b ∧ μ a ≠ some b then u t a - p b else 1)‖) :=
            le_mul_of_one_le_right (by positivity) hDd
        _ = _ := by ring
    have hint : Integrable (fun t : {a // μ a = none} → ℝ =>
        (D ^ (m * k₀) * A * X ^ Ee) * ∏ f : {a // μ a = none}, (1 + (t f) ^ 2)⁻¹) := by
      refine Integrable.const_mul ?_ _
      exact Integrable.fintype_prod (f := fun _ x => (1 + x ^ 2)⁻¹) (μ := fun _ => volume)
        (fun _ => integrable_inv_one_add_sq)
    have hI := norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hpt)
    rw [integral_const_mul, integral_fintype_prod_volume_eq_pow (f := fun x : ℝ => (1 + x ^ 2)⁻¹),
      integral_univ_inv_one_add_sq] at hI
    have hcard : (Finset.univ.filter fun a => (μ a).isSome).card + Fintype.card {a // μ a = none} = m := by
      rw [Fintype.card_subtype]
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (fun a => (μ a).isSome = true)
      simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at this
      exact this
    rw [norm_mul, norm_pow]
    have h2π : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    rw [h2π]
    have hpi : (2 * Real.pi) ^ (Finset.univ.filter fun a => (μ a).isSome).card * Real.pi ^ Fintype.card {a // μ a = none}
        ≤ (4 * Real.pi) ^ m := by
      have e4 : (4 * Real.pi) ^ m = (4 * Real.pi) ^ (Finset.univ.filter fun a => (μ a).isSome).card *
          (4 * Real.pi) ^ Fintype.card {a // μ a = none} := by rw [← pow_add, hcard]
      rw [e4]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_pos]) _)
        (pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_pos]) _) (by positivity) (by positivity)
    calc (2 * Real.pi) ^ (Finset.univ.filter fun a => (μ a).isSome).card *
          ‖∫ t : {a // μ a = none} → ℝ, Ψ (u t) / ∏ a, ∏ b, (if E a b ∧ μ a ≠ some b then u t a - p b else 1)‖
        ≤ (2 * Real.pi) ^ (Finset.univ.filter fun a => (μ a).isSome).card *
          (D ^ (m * k₀) * A * X ^ Ee * Real.pi ^ Fintype.card {a // μ a = none}) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
      _ = ((2 * Real.pi) ^ (Finset.univ.filter fun a => (μ a).isSome).card * Real.pi ^ Fintype.card {a // μ a = none}) *
          (D ^ (m * k₀) * A * X ^ Ee) := by ring
      _ ≤ (4 * Real.pi) ^ m * (D ^ (m * k₀) * A * X ^ Ee) := mul_le_mul_of_nonneg_right hpi (by positivity)
      _ = _ := by ring

end ArtinGaloisProofs.ResidueExpansionBound
