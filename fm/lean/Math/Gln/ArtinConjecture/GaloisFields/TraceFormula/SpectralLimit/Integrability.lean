import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralLimit.AsaiFactor
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralLimit.LineShift
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSideMean
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem integrable_exp_neg_sq_div_two : Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 2)) := by
  have := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only; congr 1; ring

theorem tendsto_exp_neg_sq_div_two_cocompact : Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (cocompact ℝ) (𝓝 0) := by
  have := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / 2) (by norm_num) 0
  refine this.congr fun t => ?_
  simp only [Real.rpow_zero, one_mul]; congr 1; ring

theorem integrable_prod_exp_neg_sq_div_two {m : ℕ} : Integrable (fun t : Fin m → ℝ => ∏ a, Real.exp (-(t a) ^ 2 / 2)) := by
  have := Integrable.fintype_prod (f := fun (_ : Fin m) (s : ℝ) => Real.exp (-s ^ 2 / 2))
    (μ := fun _ => (volume : Measure ℝ)) (fun _ => integrable_exp_neg_sq_div_two)
  rw [← volume_pi] at this; exact this

theorem integrable_of_gauss {m : ℕ} (F : (Fin m → ℝ) → ℂ) (hF : AEStronglyMeasurable F volume) (K : ℝ)
    (hb : ∀ t, ‖F t‖ ≤ K * ∏ a, Real.exp (-(t a) ^ 2 / 2)) : Integrable F :=
  Integrable.mono' (integrable_prod_exp_neg_sq_div_two.const_mul K) hF (Filter.Eventually.of_forall hb)

theorem line_re {m : ℕ} (σ : ℝ) (t : Fin m → ℝ) (a : Fin m) : (line σ t a).re = σ := by simp [line]
theorem line_im {m : ℕ} (σ : ℝ) (t : Fin m → ℝ) (a : Fin m) : (line σ t a).im = t a := by simp [line]

theorem line_cont {m : ℕ} (σ : ℝ) : Continuous (fun t : Fin m → ℝ => line σ t) := by
  unfold line
  exact continuous_pi fun a => continuous_const.add ((continuous_ofReal.comp (continuous_apply a)).mul continuous_const)

theorem shift_gauss {m : ℕ} (F : (Fin m → ℂ) → ℂ) (lo hi δ K : ℝ) (hδ : 0 < δ)
    (hd : ∀ u : Fin m → ℂ, (∀ a, lo ≤ (u a).re ∧ (u a).re ≤ hi) → ∀ k,
      DifferentiableOn ℂ (fun z => F (Function.update u k z)) {z : ℂ | lo - δ < z.re ∧ z.re < hi + δ})
    (hc : ContinuousOn F {u | ∀ a, lo ≤ (u a).re ∧ (u a).re ≤ hi})
    (hb : ∀ u : Fin m → ℂ, (∀ a, lo ≤ (u a).re ∧ (u a).re ≤ hi) → ‖F u‖ ≤ K * ∏ a, Real.exp (-(u a).im ^ 2 / 2))
    (σ σ' : ℝ) (h1 : lo ≤ σ ∧ σ ≤ hi) (h2 : lo ≤ σ' ∧ σ' ≤ hi) :
    ∫ t, F (line σ t) = ∫ t, F (line σ' t) :=
  shift_box F lo hi δ K hδ (fun t => Real.exp (-t ^ 2 / 2)) integrable_exp_neg_sq_div_two tendsto_exp_neg_sq_div_two_cocompact hd hc hb σ σ' h1 h2

section poly
variable {m : ℕ}

theorem g0_diff (x : Fin m → ℂ) (u : Fin m → ℂ) (k : Fin m) :
    Differentiable ℂ fun z => g0 x (Function.update u k z) := by
  unfold g0
  refine Differentiable.mul ?_ ?_
  · refine Differentiable.fun_finsetProd fun a _ => Differentiable.fun_finsetProd fun b _ => ?_
    split_ifs
    · exact (differentiable_update_apply u k a).add (differentiable_update_apply u k b)
    · exact differentiable_const _
  · refine Differentiable.cexp (Differentiable.fun_sum fun a _ => ?_)
    exact ((differentiable_update_apply u k a).pow 2).add ((differentiable_const _).mul (differentiable_update_apply u k a))

theorem g0_cont (x : Fin m → ℂ) : Continuous (g0 x) := by
  unfold g0
  refine Continuous.mul ?_ ?_
  · refine continuous_finset_prod _ fun a _ => continuous_finset_prod _ fun b _ => ?_
    split_ifs
    · exact (continuous_apply a).add (continuous_apply b)
    · exact continuous_const
  · refine Continuous.cexp (continuous_finset_sum _ fun a _ => ?_)
    exact ((continuous_apply a).pow 2).add (continuous_const.mul (continuous_apply a))

def dif {α : Type*} [DecidableEq α] (π : Fin m → α) (u : Fin m → ℂ) : ℂ :=
  ∏ a, ∏ b, if a ≠ b ∧ π a = π b then u a - u b else 1

theorem dif_diff {α : Type*} [DecidableEq α] (π : Fin m → α) (u : Fin m → ℂ) (k : Fin m) :
    Differentiable ℂ fun z => dif π (Function.update u k z) := by
  unfold dif
  refine Differentiable.fun_finsetProd fun a _ => Differentiable.fun_finsetProd fun b _ => ?_
  split_ifs
  · exact (differentiable_update_apply u k a).sub (differentiable_update_apply u k b)
  · exact differentiable_const _

theorem dif_cont {α : Type*} [DecidableEq α] (π : Fin m → α) : Continuous (dif π) := by
  unfold dif
  refine continuous_finset_prod _ fun a _ => continuous_finset_prod _ fun b _ => ?_
  split_ifs
  · exact (continuous_apply a).sub (continuous_apply b)
  · exact continuous_const

theorem dif_fac {α : Type*} [DecidableEq α] (π : Fin m → α) (u : Fin m → ℂ) (a b : Fin m) :
    ‖(if a ≠ b ∧ π a = π b then u a - u b else 1 : ℂ)‖ ≤ (1 + ‖u a‖) * (1 + ‖u b‖) := by
  split_ifs
  · exact fac_sub _ _
  · exact fac_one _ _

end poly

theorem gen_shift {m : ℕ} {α : Type*} [DecidableEq α] (x : Fin m → ℂ) (π : Fin m → α) (h : Fin m → ℂ → ℂ) (E : (Fin m → ℂ) → ℂ)
    (lo hi δ : ℝ) (hδ : 0 < δ) (hlh : lo ≤ hi)
    (hhd : ∀ a, DifferentiableOn ℂ (h a) {z : ℂ | lo - δ < z.re ∧ z.re < hi + δ})
    (Ch : ℝ) (N : ℕ) (hhb : ∀ a z, lo ≤ z.re → z.re ≤ hi → ‖h a z‖ ≤ Ch * (1 + |z.im|) ^ N)
    (hEc : ContinuousOn E {u | ∀ a, lo ≤ (u a).re ∧ (u a).re ≤ hi})
    (hEd : ∀ u : Fin m → ℂ, (∀ a, lo ≤ (u a).re ∧ (u a).re ≤ hi) → ∀ k,
      DifferentiableOn ℂ (fun z => E (Function.update u k z)) {z : ℂ | lo - δ < z.re ∧ z.re < hi + δ})
    (CE : ℝ) (hEb : ∀ u : Fin m → ℂ, (∀ a, lo ≤ (u a).re ∧ (u a).re ≤ hi) → ‖E u‖ ≤ CE)
    (σ σ' : ℝ) (h1 : lo ≤ σ ∧ σ ≤ hi) (h2 : lo ≤ σ' ∧ σ' ≤ hi) :
    ∫ t, g0 x (line σ t) * dif π (line σ t) * (∏ a, h a (line σ t a)) * E (line σ t) =
      ∫ t, g0 x (line σ' t) * dif π (line σ' t) * (∏ a, h a (line σ' t a)) * E (line σ' t) := by
  set B' : ℝ := max |lo| |hi|
  obtain ⟨Kg, hKg0, hKg⟩ := g0_bound x B' (le_max_of_le_left (abs_nonneg _)) N
  have hbox : ∀ z : ℂ, lo ≤ z.re → z.re ≤ hi → |z.re| ≤ B' := by
    intro z h1 h2; rw [abs_le]; constructor
    · have := neg_abs_le lo; have := le_max_left |lo| |hi|; linarith
    · have := le_abs_self hi; have := le_max_right |lo| |hi|; linarith
  have hCh : 0 ≤ Ch ∨ m = 0 := by
    by_cases hm : m = 0
    · exact Or.inr hm
    · left
      have := hhb ⟨0, by omega⟩ (lo : ℂ) (by simp) (by simpa using hlh)
      have h0 : 0 ≤ Ch * (1 + |((lo : ℝ) : ℂ).im|) ^ N := (norm_nonneg _).trans this
      simp at h0; exact h0
  refine shift_gauss (fun u => g0 x u * dif π u * (∏ a, h a (u a)) * E u) lo hi δ (Kg * |Ch| ^ m * max CE 0) hδ
    ?_ ?_ ?_ σ σ' h1 h2
  · intro u hu k
    have hgk : DifferentiableOn ℂ (fun z => ∏ a, h a (Function.update u k z a))
        {z : ℂ | lo - δ < z.re ∧ z.re < hi + δ} := by
      refine DifferentiableOn.fun_finsetProd fun a _ => ?_
      rcases eq_or_ne a k with rfl | ha
      · simpa using hhd a
      · simp only [Function.update_of_ne ha]; exact differentiableOn_const _
    exact ((((g0_diff x u k).differentiableOn).mul (dif_diff π u k).differentiableOn).mul hgk).mul (hEd u hu k)
  · refine ContinuousOn.mul (ContinuousOn.mul ((g0_cont x).continuousOn.mul (dif_cont π).continuousOn) ?_) hEc
    refine continuousOn_finset_prod _ fun a _ => ?_
    have hca : ContinuousOn (h a) {z : ℂ | lo ≤ z.re ∧ z.re ≤ hi} :=
      (hhd a).continuousOn.mono fun z (hz : lo ≤ z.re ∧ z.re ≤ hi) => ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact hca.comp (continuous_apply a).continuousOn (fun u hu => hu a)
  · intro u hu
    have hre : ∀ a, |(u a).re| ≤ B' := fun a => hbox _ (hu a).1 (hu a).2
    have hg := hKg (fun a b => if a ≠ b ∧ π a = π b then u a - u b else 1) u (dif_fac π u) hre
    have hp : ‖∏ a, h a (u a)‖ ≤ |Ch| ^ m * ∏ a, (1 + |(u a).im|) ^ N := by
      rw [norm_prod]
      calc ∏ a, ‖h a (u a)‖ ≤ ∏ a, (|Ch| * (1 + |(u a).im|) ^ N) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ =>
              (hhb a (u a) (hu a).1 (hu a).2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
        _ = |Ch| ^ m * ∏ a, (1 + |(u a).im|) ^ N := by rw [Finset.prod_mul_distrib]; simp
    have hE := (hEb u hu).trans (le_max_left CE 0)
    rw [norm_mul, norm_mul, norm_mul]
    unfold dif
    calc ‖g0 x u‖ * ‖∏ a, ∏ b, (if a ≠ b ∧ π a = π b then u a - u b else 1 : ℂ)‖ * ‖∏ a, h a (u a)‖ * ‖E u‖
        ≤ ‖g0 x u‖ * ‖∏ a, ∏ b, (if a ≠ b ∧ π a = π b then u a - u b else 1 : ℂ)‖ *
          (|Ch| ^ m * ∏ a, (1 + |(u a).im|) ^ N) * max CE 0 := by gcongr
      _ = (‖g0 x u‖ * ‖∏ a, ∏ b, (if a ≠ b ∧ π a = π b then u a - u b else 1 : ℂ)‖ *
          ∏ a, (1 + |(u a).im|) ^ N) * (|Ch| ^ m * max CE 0) := by ring
      _ ≤ (Kg * ∏ a, Real.exp (-(u a).im ^ 2 / 2)) * (|Ch| ^ m * max CE 0) :=
          mul_le_mul_of_nonneg_right hg (by positivity)
      _ = _ := by ring

theorem gen_props {m : ℕ} {α : Type*} [DecidableEq α] (x : Fin m → ℂ) (π : Fin m → α) (h : Fin m → ℂ → ℂ) (E : (Fin m → ℂ) → ℂ)
    (lo hi δ : ℝ) (hδ : 0 < δ) (hlh : lo ≤ hi)
    (hhd : ∀ a, DifferentiableOn ℂ (h a) {z : ℂ | lo - δ < z.re ∧ z.re < hi + δ})
    (Ch : ℝ) (N : ℕ) (hhb : ∀ a z, lo ≤ z.re → z.re ≤ hi → ‖h a z‖ ≤ Ch * (1 + |z.im|) ^ N)
    (hEc : ContinuousOn E {u | ∀ a, lo ≤ (u a).re ∧ (u a).re ≤ hi})
    (CE : ℝ) (hEb : ∀ u : Fin m → ℂ, (∀ a, lo ≤ (u a).re ∧ (u a).re ≤ hi) → ‖E u‖ ≤ CE)
    (σ : ℝ) (h1 : lo ≤ σ ∧ σ ≤ hi) :
    (∃ K, ∀ t : Fin m → ℝ, ‖g0 x (line σ t) * dif π (line σ t) * (∏ a, h a (line σ t a)) * E (line σ t)‖ ≤
      K * ∏ a, Real.exp (-(t a) ^ 2 / 2)) ∧
    Integrable (fun t : Fin m → ℝ => g0 x (line σ t) * dif π (line σ t) * (∏ a, h a (line σ t a)) * E (line σ t)) := by
  set B' : ℝ := max |lo| |hi|
  obtain ⟨Kg, hKg0, hKg⟩ := g0_bound x B' (le_max_of_le_left (abs_nonneg _)) N
  have hbox : ∀ z : ℂ, lo ≤ z.re → z.re ≤ hi → |z.re| ≤ B' := by
    intro z h1 h2; rw [abs_le]; constructor
    · have := neg_abs_le lo; have := le_max_left |lo| |hi|; linarith
    · have := le_abs_self hi; have := le_max_right |lo| |hi|; linarith
  have hlu : ∀ t : Fin m → ℝ, ∀ a, lo ≤ (line σ t a).re ∧ (line σ t a).re ≤ hi := by
    intro t a; rw [line_re]; exact h1
  have hK : ∀ t : Fin m → ℝ, ‖g0 x (line σ t) * dif π (line σ t) * (∏ a, h a (line σ t a)) * E (line σ t)‖ ≤
      (Kg * |Ch| ^ m * max CE 0) * ∏ a, Real.exp (-(t a) ^ 2 / 2) := by
    intro t
    set u := line σ t
    have hu := hlu t
    have hre : ∀ a, |(u a).re| ≤ B' := fun a => hbox _ (hu a).1 (hu a).2
    have hg := hKg (fun a b => if a ≠ b ∧ π a = π b then u a - u b else 1) u (dif_fac π u) hre
    have hp : ‖∏ a, h a (u a)‖ ≤ |Ch| ^ m * ∏ a, (1 + |(u a).im|) ^ N := by
      rw [norm_prod]
      calc ∏ a, ‖h a (u a)‖ ≤ ∏ a, (|Ch| * (1 + |(u a).im|) ^ N) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a _ =>
              (hhb a (u a) (hu a).1 (hu a).2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
        _ = |Ch| ^ m * ∏ a, (1 + |(u a).im|) ^ N := by rw [Finset.prod_mul_distrib]; simp
    have hE := (hEb u hu).trans (le_max_left CE 0)
    have him : ∀ a, (u a).im = t a := fun a => line_im σ t a
    rw [norm_mul, norm_mul, norm_mul]
    unfold dif
    calc ‖g0 x u‖ * ‖∏ a, ∏ b, (if a ≠ b ∧ π a = π b then u a - u b else 1 : ℂ)‖ * ‖∏ a, h a (u a)‖ * ‖E u‖
        ≤ ‖g0 x u‖ * ‖∏ a, ∏ b, (if a ≠ b ∧ π a = π b then u a - u b else 1 : ℂ)‖ *
          (|Ch| ^ m * ∏ a, (1 + |(u a).im|) ^ N) * max CE 0 := by gcongr
      _ = (‖g0 x u‖ * ‖∏ a, ∏ b, (if a ≠ b ∧ π a = π b then u a - u b else 1 : ℂ)‖ *
          ∏ a, (1 + |(u a).im|) ^ N) * (|Ch| ^ m * max CE 0) := by ring
      _ ≤ (Kg * ∏ a, Real.exp (-(u a).im ^ 2 / 2)) * (|Ch| ^ m * max CE 0) :=
          mul_le_mul_of_nonneg_right hg (by positivity)
      _ = _ := by simp only [him]; ring
  refine ⟨⟨_, hK⟩, integrable_of_gauss _ ?_ _ hK⟩
  have hc : ContinuousOn (fun u : Fin m → ℂ => g0 x u * dif π u * (∏ a, h a (u a)) * E u)
      {u | ∀ a, lo ≤ (u a).re ∧ (u a).re ≤ hi} := by
    refine ContinuousOn.mul (ContinuousOn.mul ((g0_cont x).continuousOn.mul (dif_cont π).continuousOn) ?_) hEc
    refine continuousOn_finset_prod _ fun a _ => ?_
    have hca : ContinuousOn (h a) {z : ℂ | lo ≤ z.re ∧ z.re ≤ hi} :=
      (hhd a).continuousOn.mono fun z (hz : lo ≤ z.re ∧ z.re ≤ hi) => ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact hca.comp (continuous_apply a).continuousOn (fun u hu => hu a)
  exact (hc.comp_continuous (line_cont σ) hlu).aestronglyMeasurable

end ArtinGaloisProofs.SpectralSideMean
