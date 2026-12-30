import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.CutoffOperators
import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.SmoothBump
set_option autoImplicit false
open MeasureTheory Complex Real
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate
open ArtinGalois.AW ArtinGalois.A9

def IsExponentialSumOnLine {α : Type} (σ : ℝ) (s : Finset α) (ν : α → ℝ) (f : α → ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, u.re = σ → F u = ∑ a ∈ s, f a * exp (-((ν a : ℂ) * u))

lemma cutoffOperator_eq_sum_exp (η : ℝ → ℂ) (hint : Integrable (fun θ : ℝ => hat η (θ * I)))
    (hinv : ∀ ν : ℝ, ∫ θ : ℝ, exp (-((ν : ℂ) * (θ * I))) * hat η (θ * I) = 2 * π * η ν)
    {α : Type} (σ : ℝ) (s : Finset α) (ν : α → ℝ) (f : α → ℂ) (F : ℂ → ℂ) (hF : IsExponentialSumOnLine σ s ν f F)
    (u : ℂ) (hu : u.re = σ) : op η F u = ∑ a ∈ s, f a * η (ν a) * exp (-((ν a : ℂ) * u)) := by
  unfold op
  have e : (fun θ : ℝ => F (u + θ * I) * hat η (θ * I)) =
      fun θ : ℝ => ∑ a ∈ s, f a * exp (-((ν a : ℂ) * u)) * (exp (-((ν a : ℂ) * (θ * I))) * hat η (θ * I)) := by
    ext θ
    rw [hF _ (by simp [hu]), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_add, neg_add, Complex.exp_add]; ring
  rw [e, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, hinv (ν a)]
    have : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    field_simp
  · intro a _
    refine Integrable.const_mul ?_ _
    refine hint.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun θ => ?_)
    rw [Complex.norm_exp]
    simp

lemma isExponentialSumOnLine_cutoffOperator (η : ℝ → ℂ) (hint : Integrable (fun θ : ℝ => hat η (θ * I)))
    (hinv : ∀ ν : ℝ, ∫ θ : ℝ, exp (-((ν : ℂ) * (θ * I))) * hat η (θ * I) = 2 * π * η ν)
    {α : Type} (σ : ℝ) (s : Finset α) (ν : α → ℝ) (f : α → ℂ) (F : ℂ → ℂ) (hF : IsExponentialSumOnLine σ s ν f F) :
    IsExponentialSumOnLine σ s ν (fun a => f a * η (ν a)) (op η F) :=
  fun u hu => cutoffOperator_eq_sum_exp η hint hinv σ s ν f F hF u hu

lemma isExponentialSumOnLine_mul {α β : Type} (σ : ℝ) (s : Finset α) (ν : α → ℝ) (f : α → ℂ) (F : ℂ → ℂ)
    (t : Finset β) (ν' : β → ℝ) (g : β → ℂ) (G : ℂ → ℂ) (hF : IsExponentialSumOnLine σ s ν f F) (hG : IsExponentialSumOnLine σ t ν' g G) :
    IsExponentialSumOnLine σ (s ×ˢ t) (fun p => ν p.1 + ν' p.2) (fun p => f p.1 * g p.2) (fun u => F u * G u) := by
  intro u hu
  simp only
  rw [hF u hu, hG u hu, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  push_cast
  rw [add_mul, neg_add, Complex.exp_add]; ring

lemma norm_le_of_isExponentialSumOnLine {α : Type} (σ : ℝ) (s : Finset α) (ν : α → ℝ) (f : α → ℂ) (F : ℂ → ℂ) (hF : IsExponentialSumOnLine σ s ν f F)
    (A : ℝ) (hA : ∀ a ∈ s, |ν a| ≤ A) (u : ℂ) (hu : u.re = σ) :
    ‖F u‖ ≤ Real.exp (A * |σ|) * ∑ a ∈ s, ‖f a‖ := by
  rw [hF u hu, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [norm_mul, Complex.norm_exp, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have : (-((ν a : ℂ) * u)).re = -(ν a * σ) := by simp [hu]
  rw [this]
  have := hA a ha
  have h2 : |ν a * σ| ≤ A * |σ| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  linarith [neg_abs_le (ν a * σ)]

lemma grid_conv (hG : Grid) (n : ℕ) (hn : 1 ≤ n) (η : ℝ → ℂ) (hcd : ContDiff ℝ ∞ η)
    (hsupp : tsupport η ⊆ Set.Ioo (-π * n) (π * n))
    (hint : Integrable (fun θ : ℝ => hat η (θ * I)))
    (hinv : ∀ ν : ℝ, ∫ θ : ℝ, exp (-((ν : ℂ) * (θ * I))) * hat η (θ * I) = 2 * π * η ν)
    {α : Type} (σ : ℝ) (s : Finset α) (ν : α → ℝ) (f : α → ℂ) (F : ℂ → ℂ) (hF : IsExponentialSumOnLine σ s ν f F)
    (hs : ∀ a ∈ s, |ν a| < π * n) (u : ℂ) (hu : u.re = σ) :
    HasSum (fun k : ℤ => hat η (k / n * I) / (2 * π * n) * F (u + ((k : ℝ) / n : ℝ) * I)) (op η F u) := by
  rw [cutoffOperator_eq_sum_exp η hint hinv σ s ν f F hF u hu]
  have h : ∀ a ∈ s, HasSum (fun k : ℤ => f a * exp (-((ν a : ℂ) * u)) *
      (hat η (k / n * I) / (2 * π * n) * exp (-((ν a : ℂ) * (k / n * I))))) (f a * η (ν a) * exp (-((ν a : ℂ) * u))) := by
    intro a ha
    have := (hG n η hn hcd hsupp (ν a) (hs a ha)).mul_left (f a * exp (-((ν a : ℂ) * u)))
    rw [show f a * η (ν a) * exp (-((ν a : ℂ) * u)) = f a * exp (-((ν a : ℂ) * u)) * η (ν a) by ring]; exact this
  convert hasSum_sum h using 1
  ext k
  rw [hF _ (by simp [hu]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_add, neg_add, Complex.exp_add]; push_cast; ring

end ArtinGaloisProofs.CutoffOperatorEstimate
