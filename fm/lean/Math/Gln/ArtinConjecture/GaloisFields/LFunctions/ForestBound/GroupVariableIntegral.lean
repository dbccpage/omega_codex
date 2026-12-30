import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6Rest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₁ e₂ : ℝ) (M : Set B.Form) (a₀ : B.P → ℂ) {m r n : ℕ}
  (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n)

def groupVariables (θ : d.s → ℝ) : Fin m → ℂ := fun a => match d.g a with
  | none => 0
  | some l => if h : l ∈ d.s then ((4 * W.ι i : ℝ) : ℂ) + θ ⟨l, h⟩ * I else 0

def fsum (α : Fin m → ℂ) : ℂ :=
  ∑ᶠ (κ : Fin m → Kind B) (_ : (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R),
    ∫ t in Set.univ.pi fun a => rng W c i (κ a), diagramIntegrand W c i e₁ a₀ med lg d (fun a => pt W i M (κ a) (t a)) α

theorem term_eq : term W c i e₁ e₂ M a₀ med lg d = ((2 * Real.pi : ℂ) ^ (m + d.s.card))⁻¹ * ∫ θ : d.s → ℝ,
    (∏ l, ((W.T i ^ e₂ : ℝ) : ℂ) ^ (((4 * W.ι i : ℝ) : ℂ) + θ l * I) * kk (((4 * W.ι i : ℝ) : ℂ) + θ l * I)) *
      fsum W c i e₁ M a₀ med lg d (groupVariables W i d θ) := rfl

theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ l, 0 ≤ x l) :
    1 + ∑ l ∈ s, x l ≤ ∏ l ∈ s, (1 + x l) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 : 0 ≤ ∑ l ∈ s, x l := Finset.sum_nonneg fun l _ => hx l
    nlinarith [hx a]

theorem theta_bound (A P Kk Q : ℝ) (hA : 0 ≤ A) (hP : 0 ≤ P) (hKk : 0 ≤ Kk) (hQ0 : 0 ≤ Q)
    (hQ : ∀ x : ℝ, ‖((W.T i ^ e₂ : ℝ) : ℂ) ^ (((4 * W.ι i : ℝ) : ℂ) + x * I)‖ ≤ Q)
    (hkk : ∀ x : ℝ, ‖kk (((4 * W.ι i : ℝ) : ℂ) + x * I)‖ ≤ Kk * (1 + |x|) ^ (-(P + 2)))
    (hfin : ∀ θ : d.s → ℝ, ‖fsum W c i e₁ M a₀ med lg d (groupVariables W i d θ)‖ ≤ A * (2 + ∑ l, |θ l|) ^ P) :
    ‖term W c i e₁ e₂ M a₀ med lg d‖ ≤ ‖((2 * Real.pi : ℂ) ^ (m + d.s.card))⁻¹‖ *
      (A * 2 ^ P * (Q * Kk * ∫ x : ℝ, (1 + |x|) ^ (-2 : ℝ)) ^ Fintype.card d.s) := by
  rw [term_eq, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  set f : ℝ → ℝ := fun x => Q * Kk * (1 + |x|) ^ (-2 : ℝ) with hf
  have hfi : Integrable f := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    simp only [Real.norm_eq_abs] at h
    exact h.const_mul _
  have hint : Integrable (fun θ : d.s → ℝ => A * 2 ^ P * ∏ l, f (θ l)) :=
    (Integrable.fintype_prod (f := fun _ => f) (fun _ => hfi)).const_mul _
  refine (norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun θ => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, norm_prod]
    have h1 : ∀ l, ‖((W.T i ^ e₂ : ℝ) : ℂ) ^ (((4 * W.ι i : ℝ) : ℂ) + θ l * I) * kk (((4 * W.ι i : ℝ) : ℂ) + θ l * I)‖ ≤
        Q * Kk * (1 + |θ l|) ^ (-(P + 2)) := fun l => by
      rw [norm_mul, mul_assoc]; exact mul_le_mul (hQ _) (hkk _) (norm_nonneg _) hQ0
    have h2 : (2 + ∑ l, |θ l|) ^ P ≤ 2 ^ P * ∏ l, (1 + |θ l|) ^ P := by
      rw [Real.finset_prod_rpow _ _ (fun l _ => by positivity), ← Real.mul_rpow (by norm_num)
        (Finset.prod_nonneg fun l _ => by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hP
      have := one_add_sum_le_prod Finset.univ (fun l => |θ l|) (fun l => abs_nonneg _)
      have h0 : 0 ≤ ∑ l, |θ l| := Finset.sum_nonneg fun l _ => abs_nonneg _
      linarith
    have hprod0 : 0 ≤ ∏ l, ‖((W.T i ^ e₂ : ℝ) : ℂ) ^ (((4 * W.ι i : ℝ) : ℂ) + θ l * I) *
        kk (((4 * W.ι i : ℝ) : ℂ) + θ l * I)‖ := Finset.prod_nonneg fun l _ => norm_nonneg _
    calc (∏ l, ‖((W.T i ^ e₂ : ℝ) : ℂ) ^ (((4 * W.ι i : ℝ) : ℂ) + θ l * I) * kk (((4 * W.ι i : ℝ) : ℂ) + θ l * I)‖) *
          ‖fsum W c i e₁ M a₀ med lg d (groupVariables W i d θ)‖
        ≤ (∏ l, Q * Kk * (1 + |θ l|) ^ (-(P + 2))) * (A * (2 ^ P * ∏ l, (1 + |θ l|) ^ P)) := by
          refine mul_le_mul (Finset.prod_le_prod₀ (fun l _ => norm_nonneg _) fun l _ => h1 l)
            ((hfin θ).trans (mul_le_mul_of_nonneg_left h2 hA)) (norm_nonneg _)
            (Finset.prod_nonneg fun l _ => by positivity)
      _ = A * 2 ^ P * ∏ l, (Q * Kk * ((1 + |θ l|) ^ (-(P + 2)) * (1 + |θ l|) ^ P)) := by
          simp only [Finset.prod_mul_distrib]
          ring
      _ = A * 2 ^ P * ∏ l, f (θ l) := by
          congr 1; refine Finset.prod_congr rfl fun l _ => ?_
          simp only [hf]
          rw [← Real.rpow_add (by positivity)]
          congr 2; ring
  · rw [integral_const_mul, integral_fintype_prod_volume_eq_pow f, integral_const_mul]
end ArtinGaloisProofs.A6Rest
