import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.SimpleZero
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Complex Filter Topology Metric
noncomputable section
namespace ArtinGaloisProofs.a4e

theorem re_inv_pole (x τ : ℝ) : (1 / ((x : ℂ) + τ * I)).re = x / (x ^ 2 + τ ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  simp
  ring

def GramEntryBoundWith (C : ℝ) : Prop := ∀ (h : ℂ → ℂ) (a B x δ τ : ℝ) (pole : Prop) [Decidable pole], Differentiable ℂ h →
    (∀ z : ℂ, 0 < z.re → h z ≠ 0) → 0 < a →
    (∀ z ∈ closedBall (a : ℂ) (4 * a), ‖h z‖ ≤ Real.exp B * ‖h a‖) →
    0 < x → x ≤ a → 0 < δ → δ ≤ 1 / 2 →
    ∃ ρs : Multiset ℂ, (∀ ρ ∈ ρs, ‖ρ‖ ≤ δ * x) ∧
      (∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 (δ * x)) ∧
        ∀ z ∈ closedBall (0 : ℂ) (δ * x), g z ≠ 0 ∧ h z = (ρs.map fun ρ => z - ρ).prod * g z) ∧
      -(x * (logDeriv (fun w => h w / (if pole then w + τ * I else 1)) x).re) ≤
        (if pole then x ^ 2 / (x ^ 2 + τ ^ 2) else 0) - (ρs.card : ℝ) * (1 - δ) / (1 + δ) ^ 2 + C * x * B / a

theorem pair_bound (hGE : GramEntryBoundStatement) : ∃ C : ℝ, 0 < C ∧ GramEntryBoundWith C := by
  obtain ⟨C, hC, hge⟩ := hGE
  refine ⟨C, hC, fun h a B x δ τ pole _ hd hnz ha hgr hx hxa hδ hδ2 => ?_⟩
  obtain ⟨ρs, h1, h2, h3⟩ := hge h a B x δ hd hnz ha hgr hx hxa hδ hδ2
  refine ⟨ρs, h1, h2, ?_⟩
  by_cases hp : pole
  · simp only [hp, if_true]
    have hx0 : h x ≠ 0 := hnz x (by simpa using hx)
    have hk : (x : ℂ) + τ * I ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    rw [CompatibilityTheory.logDeriv_div (f := h) (g := fun w : ℂ => w + τ * I) (x : ℂ) hx0 hk (hd x)
      ((differentiableAt_id.add_const _))]
    have hl : logDeriv (fun w : ℂ => w + τ * I) x = 1 / ((x : ℂ) + τ * I) := by
      rw [logDeriv_apply]
      congr 1
      exact ((hasDerivAt_id (x : ℂ)).add_const _).deriv
    rw [hl, Complex.sub_re, re_inv_pole]
    have : x * (x / (x ^ 2 + τ ^ 2)) = x ^ 2 / (x ^ 2 + τ ^ 2) := by ring
    nlinarith [this]
  · simp only [hp, if_false, div_one]
    linarith

theorem count_core (R : Finset (Fin 3)) (G e : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → Fin 3 → ℕ) (κ E η : ℝ)
    (hgram : 0 ≤ ∑ i ∈ R, ∑ j ∈ R, G i j)
    (hG : ∀ i ∈ R, ∀ j ∈ R, G i j ≤ e i j - n i j * κ + E)
    (he : ∀ i ∈ R, ∀ j ∈ R, e i j ≤ if i = j then 1 else η)
    (hN : R.card + 1 ≤ ∑ i ∈ R, ∑ j ∈ R, n i j)
    (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hE : 0 ≤ E)
    (hnum : (R.card : ℝ) + 9 * η + 9 * E < κ * (R.card + 1)) : False := by
  have hcard : (R.card : ℝ) ≤ 3 := by
    have : R.card ≤ 3 := (Finset.card_le_univ R).trans (by simp)
    exact_mod_cast this
  have h1 : ∑ i ∈ R, ∑ j ∈ R, G i j ≤
      ∑ i ∈ R, ∑ j ∈ R, ((if i = j then (1 : ℝ) else 0) + (η + E) - κ * (n i j : ℝ)) :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => by
      have h1 := hG i hi j hj
      have h2 := he i hi j hj
      split_ifs at h2 ⊢ <;> nlinarith
  have h2 : ∑ i ∈ R, ∑ j ∈ R, ((if i = j then (1 : ℝ) else 0) + (η + E) - κ * (n i j : ℝ)) =
      R.card + R.card * R.card * (η + E) - κ * ∑ i ∈ R, ∑ j ∈ R, (n i j : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_ite_eq R i (fun _ => (1 : ℝ))]
    simp
    ring
  have hN' : (R.card : ℝ) + 1 ≤ ∑ i ∈ R, ∑ j ∈ R, (n i j : ℝ) := by exact_mod_cast hN
  have hc0 : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  have hsq : (R.card : ℝ) * R.card ≤ 9 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hN' hκ, mul_le_mul_of_nonneg_right hsq (add_nonneg hη hE)]
end ArtinGaloisProofs.a4e
