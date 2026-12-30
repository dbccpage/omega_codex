import Gln.AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.Class.CompletelyMultiplicative

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_cls
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SelbergMembership

open ArithmeticFunction LSeries

def Ram (a : ℕ → ℂ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n ≠ 0, ‖a n‖ ≤ C * (n : ℝ) ^ ε

lemma Ram.sum {a : ℕ → ℂ} (h : Ram a) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable a s := by
  obtain ⟨C, hC⟩ := h ((s.re - 1) / 2) (by linarith)
  refine LSeriesSummable_of_le_const_mul_rpow (x := (s.re - 1) / 2 + 1) (by linarith) ⟨C, fun n hn => ?_⟩
  rw [add_sub_cancel_right]; exact hC n hn

lemma Ram.conv {a b : ℕ → ℂ} (h1 : a 1 = 1) (ha : Ram a) (hb : Ram b) : Ram (LSeries.convolution a b) := by
  intro ε hε
  obtain ⟨Ca, hCa⟩ := ha (ε / 2) (by linarith)
  obtain ⟨Cb, hCb⟩ := hb (ε / 2) (by linarith)
  obtain ⟨D, -, hD⟩ := DirichletConvolutionBound.div_bound (ε / 2) (by linarith)
  refine ⟨Ca * Cb * D, fun n hn => ?_⟩
  have := DirichletConvolutionBound.bd a b h1 (ε / 2) Ca Cb D hCa hCb hD n hn
  rwa [add_halves] at this

lemma Ram.of_le {a : ℕ → ℂ} {C : ℝ} (h : ∀ n, ‖a n‖ ≤ C) : Ram a := fun ε hε => ⟨C, fun n hn =>
  (h n).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (h n)) (Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn) hε.le))⟩

lemma cut (D : ℕ) (c : Multiset ℂ) (hc : c.card ≤ D + 1) (h : ∀ z ∈ c, ‖z‖ ≤ 1) :
    ∃ x : ℂ × Multiset ℂ, ‖x.1‖ ≤ 1 ∧ x.2.card ≤ D ∧ (∀ z ∈ x.2, ‖z‖ ≤ 1) ∧ ∀ X, eulerFactorPolynomial c X = (1 - x.1 * X) * eulerFactorPolynomial x.2 X := by
  induction c using Multiset.induction_on with
  | empty => exact ⟨(0, 0), by simp, by simp, by simp, by simp⟩
  | cons z c _ =>
    refine ⟨(z, c), h z (by simp), by simpa using hc, fun w hw => h w (by simp [hw]), fun X => ?_⟩
    simp [eulerFactorPolynomial]

theorem dir (D : ℕ) : ∀ γ : Nat.Primes → Multiset ℂ, (∀ p, (γ p).card ≤ D) → (∀ p, ∀ z ∈ γ p, ‖z‖ ≤ 1) →
    ∃ a b : ℕ → ℂ, a 1 = 1 ∧ Ram a ∧ (∀ n, ¬ IsPrimePow n → b n = 0) ∧ (∀ n, ‖b n‖ ≤ D) ∧ ∀ s : ℂ, 1 < s.re →
      exp (LSeries b s) = LSeries a s ∧ HasProd (fun p : Nat.Primes => (eulerFactorPolynomial (γ p) ((p : ℂ) ^ (-s)))⁻¹) (LSeries a s) := by
  induction D with
  | zero =>
    intro γ h _
    have h0 : ∀ p, γ p = 0 := fun p => Multiset.card_eq_zero.1 (Nat.le_zero.1 (h p))
    refine ⟨LSeries.delta, 0, by simp [LSeries.delta], Ram.of_le (C := 1) fun n => ?_, by simp, by simp, fun s _ => ?_⟩
    · unfold LSeries.delta; split_ifs <;> simp
    · simp [h0, eulerFactorPolynomial, LSeries_delta, hasProd_one]
  | succ D ih =>
    intro γ h h'
    choose x h1 h2 h3 h4 using fun p => cut D (γ p) (h p) (h' p)
    obtain ⟨a, b, a1, ra, b0, bD, hs⟩ := ih (fun p => (x p).2) h2 h3
    let z : ℕ → ℂ := fun n => if hn : n.Prime then (x ⟨n, hn⟩).1 else 0
    have hz : ∀ n, ‖z n‖ ≤ 1 := fun n => by
      simp only [z]; split_ifs
      · exact h1 _
      · simp
    have hχ := cm_le z hz
    have hp : ∀ p : Nat.Primes, cm z p = (x p).1 := fun p => by rw [cm_p z p.2]; simp only [z]; rw [dif_pos p.2]; rfl
    refine ⟨LSeries.convolution (cm z) a, (fun n ↦ cm z n * Λ n / Real.log n) + b, ?_, Ram.conv (map_one _) (Ram.of_le hχ) ra, fun n hn => ?_, fun n => ?_, fun s h1s => ?_⟩
    · rw [LSeries.convolution_def]; simp [a1]
    · simp [b0 n hn, vonMangoldt_eq_zero_iff.mpr hn]
    · refine (norm_add_le _ _).trans ((add_le_add (b_le _ hχ n) (bD n)).trans ?_)
      push_cast; linarith
    · rw [LSeries_convolution' ((Ram.of_le hχ).sum h1s) (ra.sum h1s), LSeries_add ((Ram.of_le (b_le _ hχ)).sum h1s) ((Ram.of_le bD).sum h1s), Complex.exp_add, cm_exp _ hχ h1s, (hs s h1s).1]
      refine ⟨rfl, ?_⟩
      have := (cm_prod _ hχ h1s).mul (hs s h1s).2
      simp only [hp, ← mul_inv, ← h4] at this
      exact this

end GeneralLinearForms.Proofs₂.SelbergMembership_cls
