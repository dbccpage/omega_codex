import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.TestFunctions
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RealGammaFactors
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.ConversePolynomialBound
open LocalFactorsTheory SymplecticTransfer.HeightCountXiIntegral CyclicBaseChange.L.PhragmenLindelofStrip

theorem pl3 {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hP : ExpStrips g)
    (h : ∀ σ : ℝ, 3 ≤ σ ∨ σ ≤ -2 → HasPolynomialGrowthOnReal fun τ => g (σ + τ * I)) : RankinSelbergTheory.Poly g := fun a b => by
  set R := 3 + |a| + |b| with hR
  have a0 := abs_nonneg a; have b0 := abs_nonneg b
  obtain ⟨C, m, C0, h1⟩ := h (1 / 2 + R) (.inl (by linarith))
  obtain ⟨C', m', C0', h2⟩ := h (1 / 2 - R) (.inr (by linarith))
  have p2 : (0 : ℝ) < 2 ^ (m + m') := by positivity
  have key := fun s => CyclicBaseChange.E.AutomorphyTestFunctions.strip (R := R) (K := C + C' + 2 ^ (m + m')) (by linarith) g (m + m') hg hP
    (by linarith) (by linarith)
    (fun s hs => by
      have t : (1 : ℝ) ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
      rcases (abs_eq (by linarith)).1 hs with e | e
      · have := h1 s.im
        rw [show 1 / 2 + R = s.re by linarith] at this
        simp only [re_add_im] at this
        exact this.trans (mul_le_mul (by linarith) (pow_le_pow_right₀ t (by omega)) (by positivity) (by linarith))
      · have := h2 s.im
        rw [show 1 / 2 - R = s.re by linarith] at this
        simp only [re_add_im] at this
        exact this.trans (mul_le_mul (by linarith) (pow_le_pow_right₀ t (by omega)) (by positivity) (by linarith))) (s := s)
  refine ⟨(C + C' + 2 ^ (m + m')) ^ 2 * (2 * R + 2) ^ (m + m'), m + m', fun s s1 s2 => ?_⟩
  have l1 := neg_abs_le a; have l2 := le_abs_self b
  refine (key s (by linarith) (by linarith)).trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [w_re, w_im, abs_of_nonneg (by linarith)]
  nlinarith [abs_nonneg s.im]

theorem gam_exp (X : Multiset ℂ) : ExpStrips (CompletedLFunctionTheory.gam X) := by
  induction X using Multiset.induction_on with
  | empty =>
    have e : CompletedLFunctionTheory.gam 0 = fun _ => (1 : ℂ) := funext CompletedLFunctionTheory.RealGammaFactors.gam_zero
    rw [e]
    exact BddStrips.exp fun a b => ⟨1, by simp⟩
  | cons u X ih =>
    have e : CompletedLFunctionTheory.gam (u ::ₘ X) = fun s => (Gammaℝ (s + u))⁻¹ * CompletedLFunctionTheory.gam X s := funext fun s => by simp [CompletedLFunctionTheory.gam]
    rw [e]
    exact (expStrips_inv_GammaReal.shift u).mul ih

theorem gam_ratio (P : Multiset (ℂ × ℝ)) (s : ℂ) :
    CompletedLFunctionTheory.gam (P.map fun p => p.1 + p.2) s / CompletedLFunctionTheory.gam (P.map fun p => -p.1 + p.2) (1 - s) =
      (P.map fun p => Gammaℝ (1 - s - p.1 + p.2) * (Gammaℝ (s + p.1 + p.2))⁻¹).prod := by
  induction P using Multiset.induction_on with
  | empty => simp [CompletedLFunctionTheory.gam]
  | cons p P ih =>
    simp only [CompletedLFunctionTheory.gam, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    rw [← ih, show s + (p.1 + (p.2 : ℂ)) = s + p.1 + p.2 by ring,
      show 1 - s + (-p.1 + (p.2 : ℂ)) = 1 - s - p.1 + p.2 by ring]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring

theorem polynomialGrowth_gammaRatio_prod (P : Multiset (ℂ × ℝ)) (hP : ∀ p ∈ P, |p.1.re| < 1 ∧ 0 ≤ p.2) {σ : ℝ} (hσ : σ ≤ -2) :
    HasPolynomialGrowthOnReal fun τ : ℝ => (P.map fun p => Gammaℝ (1 - ((σ : ℂ) + τ * I) - p.1 + p.2) *
      (Gammaℝ (((σ : ℂ) + τ * I) + p.1 + p.2))⁻¹).prod := by
  induction P using Multiset.induction_on with
  | empty => simpa using HasPolynomialGrowthOnReal.bdd (f := fun _ => (1 : ℂ)) (C := 1) (by simp)
  | cons p P ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine HasPolynomialGrowthOnReal.mul ?_ (ih fun q hq => hP q (Multiset.mem_cons_of_mem hq))
    obtain ⟨h1, h2⟩ := hP p (Multiset.mem_cons_self _ _)
    have h3 := (abs_lt.1 h1).2
    have := ratioR (1 - σ - p.1 + p.2) (σ + p.1 + p.2) (by simp; linarith)
    refine this.of_norm fun τ => ?_
    rw [show (1 : ℂ) - ((σ : ℂ) + τ * I) - p.1 + p.2 = (1 - σ - p.1 + p.2) - τ * I by ring,
      show ((σ : ℂ) + τ * I) + p.1 + p.2 = (σ + p.1 + p.2) + τ * I by ring]

theorem polyGen (P : Multiset (ℂ × ℝ)) (hP : ∀ p ∈ P, |p.1.re| < 1 ∧ 0 ≤ p.2) (F G Λ : ℂ → ℂ) (c : ℂ) (B : ℝ)
    (hB : 0 < B) (dΛ : Differentiable ℂ Λ) (bΛ : BddStrips Λ)
    (hF : ∀ s, F s = Λ s * CompletedLFunctionTheory.gam (P.map fun p => p.1 + p.2) s)
    (fe : ∀ s, F s * CompletedLFunctionTheory.gam (P.map fun p => -p.1 + p.2) (1 - s) =
      c * (B : ℂ) ^ s * CompletedLFunctionTheory.gam (P.map fun p => p.1 + p.2) s * G (1 - s))
    (bd : ∃ C : ℝ, ∀ s : ℂ, 3 ≤ s.re → ‖F s‖ ≤ C ∧ ‖G s‖ ≤ C) : RankinSelbergTheory.Poly F := by
  have eF : F = fun s => Λ s * CompletedLFunctionTheory.gam (P.map fun p => p.1 + p.2) s := funext hF
  obtain ⟨C, hC⟩ := bd
  refine pl3 (by rw [eF]; exact dΛ.mul (CompletedLFunctionTheory.RealGammaFactors.gam_diff _)) (by rw [eF]; exact bΛ.exp.mul (gam_exp _))
    fun σ h => h.elim (fun h => ?_) fun h => ?_
  · exact HasPolynomialGrowthOnReal.bdd fun τ => (hC _ (by simp; linarith)).1
  · have ne : ∀ τ : ℝ, CompletedLFunctionTheory.gam (P.map fun p => -p.1 + p.2) (1 - (σ + τ * I)) ≠ 0 := fun τ e => by
      obtain ⟨u, hu, hz⟩ := CompletedLFunctionTheory.RealGammaFactors.gam_eq_zero e
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hu
      have := hP p hp
      simp at hz
      linarith [(abs_lt.1 this.1).2]
    have key : ∀ τ : ℝ, F (σ + τ * I) = c * (B : ℂ) ^ ((σ : ℂ) + τ * I) *
        (CompletedLFunctionTheory.gam (P.map fun p => p.1 + p.2) (σ + τ * I) / CompletedLFunctionTheory.gam (P.map fun p => -p.1 + p.2) (1 - (σ + τ * I))) *
        G (1 - (σ + τ * I)) := fun τ => by
      apply mul_right_cancel₀ (ne τ)
      rw [fe]
      field_simp [ne τ]
    refine (((HasPolynomialGrowthOnReal.bdd (f := fun _ => c) (C := ‖c‖) fun _ => le_rfl).mul
      (polynomialGrowth_cpow hB (x := σ) (z := fun τ : ℝ => (σ : ℂ) + τ * I) fun τ => by simp)).mul (polynomialGrowth_gammaRatio_prod P hP h) |>.mul
      (HasPolynomialGrowthOnReal.bdd (C := C) fun τ => (hC (1 - (σ + τ * I)) (by simp; linarith)).2)).of_norm fun τ => ?_
    rw [key τ, gam_ratio]

end ArtinGaloisProofs.ConversePolynomialBound
