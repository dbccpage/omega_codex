import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialFamilies.FiniteFamilies
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialIntegralShiftProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

variable {h : ℕ}

theorem integral_eq_tsum_coeff_mul_selection {H r : ℕ} (ζ : ℝ → ℂ) (η : Fin h → ℝ → ℂ) (c : LineParameters h) (f : LineParameters h → ℂ) (G : Pt h → ℂ)
    {N : Type} [Countable N] (cf : N → ℂ) (fr : N → LineParameters h) (hr : 2 ≤ r) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hT : ∀ k, Test H r 1 (η k)) (hcz : ∀ k, 0 ≤ c.2.1 k ∧ c.2.1 k ≤ 1)
    (hcα : 0 < c.2.2) (hsum : Summable fun n => ‖cf n‖ * Real.exp (ex (fr n) c))
    (hG : ∀ t, G (ln c t) = ∑' n, cf n * E (fr n) (ln c t))
    (hI : ∀ t, f t = ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ * (hat ζ (ln c t).1 * (∏ k, hat (η k) ((ln c t).2.1 k)) *
      kk (ln c t).2.2) * G (ln c t)) :
    ∫ t, f t = ∑' n, cf n * S ζ η (fr n) := by
  rw [integral_congr_ae (ae_of_all _ hI), integral_hat_mul_family_eq_tsum ζ η c G cf fr hr hζ hζc hT hcz hcα hsum hG]
  refine tsum_congr fun n => ?_
  simp only [S]; ring

theorem slice {G N : Type} (pc : G → ℂ) (pf : G → LineParameters h) (cf : N → ℂ) (fr : N → LineParameters h) (V : LineParameters h → ℂ) (g₀ : G)
    (hz : ∀ g, g ≠ g₀ → ∀ n, V (pf g + fr n) = 0) :
    ∑' n : G × N, pc n.1 * cf n.2 * V (pf n.1 + fr n.2) = ∑' n, pc g₀ * cf n * V (pf g₀ + fr n) := by
  refine (Function.Injective.tsum_eq (g := fun n : N => (g₀, n)) (fun a b e => (Prod.mk.inj e).2) ?_).symm
  intro x hx
  by_cases hg : x.1 = g₀
  · exact ⟨x.2, by ext <;> simp [hg]⟩
  · exact absurd (by show pc x.1 * cf x.2 * V (pf x.1 + fr x.2) = 0; rw [hz _ hg, mul_zero]) hx

theorem fst_sum {ι : Type} (u : Finset ι) (w : ι → LineParameters h) : (∑ x ∈ u, w x).1 = ∑ x ∈ u, (w x).1 := Prod.fst_sum
theorem snd_snd_sum_frequency {ι : Type} (u : Finset ι) (w : ι → LineParameters h) : (∑ x ∈ u, w x).2.2 = ∑ x ∈ u, (w x).2.2 := by
  rw [Prod.snd_sum, Prod.snd_sum]
theorem snd_fst_sum_frequency_apply {ι : Type} (u : Finset ι) (w : ι → LineParameters h) (k : Fin h) :
    (∑ x ∈ u, w x).2.1 k = ∑ x ∈ u, (w x).2.1 k := by
  rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]

section W
variable {B : Base} (W : TowerWithFamilies B) (ψ : Fin h → Option B.Form) (u : ℂ)

def pc₀ (ν : B.P →₀ ℕ) : ℂ := ∏ x : MonomialFactorIndex ν, cfL W ψ u 1 1 x.1.1 (false, none)
def pf₀ (ν : B.P →₀ ℕ) : LineParameters h := ∑ x : MonomialFactorIndex ν, frL x.1.1 (false, none)

theorem pf₀_eq (hn : ∀ p : B.P, 2 ≤ nm p) (ν : B.P →₀ ℕ) : pf₀ (h := h) ν = (Real.log (len ν), 0, 0) := by
  have e1 : (pf₀ (h := h) ν).1 = Real.log (len ν) := by
    rw [pf₀, fst_sum, log_len hn, ← sum_monomialFactorIndex ν (fun p => Real.log (nm p))]; rfl
  have e2 : (pf₀ (h := h) ν).2 = 0 := by
    rw [pf₀, Prod.snd_sum]; simp [frL]
  exact Prod.ext e1 e2

theorem lt_sum_frL_of_ne (hn : ∀ p : B.P, 2 ≤ nm p) (ν : B.P →₀ ℕ) (θ : ℝ) (hs : ∀ p ∈ ν.support, θ < Real.log (nm p))
    (g : MonomialFactorIndex ν → Bool × Option (Fin h)) (hg : g ≠ fun _ => (false, none)) :
    (∃ k, θ < (∑ x, frL x.1.1 (g x)).2.1 k) ∨ θ < (∑ x, frL x.1.1 (g x)).2.2 := by
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ (false, none) := by
    by_contra hc; push Not at hc; exact hg (funext hc)
  have hp : x.1.1 ∈ ν.support := (Finset.mem_sigma.1 x.2).1
  have hcn := fun y : MonomialFactorIndex ν => inFrequencyCone_log_frL (h := h) y.1.1 (hn _) (g y)
  rcases hgx : g x with ⟨b, _ | a⟩
  · cases b
    · exact absurd hgx hx
    · right
      rw [snd_snd_sum_frequency]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun y _ => (hcn y).1) (Finset.mem_univ x))
      rw [hgx]; simpa [frL] using hs _ hp
  · left
    refine ⟨a, ?_⟩
    rw [snd_fst_sum_frequency_apply]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun y _ => (hcn y).2.1 a) (Finset.mem_univ x))
    rw [hgx]; simpa [frL] using hs _ hp

theorem fam_Θν (hn : ∀ p : B.P, 2 ≤ nm p) (ν : B.P →₀ ℕ) (s : Pt h) :
    mono (Θs W ψ u s) ν = ∑ g : MonomialFactorIndex ν → Bool × Option (Fin h), (∏ x, cfL W ψ u 1 1 x.1.1 (g x)) *
      E (∑ x, frL x.1.1 (g x)) s := by
  rw [← mono_exp (fun p s => 1 * Θφs W u s p + 1 * Θψs W ψ u s p) (cfL W ψ u 1 1) frL
    (fun p s => leaf W ψ u hn 1 1 p s) ν s]
  simp only [Θs, one_mul]; rfl

theorem fam_φν (hn : ∀ p : B.P, 2 ≤ nm p) (ν : B.P →₀ ℕ) (s : Pt h) :
    mono (φs W u s) ν = ∑ _g : MonomialFactorIndex ν → Unit, pc₀ W ψ u ν * E (pf₀ ν) s :=
  (mono_exp (I₀ := Unit) (fun p s => φs W u s p) (fun p _ => cfL W ψ u 1 1 p (false, none))
    (fun p _ => frL p (false, none)) (fun p s => leafφ W ψ u hn p s) ν s)

end W
end ArtinGaloisProofs.MonomialIntegralShiftProof
