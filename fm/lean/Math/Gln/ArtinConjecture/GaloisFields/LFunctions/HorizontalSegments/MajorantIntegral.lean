import Gln.ArtinConjecture.GaloisFields.LFunctions.HorizontalSegments.Measurability
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.HorizontalSegments.Integrability
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.HorizontalEndsEstimate

lemma integral_singularPowerMajorant_le {J : Type*} [Fintype J] {n R : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) (hn2 : θ * n ≤ 1 / 2) (hnR : n ≤ R)
    (hJ : Fintype.card J ≤ R) (c1 c2 : J → ℝ) {a b : ℝ} (hab : a ≤ b) (hb1 : b - a ≤ 1)
    (hc1 : ∀ j, |a - c1 j| + |b - c1 j| ≤ 1) (hc2 : ∀ j, |a - c2 j| + |b - c2 j| ≤ 1) :
    ∫ x in a..b, SingularPowerMajorant n θ Finset.univ c1 c2 x ≤ 1 + 9 * R * 3 ^ R := by
  have hn1 : θ * n < 1 := by linarith
  obtain ⟨-, hI⟩ := integral_Gx_bound (n := n) hθ hn1 Finset.univ c1 c2 a b hab
  refine hI.trans ?_
  have hp : 0 < 1 - θ * n := by linarith
  have hd : 1 / (1 - θ * n) ≤ 2 := by rw [div_le_iff₀ hp]; linarith
  have hq : ∀ D : ℝ, 0 ≤ D → D ≤ 1 → D ^ (1 - θ * n) / (1 - θ * n) ≤ 2 := by
    intro D h0 h1
    have : D ^ (1 - θ * n) ≤ 1 := Real.rpow_le_one h0 h1 hp.le
    calc D ^ (1 - θ * n) / (1 - θ * n) ≤ 1 / (1 - θ * n) := div_le_div_of_nonneg_right this hp.le
      _ ≤ 2 := hd
  have term : ∀ j, (3 : ℝ) ^ n * ((b - a) + 2 * ((|a - c1 j| + |b - c1 j|) ^ (1 - θ * n) / (1 - θ * n)) +
      2 * ((|a - c2 j| + |b - c2 j|) ^ (1 - θ * n) / (1 - θ * n))) ≤ 9 * 3 ^ R := by
    intro j
    have e1 := hq _ (by positivity) (hc1 j)
    have e2 := hq _ (by positivity) (hc2 j)
    have h3 : (3 : ℝ) ^ n ≤ 3 ^ R := pow_le_pow_right₀ (by norm_num) hnR
    calc _ ≤ (3 : ℝ) ^ R * 9 := by
          apply mul_le_mul h3 (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  calc (b - a) + ∑ j ∈ Finset.univ, (3 : ℝ) ^ n * ((b - a) + 2 * ((|a - c1 j| + |b - c1 j|) ^ (1 - θ * n) / (1 - θ * n)) +
        2 * ((|a - c2 j| + |b - c2 j|) ^ (1 - θ * n) / (1 - θ * n)))
      ≤ 1 + ∑ _j : J, 9 * (3 : ℝ) ^ R := add_le_add hb1 (Finset.sum_le_sum fun j _ => term j)
    _ = 1 + Fintype.card J * (9 * 3 ^ R) := by simp
    _ ≤ 1 + R * (9 * 3 ^ R) := by gcongr
    _ = _ := by ring

lemma prod_integral_height_majorant_le {J : Type*} [Fintype J] {R : ℕ} (hJ : Fintype.card J ≤ R) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {H e : ℝ} (hH : 1 ≤ H) (he : |e| ≤ 10 * H) (Ib : J → Set ℝ) (hIm : ∀ j, MeasurableSet (Ib j))
    (hIL : ∀ j, Ib j ⊆ Set.Icc (-(3 * H)) (3 * H)) :
    ∏ j, ∫ τ in Ib j, (1 + |τ - e| ^ (-(1 - θ))) ≤ ((6 + 52 / θ) * H) ^ R := by
  have hp0 : 0 ≤ 1 - θ := by linarith
  have hp1 : 1 - θ < 1 := by linarith
  have one : ∀ j, ∫ τ in Ib j, (1 + |τ - e| ^ (-(1 - θ))) ≤ (6 + 52 / θ) * H := by
    intro j
    have := (t_fac hp0 hp1 (3 * H) e (by linarith) (Ib j) (hIL j) (hIm j)).2
    refine this.trans ?_
    have hD : |-(3 * H) - e| + |3 * H - e| ≤ 26 * H := by
      have := abs_sub (-(3 * H)) e
      have := abs_sub (3 * H) e
      rw [abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 3 * H)] at *
      linarith
    have hD1 : (|-(3 * H) - e| + |3 * H - e|) ^ (1 - (1 - θ)) ≤ 26 * H := by
      rw [show 1 - (1 - θ) = θ by ring]
      rcases le_total 1 (|-(3 * H) - e| + |3 * H - e|) with h | h
      · exact (Real.rpow_le_self_of_one_le h h1.le).trans hD
      · exact (Real.rpow_le_one (by positivity) h h0.le).trans (by linarith)
    rw [show 1 - (1 - θ) = θ by ring] at hD1 ⊢
    calc 2 * (3 * H) + 2 * ((|-(3 * H) - e| + |3 * H - e|) ^ θ / θ) ≤ 2 * (3 * H) + 2 * (26 * H / θ) := by
          gcongr
      _ = _ := by ring
  have hb : 1 ≤ (6 + 52 / θ) * H := by
    have : 0 ≤ 52 / θ := by positivity
    nlinarith
  calc ∏ j, ∫ τ in Ib j, (1 + |τ - e| ^ (-(1 - θ))) ≤ ∏ _j : J, (6 + 52 / θ) * H :=
        Finset.prod_le_prod₀ (fun j _ => integral_nonneg fun τ => by positivity) fun j _ => one j
    _ = ((6 + 52 / θ) * H) ^ Fintype.card J := by simp
    _ ≤ _ := pow_le_pow_right₀ hb hJ

end ArtinGaloisProofs.HorizontalEndsEstimate
