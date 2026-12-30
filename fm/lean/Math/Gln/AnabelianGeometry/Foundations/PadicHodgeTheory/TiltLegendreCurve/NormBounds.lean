import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.CoefficientLiftFiltration
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem norm_pow_sub_pow_le_norm_sub₅ {S : Type} [NormedCommRing S] [IsUltrametricDist S] {a b : S} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (ha1 : ∀ n : ℕ, ‖a ^ n‖ ≤ 1) (hb1 : ∀ n : ℕ, ‖b ^ n‖ ≤ 1) (N : ℕ) : ‖a ^ N - b ^ N‖ ≤ ‖a - b‖ := by
  rw [← Commute.geom_sum₂_mul (Commute.all _ _)]
  refine (norm_mul_le _ _).trans ?_
  have : ‖∑ i ∈ Finset.range N, a ^ i * b ^ (N - 1 - i)‖ ≤ 1 := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro i _
    refine (norm_mul_le _ _).trans ?_
    nlinarith [ha1 i, hb1 (N - 1 - i), norm_nonneg (a ^ i), norm_nonneg (b ^ (N - 1 - i))]
  nlinarith [norm_nonneg (a - b), norm_nonneg (∑ i ∈ Finset.range N, a ^ i * b ^ (N - 1 - i))]

section C5
variable {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R]
    [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}

theorem coe_Ob_mem_field (c : IntegerSubring₃ k) : (c : ℂ_[l]) ∈ k.1 :=
  (Subring.closure_le (t := k.1.toSubfield.toSubring)).2 (fun y hy => hy.1) c.2

theorem norm_integerSubring_le_one (c : IntegerSubring₃ k) : ‖(c : ℂ_[l])‖ ≤ 1 := by
  have h : ∀ x ∈ IntegerSubring₃ k, ‖x‖ ≤ 1 := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx => exact hx.2
    | zero => simp
    | one => simp
    | add x y _ _ hx hy => exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
    | neg x _ hx => rwa [norm_neg]
    | mul x y _ _ hx hy => rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  exact h _ c.2

theorem norm_le_radius_of_norm_lt_one (P : HeightTwoPeriodRing k ρ f R) (c : ℂ_[l]) (hc : c ∈ k.1) (h1 : ‖c‖ < 1) : ‖c‖ ≤ ρ :=
  (P.cs ⟨c, hc⟩).2.2.2.1 h1

theorem norm_frobenius_sub_self_le (P : HeightTwoPeriodRing k ρ f R) (c : ℂ_[l]) (hc : c ∈ k.1) (h1 : ‖c‖ ≤ 1) : ‖c ^ l ^ (2 * f) - c‖ ≤ ρ :=
  ((P.cs ⟨c, hc⟩).2.2.2.2.1 h1).2.2

theorem norm_pow_le_one_padicComplex (c : ℂ_[l]) (h1 : ‖c‖ ≤ 1) : ∀ n : ℕ, ‖c ^ n‖ ≤ 1 := fun n => by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h1

end C5
end PadicSections.G.LocalCurveModels
