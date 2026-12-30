import Mathlib.MeasureTheory.Constructions.Pi
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.Hypercontractivity.MinkowskiIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.FourthMomentBound

lemma sq_sum_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {κ : Type*}
    (s : Finset κ) (f : κ → X → ℝ) (hf : ∀ k, Measurable (f k)) (h0 : ∀ k x, 0 ≤ f k x) (M : ℝ)
    (hM0 : 0 ≤ M) (hM : ∀ k x, f k x ≤ M) :
    ∫ x, (∑ k ∈ s, f k x) ^ 2 ∂μ ≤ (∑ k ∈ s, Real.sqrt (∫ x, f k x ^ 2 ∂μ)) ^ 2 := by
  have hmem : ∀ k, MemLp (f k) (ENNReal.ofReal 2) μ := fun k =>
    MemLp.of_bound (hf k).aestronglyMeasurable M (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 k x)]; exact hM k x)
  have hint : ∀ k k', Integrable (fun x => f k x * f k' x) μ := fun k k' =>
    integrable_of_measurable_abs_le μ ((hf k).mul (hf k')) (M * M) fun x => by
      rw [abs_of_nonneg (mul_nonneg (h0 k x) (h0 k' x))]
      exact mul_le_mul (hM k x) (hM k' x) (h0 k' x) hM0
  have hH : ∀ k k', ∫ x, f k x * f k' x ∂μ ≤ Real.sqrt (∫ x, f k x ^ 2 ∂μ) * Real.sqrt (∫ x, f k' x ^ 2 ∂μ) :=
    fun k k' => by
      have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall fun x => h0 k x) (Filter.Eventually.of_forall fun x => h0 k' x)
        (hmem k) (hmem k')
      simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h
  calc ∫ x, (∑ k ∈ s, f k x) ^ 2 ∂μ = ∫ x, ∑ k ∈ s, ∑ k' ∈ s, f k x * f k' x ∂μ := by
        congr 1; funext x; rw [sq, Finset.sum_mul_sum]
    _ = ∑ k ∈ s, ∑ k' ∈ s, ∫ x, f k x * f k' x ∂μ := by
        rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun k' _ => hint k k']
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finset_sum _ fun k' _ => hint k k']
    _ ≤ ∑ k ∈ s, ∑ k' ∈ s, Real.sqrt (∫ x, f k x ^ 2 ∂μ) * Real.sqrt (∫ x, f k' x ^ 2 ∂μ) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => hH k k'
    _ = _ := by rw [sq, Finset.sum_mul_sum]


lemma measurable_and_bounded_sum_prod {n : ℕ} {G : Fin n → Type} [∀ i, MeasurableSpace (G i)] (d : Fin n → ℕ)
    (e : ∀ i, Fin (d i) → G i → ℂ) (w : ∀ i, Fin (d i) → ℂ) (Mb : ℝ) (hMb0 : 0 ≤ Mb)
    (he : ∀ i a, Measurable (e i a)) (hMb : ∀ i a x, ‖e i a x‖ ≤ Mb) (c : (∀ i, Fin (d i)) → ℂ) :
    Measurable (fun x : (∀ i, G i) => ∑ a, c a * ∏ i, (w i (a i) * e i (a i) (x i))) ∧
    ∃ K, 0 ≤ K ∧ ∀ x : (∀ i, G i), ‖∑ a, c a * ∏ i, (w i (a i) * e i (a i) (x i))‖ ≤ K := by
  refine ⟨Finset.measurable_sum _ fun a _ => measurable_const.mul
    (Finset.measurable_prod _ fun i _ => measurable_const.mul ((he i (a i)).comp (measurable_pi_apply i))), ?_⟩
  refine ⟨∑ a, ‖c a‖ * ∏ i, (‖w i (a i)‖ * Mb), by positivity, fun x => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hMb _ _ _) (norm_nonneg _)

lemma sum_insertNth {n : ℕ} (d : Fin (n + 1) → ℕ) {R : Type} [AddCommMonoid R] (g : (∀ i, Fin (d i)) → R) :
    ∑ a, g a = ∑ a0 : Fin (d 0), ∑ a' : (∀ j, Fin (d (Fin.succAbove 0 j))), g (Fin.insertNth 0 a0 a') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.insertNthEquiv (fun i => Fin (d i)) 0) _ _ (fun _ => rfl)).symm

theorem tens_fin : ∀ (n : ℕ) (G : Fin n → Type) [∀ i, MeasurableSpace (G i)] (μ : ∀ i, Measure (G i))
    [∀ i, IsProbabilityMeasure (μ i)] (d : Fin n → ℕ) (e : ∀ i, Fin (d i) → G i → ℂ) (w : ∀ i, Fin (d i) → ℂ)
    (A : Fin n → ℝ) (Mb : ℝ), 0 ≤ Mb → (∀ i a, Measurable (e i a)) → (∀ i a x, ‖e i a x‖ ≤ Mb) →
    (∀ i, 0 ≤ A i) →
    (∀ i (β : Fin (d i) → ℂ), ∫ x, ‖∑ a, w i a * β a * e i a x‖ ^ 4 ∂μ i ≤ A i * (∑ a, ‖β a‖ ^ 2) ^ 2) →
    ∀ c : (∀ i, Fin (d i)) → ℂ, ∫ x, ‖∑ a, c a * ∏ i, (w i (a i) * e i (a i) (x i))‖ ^ 4 ∂Measure.pi μ ≤
      (∏ i, A i) * (∑ a, ‖c a‖ ^ 2) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro G _ μ _ d e w A Mb _ _ _ _ _ c
    simp
    apply le_of_eq
    ring
  | succ n ih =>
    intro G _ μ _ d e w A Mb hMb0 he hMb hA hL c
    let s : Fin n → Fin (n + 1) := Fin.succAbove 0
    let μ' : Measure (∀ j, G (s j)) := Measure.pi fun j => μ (s j)
    let Φ' : (∀ j, Fin (d (s j))) → (∀ j, G (s j)) → ℂ := fun a' x' => ∏ j, (w (s j) (a' j) * e (s j) (a' j) (x' j))
    let β : Fin (d 0) → (∀ j, G (s j)) → ℂ := fun a0 x' => ∑ a', c (Fin.insertNth 0 a0 a') * Φ' a' x'
    let Ψ : (∀ i, G i) → ℝ := fun x => ‖∑ a, c a * ∏ i, (w i (a i) * e i (a i) (x i))‖ ^ 4
    obtain ⟨hΨm0, K, hK0, hK⟩ := measurable_and_bounded_sum_prod d e w Mb hMb0 he hMb c
    have hΨm : Measurable Ψ := hΨm0.norm.pow_const 4
    have hΨb : ∀ x, |Ψ x| ≤ K ^ 4 := fun x => by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hK x) 4
    have hpt : ∀ x0 x', Ψ (Fin.insertNth 0 x0 x') = ‖∑ a0, w 0 a0 * β a0 x' * e 0 a0 x0‖ ^ 4 := by
      intro x0 x'
      show ‖_‖ ^ 4 = _
      congr 2
      rw [sum_insertNth d]
      refine Finset.sum_congr rfl fun a0 _ => ?_
      simp only [β, Φ', Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Fin.prod_univ_succAbove _ 0]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      ring
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    let F : G 0 × (∀ j, G (s j)) → ℝ := fun p => Ψ ((MeasurableEquiv.piFinSuccAbove (fun i => G i) 0).symm p)
    have hFm : Measurable F := hΨm.comp (MeasurableEquiv.piFinSuccAbove (fun i => G i) 0).symm.measurable
    have hF : Integrable F ((μ 0).prod μ') := integrable_of_measurable_abs_le _ hFm (K ^ 4) fun p => hΨb _
    have hFpt : ∀ x0 x', F (x0, x') = ‖∑ a0, w 0 a0 * β a0 x' * e 0 a0 x0‖ ^ 4 := fun x0 x' => hpt x0 x'
    have hT : ∫ x, Ψ x ∂Measure.pi μ = ∫ p, F p ∂((μ 0).prod μ') := (hmp.integral_comp' Ψ).symm
    have hβ : ∀ a0, Measurable (β a0) ∧ ∃ K, 0 ≤ K ∧ ∀ x', ‖β a0 x'‖ ≤ K := fun a0 =>
      measurable_and_bounded_sum_prod (fun j => d (s j)) (fun j => e (s j)) (fun j => w (s j)) Mb hMb0 (fun j => he (s j))
        (fun j => hMb (s j)) (fun a' => c (Fin.insertNth 0 a0 a'))
    choose hβm Kβ hKβ0 hKβ using hβ
    set Kb := ∑ a0, Kβ a0 ^ 2
    have hKb : ∀ a0 x', ‖β a0 x'‖ ^ 2 ≤ Kb := fun a0 x' =>
      (pow_le_pow_left₀ (norm_nonneg _) (hKβ a0 x') 2).trans
        (Finset.single_le_sum (f := fun a => Kβ a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a0))
    have hKb0 : 0 ≤ Kb := Finset.sum_nonneg fun a _ => sq_nonneg _
    set A' := ∏ j, A (s j)
    have hA' : 0 ≤ A' := Finset.prod_nonneg fun j _ => hA (s j)
    have hIH : ∀ a0, ∫ x', ‖β a0 x'‖ ^ 4 ∂μ' ≤ A' * (∑ a', ‖c (Fin.insertNth 0 a0 a')‖ ^ 2) ^ 2 := fun a0 =>
      ih (fun j => G (s j)) (fun j => μ (s j)) (fun j => d (s j)) (fun j => e (s j)) (fun j => w (s j))
        (fun j => A (s j)) Mb hMb0 (fun j => he (s j)) (fun j => hMb (s j)) (fun j => hA (s j))
        (fun j => hL (s j)) (fun a' => c (Fin.insertNth 0 a0 a'))
    have hQm : Measurable fun x' => (∑ a0, ‖β a0 x'‖ ^ 2) ^ 2 :=
      (Finset.measurable_sum _ fun a0 _ => (hβm a0).norm.pow_const 2).pow_const 2
    have hQ : Integrable (fun x' => A 0 * (∑ a0, ‖β a0 x'‖ ^ 2) ^ 2) μ' := by
      refine (integrable_of_measurable_abs_le _ hQm ((Fintype.card (Fin (d 0)) * Kb) ^ 2) fun x' => ?_).const_mul _
      rw [abs_of_nonneg (by positivity)]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      calc ∑ a0, ‖β a0 x'‖ ^ 2 ≤ ∑ _a0 : Fin (d 0), Kb := Finset.sum_le_sum fun a0 _ => hKb a0 x'
        _ = _ := by simp
    rw [hT, integral_prod_symm F hF]
    calc ∫ x', ∫ x0, F (x0, x') ∂μ 0 ∂μ' ≤ ∫ x', A 0 * (∑ a0, ‖β a0 x'‖ ^ 2) ^ 2 ∂μ' := by
          refine integral_mono hF.integral_prod_right hQ fun x' => ?_
          simp only [hFpt]
          exact hL 0 (fun a0 => β a0 x')
      _ = A 0 * ∫ x', (∑ a0, ‖β a0 x'‖ ^ 2) ^ 2 ∂μ' := integral_const_mul _ _
      _ ≤ A 0 * (∑ a0, Real.sqrt (∫ x', (‖β a0 x'‖ ^ 2) ^ 2 ∂μ')) ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_sum_le μ' Finset.univ (fun a0 x' => ‖β a0 x'‖ ^ 2)
            (fun a0 => (hβm a0).norm.pow_const 2) (fun _ _ => sq_nonneg _) Kb hKb0 hKb) (hA 0)
      _ ≤ A 0 * (∑ a0, Real.sqrt A' * ∑ a', ‖c (Fin.insertNth 0 a0 a')‖ ^ 2) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
            (Finset.sum_le_sum fun a0 _ => ?_) 2) (hA 0)
          have e4 : ∫ x', (‖β a0 x'‖ ^ 2) ^ 2 ∂μ' = ∫ x', ‖β a0 x'‖ ^ 4 ∂μ' := by
            congr 1; funext x'; ring
          rw [e4]
          calc Real.sqrt (∫ x', ‖β a0 x'‖ ^ 4 ∂μ') ≤ Real.sqrt (A' * (∑ a', ‖c (Fin.insertNth 0 a0 a')‖ ^ 2) ^ 2) :=
                Real.sqrt_le_sqrt (hIH a0)
            _ = Real.sqrt A' * ∑ a', ‖c (Fin.insertNth 0 a0 a')‖ ^ 2 := by
                rw [Real.sqrt_mul hA', Real.sqrt_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      _ = (∏ i, A i) * (∑ a, ‖c a‖ ^ 2) ^ 2 := by
          rw [Fin.prod_univ_succAbove _ 0, sum_insertNth d (fun a => ‖c a‖ ^ 2), ← Finset.mul_sum, mul_pow,
            Real.sq_sqrt hA']
          ring
end ArtinGaloisProofs.FourthMomentBound
