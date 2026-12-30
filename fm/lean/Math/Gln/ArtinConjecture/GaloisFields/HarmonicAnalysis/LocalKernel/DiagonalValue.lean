import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalKernel.Translation
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalKernelBound

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem haar : μ.IsHaarMeasure :=
  Measure.isHaarMeasure_of_isCompact_nonempty_interior μ Set.univ isCompact_univ
    (by rw [interior_univ]; exact Set.univ_nonempty) (by simp) (by simp)

theorem rinv : μ.IsMulRightInvariant := by
  haveI := haar μ
  refine ⟨fun g => ?_⟩
  have h := Measure.isMulLeftInvariant_eq_smul (μ.map (· * g)) μ
  have hm : Measurable (· * g : G → G) := measurable_mul_const g
  have h1 : (μ.map (· * g)) Set.univ = 1 := by rw [Measure.map_apply hm MeasurableSet.univ]; simp
  have h2 := congrArg (fun ν : Measure G => ν Set.univ) h
  simp only [h1, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at h2
  have h3 : Measure.haarScalarFactor (μ.map (· * g)) μ = 1 := by
    have : ((Measure.haarScalarFactor (μ.map (· * g)) μ : NNReal) : ENNReal) = 1 := by
      simpa [ENNReal.smul_def] using h2.symm
    exact_mod_cast this
  rw [h3, one_smul] at h
  exact h

theorem integral_mul_mul_eq_self (a b : G) (F : G → ℂ) : ∫ x, F (a * x * b) ∂μ = ∫ x, F x ∂μ := by
  haveI := rinv μ
  rw [integral_mul_left_eq_self (fun y => F (y * b)) a, integral_mul_right_eq_self F b]

variable (E : ℕ → Submodule ℂ (G → ℂ)) (hE : Monotone E)
  (hinv : ∀ k, ∀ f ∈ E k, ∀ a b, (fun x => f (a * x * b)) ∈ E k)
  {d : ℕ} (e : Fin d → G → ℂ) (hc : ∀ a, Continuous (e a))
  (hon : ∀ a b, ∫ x, e a x * conj (e b x) ∂μ = if a = b then 1 else 0)
  (j : Fin d → ℕ) (L : ℕ) (hj : ∀ a, j a ≤ L ∧ e a ∈ E (j a))
  (hsp : ∀ k ≤ L, E k = Submodule.span ℂ (e '' {a | j a ≤ k}))
include hE hinv hc hon hj hsp

theorem exists_unitary_translation_matrix (a b : G) : ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ, (∀ c c', U c c' ≠ 0 → j c = j c') ∧
    ∀ c x, e c (a * x * b) = ∑ c', U c c' * e c' x := by
  have := transl μ e hc hon E hE j L hj hsp (fun x => a * x * b) (fun x => a⁻¹ * x * b⁻¹)
    (by fun_prop) (by fun_prop) (fun x => by group) (integral_mul_mul_eq_self μ a b) (integral_mul_mul_eq_self μ a⁻¹ b⁻¹)
    (fun k f hf => hinv k f hf a b) (fun k f hf => hinv k f hf a⁻¹ b⁻¹)
  exact this

theorem kern_move (w : ℕ → ℂ) (x y y' : G) :
    ∑ c, w (j c) * (conj (e c (x * y)) * e c (x * y')) = ∑ c, w (j c) * (conj (e c y) * e c y') := by
  obtain ⟨U, hU, hb, hx⟩ := exists_unitary_translation_matrix μ E hE hinv e hc hon j L hj hsp x 1
  have h1 : ∀ c z, e c (x * z) = ∑ c', U c c' * e c' z := fun c z => by rw [← hx c z, mul_one]
  simp_rw [h1]
  exact weighted_sum_unitary_invariant U hU j hb w _ _

theorem lev (k : ℕ) (x : G) :
    ∑ a ∈ Finset.univ.filter (j · = k), ‖e a x‖ ^ 2 = (Finset.univ.filter (j · = k)).card := by
  set s : G → ℝ := fun x => ∑ a ∈ Finset.univ.filter (j · = k), ‖e a x‖ ^ 2 with hs
  have hsc : ∀ z, ((s z : ℝ) : ℂ) = ∑ c, (fun l => if l = k then (1 : ℂ) else 0) (j c) * (conj (e c z) * e c z) := by
    intro z
    simp only [hs, Finset.sum_filter, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    split_ifs <;> simp [Complex.conj_mul']
  have hconst : ∀ z, s z = s 1 := by
    intro z
    have := kern_move μ E hE hinv e hc hon j L hj hsp (fun l => if l = k then (1 : ℂ) else 0) z 1 1
    rw [mul_one] at this
    exact_mod_cast ((hsc z).trans this).trans (hsc 1).symm
  have h1 : ∀ a, ∫ z, ‖e a z‖ ^ 2 ∂μ = 1 := by
    intro a
    have h0 := hon a a
    rw [if_pos rfl] at h0
    simp_rw [Complex.mul_conj'] at h0
    have h2 : ∫ z, ((‖e a z‖ ^ 2 : ℝ) : ℂ) ∂μ = 1 := by rw [← h0]; push_cast; rfl
    rw [integral_complex_ofReal] at h2; exact_mod_cast h2
  have hint : ∫ z, s z ∂μ = (Finset.univ.filter (j · = k)).card := by
    simp only [hs]
    rw [integral_finset_sum]
    · simp [h1]
    · intro a _
      exact ((hc a).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h3 : ∫ z, s z ∂μ = s 1 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hconst)]; simp
  change s x = _
  rw [hconst x, ← h3, hint]

end ArtinGaloisProofs.LocalKernelBound
