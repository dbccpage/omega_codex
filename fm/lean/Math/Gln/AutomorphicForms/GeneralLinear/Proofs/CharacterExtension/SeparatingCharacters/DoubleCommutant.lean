import Gln.AutomorphicForms.GeneralLinear.CharacterExtension.Statement

open Filter Complex Set
open scoped Classical Topology NNReal ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparatingCharacters₂

def dc {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (S : Set A) : Subalgebra ℂ A :=
  Subalgebra.centralizer ℂ ((Subalgebra.centralizer ℂ S : Subalgebra ℂ A) : Set A)

theorem subset_doubleCommutant {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (S : Set A) : S ⊆ dc S := by
  intro x hx
  rw [dc, SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
  intro y hy
  exact (Subalgebra.mem_centralizer_iff ℂ |>.1 hy x hx).symm

theorem doubleCommutant_mul_comm {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (S : Set A) (hS : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (x y : dc S) : x * y = y * x := by
  apply Subtype.ext
  have hy : (y : A) ∈ (Subalgebra.centralizer ℂ S : Subalgebra ℂ A) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro s hs
    have hs' : s ∈ (Subalgebra.centralizer ℂ S : Subalgebra ℂ A) := by
      rw [Subalgebra.mem_centralizer_iff]
      intro t ht
      exact hS t ht s hs
    exact Subalgebra.mem_centralizer_iff ℂ |>.1 y.2 s hs'
  exact (Subalgebra.mem_centralizer_iff ℂ |>.1 x.2 y hy).symm

theorem isClosed_doubleCommutant {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (S : Set A) : IsClosed (dc S : Set A) :=
  Set.isClosed_centralizer _

theorem exists_char {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A] (S : Set A)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) (a : dc S) (K c : ℝ) (hK : 0 < K) (hc : 0 < c)
    (hpow : ∀ n : ℕ, K * c ^ n ≤ ‖(a : A) ^ n‖) :
    ∃ ω : dc S →ₐ[ℂ] ℂ, (∀ x : dc S, ‖ω x‖ ≤ ‖(x : A)‖) ∧ ω a ≠ 0 := by
  letI : NormedCommRing (dc S) := { (inferInstance : NormedRing (dc S)) with mul_comm := doubleCommutant_mul_comm S hS }
  haveI : CompleteSpace (dc S) := (isClosed_doubleCommutant S).completeSpace_coe
  haveI : Nontrivial A := NormOneClass.nontrivial
  haveI : Nontrivial (dc S) := inferInstance
  have hrad : spectralRadius ℂ a ≠ 0 := by
    intro h0
    have ht := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a
    rw [h0] at ht
    have h1 : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (‖a ^ n‖ ^ (1 / (n : ℝ))) < ENNReal.ofReal (c / 2) :=
      ht.eventually (gt_mem_nhds (by simpa using half_pos hc))
    have h2 : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n < K :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds hK)
    obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and (h2.and (eventually_gt_atTop 0))).exists
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn3
    have h3 : ‖a ^ n‖ ^ (1 / (n : ℝ)) < c / 2 := (ENNReal.ofReal_lt_ofReal_iff (half_pos hc)).1 hn1
    have h4 : ‖a ^ n‖ < (c / 2) ^ n := by
      have h5 := Real.rpow_lt_rpow (by positivity) h3 hn0
      rw [← Real.rpow_mul (norm_nonneg _), one_div, inv_mul_cancel₀ hn0.ne', Real.rpow_one, Real.rpow_natCast] at h5
      exact h5
    have h6 : K * c ^ n ≤ ‖a ^ n‖ := hpow n
    have h7 : (c / 2) ^ n = (1 / 2 : ℝ) ^ n * c ^ n := by rw [← mul_pow]; congr 1; ring
    have h8 : 0 < c ^ n := pow_pos hc n
    nlinarith
  obtain ⟨z, hz, hzr⟩ := spectrum.exists_nnnorm_eq_spectralRadius a
  obtain ⟨f, hf⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.1 hz
  refine ⟨WeakDual.CharacterSpace.toAlgHom f, fun x => ?_, ?_⟩
  · have h1 := (WeakDual.toStrongDual (f : WeakDual ℂ (dc S))).le_opNorm x
    have h2 := WeakDual.CharacterSpace.norm_le_norm_one f
    have h3 : ‖(1 : dc S)‖ = 1 := by
      show ‖((1 : dc S) : A)‖ = 1
      simp
    rw [h3] at h2
    calc ‖f x‖ ≤ ‖WeakDual.toStrongDual (f : WeakDual ℂ (dc S))‖ * ‖x‖ := h1
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖(x : A)‖ := by rw [one_mul]; rfl
  · show f a ≠ 0
    rw [hf]
    intro h0
    rw [h0] at hzr
    exact hrad (by simpa using hzr.symm)

end GeneralLinearForms.Proofs₂.SeparatingCharacters₂
