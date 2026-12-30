import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Specialization.Transcendence
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.RiemannRochHypotheses

noncomputable section

namespace PadicSections
namespace G
namespace PolynomialDegreeDimensionCount

open B UltralimitFunctionField Polynomial

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem deg_nsmul (D : HDiv K F) (n : ℕ) : (n • D).deg = n * D.deg := by
  induction n with
  | zero => simp [HDiv.deg]
  | succ n ih =>
    rw [succ_nsmul, divisor_deg_add₁₃, ih]
    push_cast
    ring

theorem natDeg_le {P : K[X]} {n : ℕ} (hP : P ∈ degreeLT K (n + 1)) : P.natDegree ≤ n := by
  by_cases h0 : P = 0
  · simp [h0]
  · have := (natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1 hP)
    omega

theorem aeval_mul_mem {D : HDiv K F} {t w : F} {n : ℕ} (h : ∀ a < n, t ^ a * w ∈ LSp D)
    {P : K[X]} (hP : P ∈ degreeLT K n) : aeval t P * w ∈ LSp D := by
  by_cases h0 : P = 0
  · simp [h0]
  · have hd : P.natDegree < n := (natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1 hP)
    rw [aeval_eq_sum_range' hd, Finset.sum_mul]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ (h a (Finset.mem_range.1 ha))

theorem aeval_mem_adj {t : F} (P : K[X]) :
    aeval t P ∈ IntermediateField.adjoin K ({t} : Set F) :=
  IntermediateField.algebra_adjoin_le_adjoin K {t} (Polynomial.aeval_mem_adjoin_singleton K t)


theorem count {g : ℤ} (hK : IsAlgClosed K) (hF : IsFunField K F) (hG : IsGenus K F g)
    {t y x : F} {m e N : ℕ} (hm : 1 ≤ m) (ht : functionDegree₂ K F t = m) (hy : functionDegree₂ K F y ≤ e)
    (hind : LinearIndependent (IntermediateField.adjoin K ({t} : Set F))
      (fun b : Fin m => y ^ (b : ℕ)))
    (hx : functionDegree₂ K F x ≤ N) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree ≤ N + m * e ∧ ∃ Q : Fin m → K[X],
      (∀ b, (Q b).natDegree ≤ N + m * e) ∧
        aeval t P * x = ∑ b, aeval t (Q b) * y ^ (b : ℕ) := by
  obtain ⟨n, hn⟩ : ∃ n, n = N + m * e := ⟨_, rfl⟩
  rw [← hn]
  by_cases hx0 : x = 0
  · exact ⟨1, one_ne_zero, by simp, fun _ => 0, fun _ => by simp, by simp [hx0]⟩
  have htr : Transcendental K t := RiemannRochSpaceProducts₂.transc hF (by omega)
  have htr' : ∀ P : K[X], aeval t P = 0 → P = 0 := fun P h => (transcendental_iff.1 htr) P h
  obtain ⟨Dt, hDt0, hDtd, hDt⟩ := RiemannRochSpaceProducts₂.pole hK hF hG (le_of_eq ht)
  obtain ⟨Dy, hDy0, hDyd, hDy⟩ := RiemannRochSpaceProducts₂.pole hK hF hG hy
  obtain ⟨Ex, hEx0, hExd, hEx⟩ := RiemannRochSpaceProducts₂.pole hK hF hG hx
  obtain ⟨D, hD⟩ : ∃ D : HDiv K F, D = n • Dt + (m • Dy + Ex) := ⟨_, rfl⟩
  have hDV : ∀ V, D V = n * Dt V + (m * Dy V + Ex V) := fun V => by
    rw [hD]; simp [Finsupp.add_apply, Finsupp.smul_apply]
  have hmonA : ∀ b : Fin m, ∀ a < n + 1, t ^ a * y ^ (b : ℕ) ∈ LSp D := by
    intro b a ha
    apply Submodule.subset_span
    refine RiemannRochSpaceProducts₂.inRiemannRoch_of_le (RiemannRochSpaceProducts₂.inRiemannRoch_mul (RiemannRochSpaceProducts₂.inL_pow hDt a)
      (RiemannRochSpaceProducts₂.inL_pow hDy b)) ?_
    intro V
    rw [hDV]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    have h1 : (a : ℤ) * Dt V ≤ n * Dt V :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : a ≤ n)) (hDt0 V)
    have h2 : ((b : ℕ) : ℤ) * Dy V ≤ m * Dy V :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast b.2.le) (hDy0 V)
    linarith [hEx0 V]
  have hmonB : ∀ a < n + 1, t ^ a * x ∈ LSp D := by
    intro a ha
    apply Submodule.subset_span
    refine RiemannRochSpaceProducts₂.inRiemannRoch_of_le (RiemannRochSpaceProducts₂.inRiemannRoch_mul (RiemannRochSpaceProducts₂.inL_pow hDt a) hEx) ?_
    intro V
    rw [hDV]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    have h1 : (a : ℤ) * Dt V ≤ n * Dt V :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : a ≤ n)) (hDt0 V)
    have h2 : (0 : ℤ) ≤ m * Dy V := mul_nonneg (by positivity) (hDy0 V)
    linarith
  let W := degreeLT K (n + 1)
  let φB : W →ₗ[K] F := (LinearMap.mulRight K x) ∘ₗ (aeval t).toLinearMap ∘ₗ W.subtype
  let φA : (Fin m → W) →ₗ[K] F := ∑ b : Fin m, (LinearMap.mulRight K (y ^ (b : ℕ))) ∘ₗ
    (aeval t).toLinearMap ∘ₗ W.subtype ∘ₗ LinearMap.proj b
  have eA : ∀ Q, φA Q = ∑ b, aeval t (Q b : K[X]) * y ^ (b : ℕ) := fun Q => by simp [φA]
  have eB : ∀ P, φB P = aeval t (P : K[X]) * x := fun P => by simp [φB]
  have iB : Function.Injective φB := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro P hP
    rw [eB] at hP
    exact Subtype.ext (htr' _ ((mul_eq_zero.1 hP).resolve_right hx0))
  have iA : Function.Injective φA := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Q hQ
    rw [eA] at hQ
    have h3 := Fintype.linearIndependent_iff.1 hind
      (fun b => ⟨aeval t (Q b : K[X]), aeval_mem_adj _⟩) (by
        rw [← hQ]
        exact Finset.sum_congr rfl fun b _ => rfl)
    funext b
    exact Subtype.ext (htr' _ (congrArg Subtype.val (h3 b)))
  have rA : LinearMap.range φA ≤ LSp D := by
    rintro _ ⟨Q, rfl⟩
    rw [eA]
    exact Submodule.sum_mem _ fun b _ => aeval_mul_mem (hmonA b) (Q b).2
  have rB : LinearMap.range φB ≤ LSp D := by
    rintro _ ⟨P, rfl⟩
    rw [eB]
    exact aeval_mul_mem hmonB P.2
  have fW : Module.finrank K W = n + 1 := by
    rw [(degreeLTEquiv K (n + 1)).finrank_eq, Module.finrank_fin_fun]
  have fA : Module.finrank K (LinearMap.range φA) = m * (n + 1) := by
    rw [LinearMap.finrank_range_of_inj iA, Module.finrank_pi_fintype]
    simp [fW]
  have fB : Module.finrank K (LinearMap.range φB) = n + 1 := by
    rw [LinearMap.finrank_range_of_inj iB, fW]
  have : FiniteDimensional K (LSp D) := (hG.1 D).1
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range φA) (LinearMap.range φB)
  have hle : Module.finrank K ↥(LinearMap.range φA ⊔ LinearMap.range φB) ≤
      Module.finrank K (LSp D) :=
    Submodule.finrank_mono (sup_le rA rB)
  have hup := UltralimitFunctionField.riemannRochUpperBound_holds K F hK hF D
  have hdD : D.deg = n * Dt.deg + (m * Dy.deg + Ex.deg) := by
    rw [hD, divisor_deg_add₁₃, divisor_deg_add₁₃, deg_nsmul, deg_nsmul]
  have n1 : 0 ≤ Dt.deg := divisor_deg_nonneg hDt0
  have n2 : 0 ≤ Dy.deg := divisor_deg_nonneg hDy0
  have n3 : 0 ≤ Ex.deg := divisor_deg_nonneg hEx0
  have b1 : (n : ℤ) * Dt.deg ≤ n * m := mul_le_mul_of_nonneg_left hDtd (by positivity)
  have b2 : (m : ℤ) * Dy.deg ≤ m * e := mul_le_mul_of_nonneg_left hDyd (by positivity)
  have hmax : max 0 (D.deg + 1) ≤ (n : ℤ) * m + m * e + N + 1 := by
    apply max_le
    · positivity
    · linarith
  have hinf : LinearMap.range φA ⊓ LinearMap.range φB ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot, fA, fB] at hsup
    have c1 : ((m * (n + 1) + (n + 1) : ℕ) : ℤ) = (n : ℤ) * m + m + n + 1 := by push_cast; ring
    have c2 : (n : ℤ) = N + m * e := by rw [hn]; push_cast; ring
    have c3 : (Module.finrank K ↥(LinearMap.range φA ⊔ LinearMap.range φB) : ℤ) =
        ((m * (n + 1) + (n + 1) : ℕ) : ℤ) := by rw [← hsup]; simp
    have c4 : (Module.finrank K ↥(LinearMap.range φA ⊔ LinearMap.range φB) : ℤ) ≤
        Module.finrank K (LSp D) := by exact_mod_cast hle
    have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨⟨Q, hQ⟩, ⟨P, hP⟩⟩ := Submodule.mem_inf.1 hz
  refine ⟨(P : K[X]), ?_, natDeg_le P.2, fun b => (Q b : K[X]), fun b => natDeg_le (Q b).2, ?_⟩
  · intro h
    apply hz0
    rw [← hP, eB, h, map_zero, zero_mul]
  · rw [← eB, ← eA, hP, hQ]

end PolynomialDegreeDimensionCount
end G
end PadicSections
