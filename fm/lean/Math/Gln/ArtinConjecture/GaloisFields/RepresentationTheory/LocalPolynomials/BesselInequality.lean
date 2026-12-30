import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.BoundedLaurentPolynomials
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs

theorem ib {d : ℕ} (F : (Fin d → ℝ) → ℂ) (hF : Continuous F) (hb : ∃ M, ∀ θ, ‖F θ‖ ≤ M) : Integrable F (nu d) := by
  obtain ⟨M, hM⟩ := hb; exact integrable_nu F hF M hM

theorem bd_mul {X : Type} (F G : X → ℂ) (hF : ∃ M, ∀ θ, ‖F θ‖ ≤ M) (hG : ∃ M, ∀ θ, ‖G θ‖ ≤ M) :
    ∃ M, ∀ θ, ‖F θ * G θ‖ ≤ M := by
  obtain ⟨A, hA⟩ := hF; obtain ⟨B, hB⟩ := hG
  refine ⟨|A| * |B|, fun θ => ?_⟩
  rw [norm_mul]; exact mul_le_mul ((hA θ).trans (le_abs_self _)) ((hB θ).trans (le_abs_self _)) (norm_nonneg _)
    (abs_nonneg _)

theorem bd_conj {X : Type} (F : X → ℂ) (hF : ∃ M, ∀ θ, ‖F θ‖ ≤ M) : ∃ M, ∀ θ, ‖conj (F θ)‖ ≤ M := by
  obtain ⟨A, hA⟩ := hF; exact ⟨A, fun θ => by rw [Complex.norm_conj]; exact hA θ⟩

theorem bessel {d : ℕ} (ω : (Fin d → ℝ) → ℝ) (hω : Continuous ω) (hω0 : ∀ θ, 0 ≤ ω θ) (hωb : ∃ M, ∀ θ, ‖(ω θ : ℂ)‖ ≤ M)
    (K : ℝ) (hK : 0 < K) {ι : Type} (t : Finset ι) (f : ι → (Fin d → ℝ) → ℂ) (hf : ∀ i ∈ t, Continuous (f i))
    (hfb : ∀ i ∈ t, ∃ M, ∀ θ, ‖f i θ‖ ≤ M)
    (ho : ∀ i ∈ t, ∀ k ∈ t, ∫ θ, f i θ * conj (f k θ) * (ω θ : ℂ) ∂nu d = if i = k then (K : ℂ) else 0)
    (G : (Fin d → ℝ) → ℂ) (hG : Continuous G) (hGb : ∃ M, ∀ θ, ‖G θ‖ ≤ M) :
    ∑ i ∈ t, ‖∫ θ, f i θ * conj (G θ) * (ω θ : ℂ) ∂nu d‖ ^ 2 ≤ K * ∫ θ, ‖G θ‖ ^ 2 * ω θ ∂nu d := by
  set a : ι → ℂ := fun i => ∫ θ, f i θ * conj (G θ) * (ω θ : ℂ) ∂nu d with ha
  set c : ι → ℂ := fun i => conj (a i) / K with hc
  set P : (Fin d → ℝ) → ℂ := fun θ => ∑ i ∈ t, c i * f i θ with hP
  have hωc : Continuous fun θ => (ω θ : ℂ) := continuous_ofReal.comp hω
  have cont3 : ∀ (A B : (Fin d → ℝ) → ℂ), Continuous A → Continuous B → (∃ M, ∀ θ, ‖A θ‖ ≤ M) →
      (∃ M, ∀ θ, ‖B θ‖ ≤ M) → Integrable (fun θ => A θ * conj (B θ) * (ω θ : ℂ)) (nu d) := fun A B hA hB hAb hBb =>
    ib _ ((hA.mul (continuous_conj.comp hB)).mul hωc) (bd_mul _ _ (bd_mul _ _ hAb (bd_conj _ hBb)) hωb)
  have hpt : ∀ θ, (G θ - P θ) * conj (G θ - P θ) * (ω θ : ℂ) =
      G θ * conj (G θ) * (ω θ : ℂ) - ∑ i ∈ t, conj (c i) * (G θ * conj (f i θ) * (ω θ : ℂ)) -
        ∑ i ∈ t, c i * (f i θ * conj (G θ) * (ω θ : ℂ)) +
          ∑ i ∈ t, ∑ k ∈ t, c i * conj (c k) * (f i θ * conj (f k θ) * (ω θ : ℂ)) := by
    intro θ
    have e1 : conj (P θ) = ∑ i ∈ t, conj (c i) * conj (f i θ) := by
      simp only [hP, map_sum, map_mul]
    have e2 : G θ * conj (P θ) * (ω θ : ℂ) = ∑ i ∈ t, conj (c i) * (G θ * conj (f i θ) * (ω θ : ℂ)) := by
      rw [e1, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    have e3 : P θ * conj (G θ) * (ω θ : ℂ) = ∑ i ∈ t, c i * (f i θ * conj (G θ) * (ω θ : ℂ)) := by
      simp only [hP, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    have e4 : P θ * conj (P θ) * (ω θ : ℂ) =
        ∑ i ∈ t, ∑ k ∈ t, c i * conj (c k) * (f i θ * conj (f k θ) * (ω θ : ℂ)) := by
      have eP : P θ = ∑ i ∈ t, c i * f i θ := rfl
      rw [e1, eP, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [map_sub]
    linear_combination -e2 - e3 + e4
  have iG : Integrable (fun θ => G θ * conj (G θ) * (ω θ : ℂ)) (nu d) := cont3 _ _ hG hG hGb hGb
  have i2 : Integrable (fun θ => ∑ i ∈ t, conj (c i) * (G θ * conj (f i θ) * (ω θ : ℂ))) (nu d) :=
    integrable_finsetSum _ fun i hi => (cont3 _ _ hG (hf i hi) hGb (hfb i hi)).const_mul _
  have i3 : Integrable (fun θ => ∑ i ∈ t, c i * (f i θ * conj (G θ) * (ω θ : ℂ))) (nu d) :=
    integrable_finsetSum _ fun i hi => (cont3 _ _ (hf i hi) hG (hfb i hi) hGb).const_mul _
  have i4 : Integrable (fun θ => ∑ i ∈ t, ∑ k ∈ t, c i * conj (c k) * (f i θ * conj (f k θ) * (ω θ : ℂ))) (nu d) :=
    integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun k hk =>
      (cont3 _ _ (hf i hi) (hf k hk) (hfb i hi) (hfb k hk)).const_mul _
  have i12 : Integrable (fun θ => G θ * conj (G θ) * (ω θ : ℂ) -
      ∑ i ∈ t, conj (c i) * (G θ * conj (f i θ) * (ω θ : ℂ))) (nu d) := iG.sub i2
  have hintegrableThreeTerms : Integrable (fun θ => G θ * conj (G θ) * (ω θ : ℂ) -
      ∑ i ∈ t, conj (c i) * (G θ * conj (f i θ) * (ω θ : ℂ)) -
        ∑ i ∈ t, c i * (f i θ * conj (G θ) * (ω θ : ℂ))) (nu d) := i12.sub i3
  have hI : ∫ θ, (G θ - P θ) * conj (G θ - P θ) * (ω θ : ℂ) ∂nu d =
      (∫ θ, G θ * conj (G θ) * (ω θ : ℂ) ∂nu d) - ∑ i ∈ t, (a i * conj (a i)) / K := by
    simp only [hpt]
    rw [integral_add hintegrableThreeTerms i4, integral_sub i12 i3, integral_sub iG i2,
      integral_finsetSum _ fun i hi => (cont3 _ _ hG (hf i hi) hGb (hfb i hi)).const_mul _,
      integral_finsetSum _ fun i hi => (cont3 _ _ (hf i hi) hG (hfb i hi) hGb).const_mul _,
      integral_finsetSum _ fun i hi => integrable_finsetSum _ fun k hk =>
        (cont3 _ _ (hf i hi) (hf k hk) (hfb i hi) (hfb k hk)).const_mul _]
    simp only [integral_const_mul]
    rw [Finset.sum_congr rfl fun i hi => integral_finsetSum _ fun k hk =>
      (cont3 _ _ (hf i hi) (hf k hk) (hfb i hi) (hfb k hk)).const_mul _]
    simp only [integral_const_mul]
    have hGf : ∀ i, ∫ θ, G θ * conj (f i θ) * (ω θ : ℂ) ∂nu d = conj (a i) := by
      intro i
      rw [ha, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun θ => ?_)
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring
    have hfG : ∀ i, ∫ θ, f i θ * conj (G θ) * (ω θ : ℂ) ∂nu d = a i := fun i => rfl
    simp only [hGf, hfG]
    have hdd : ∑ i ∈ t, ∑ k ∈ t, c i * conj (c k) * ∫ θ, f i θ * conj (f k θ) * (ω θ : ℂ) ∂nu d =
        ∑ i ∈ t, c i * conj (c i) * K := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_congr rfl fun k hk => by rw [ho i hi k hk]]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, if_pos hi]
    rw [hdd]
    have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    have ee : ∀ i, conj (c i) * conj (a i) + c i * a i - c i * conj (c i) * K = a i * conj (a i) / K := by
      intro i; simp only [hc, map_div₀, Complex.conj_conj, Complex.conj_ofReal]; field_simp; ring
    have hs : ∑ i ∈ t, conj (c i) * conj (a i) + ∑ i ∈ t, c i * a i - ∑ i ∈ t, c i * conj (c i) * K =
        ∑ i ∈ t, a i * conj (a i) / K := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => ee i
    linear_combination -hs
  have hnorm : ∀ F : (Fin d → ℝ) → ℂ, ∀ θ, F θ * conj (F θ) * (ω θ : ℂ) = ((‖F θ‖ ^ 2 * ω θ : ℝ) : ℂ) := by
    intro F θ; rw [mul_conj, normSq_eq_norm_sq]; push_cast; ring
  have hofR : ∀ F : (Fin d → ℝ) → ℂ, ∫ θ, F θ * conj (F θ) * (ω θ : ℂ) ∂nu d =
      ((∫ θ, ‖F θ‖ ^ 2 * ω θ ∂nu d : ℝ) : ℂ) := by
    intro F
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun θ => hnorm F θ)
  have hpos : 0 ≤ (∫ θ, (G θ - P θ) * conj (G θ - P θ) * (ω θ : ℂ) ∂nu d).re := by
    rw [hofR (fun θ => G θ - P θ), ofReal_re]
    exact integral_nonneg fun θ => mul_nonneg (sq_nonneg _) (hω0 θ)
  rw [hI, sub_re, Complex.re_sum, hofR G, ofReal_re] at hpos
  have hre : ∀ i, (a i * conj (a i) / K).re = ‖a i‖ ^ 2 / K := by
    intro i
    rw [mul_conj, ← ofReal_div, ofReal_re, normSq_eq_norm_sq]
  simp only [hre] at hpos
  rw [← Finset.sum_div] at hpos
  have := (div_le_iff₀ hK).1 (by linarith : (∑ i ∈ t, ‖a i‖ ^ 2) / K ≤ ∫ θ, ‖G θ‖ ^ 2 * ω θ ∂nu d)
  linarith

theorem cs_sum {ω ι : Type} (Ω : Finset ω) (t : Finset ι) (c : ω → ℂ) (T : ω → ι → ℂ) :
    ∑ i ∈ t, ‖∑ o ∈ Ω, c o * T o i‖ ^ 2 ≤ Ω.card * ∑ o ∈ Ω, ‖c o‖ ^ 2 * ∑ i ∈ t, ‖T o i‖ ^ 2 := by
  have h1 : ∀ i, ‖∑ o ∈ Ω, c o * T o i‖ ^ 2 ≤ Ω.card * ∑ o ∈ Ω, ‖c o‖ ^ 2 * ‖T o i‖ ^ 2 := by
    intro i
    have a1 : ‖∑ o ∈ Ω, c o * T o i‖ ≤ ∑ o ∈ Ω, ‖c o‖ * ‖T o i‖ :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun o _ => norm_mul _ _))
    have a2 := Finset.sum_mul_sq_le_sq_mul_sq Ω (fun _ => (1 : ℝ)) fun o => ‖c o‖ * ‖T o i‖
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at a2
    calc ‖∑ o ∈ Ω, c o * T o i‖ ^ 2 ≤ (∑ o ∈ Ω, ‖c o‖ * ‖T o i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
      _ ≤ Ω.card * ∑ o ∈ Ω, (‖c o‖ * ‖T o i‖) ^ 2 := a2
      _ = _ := by simp only [mul_pow]
  calc ∑ i ∈ t, ‖∑ o ∈ Ω, c o * T o i‖ ^ 2 ≤ ∑ i ∈ t, Ω.card * ∑ o ∈ Ω, ‖c o‖ ^ 2 * ‖T o i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]

end ArtinGaloisProofs.a12_l7n_triv7
