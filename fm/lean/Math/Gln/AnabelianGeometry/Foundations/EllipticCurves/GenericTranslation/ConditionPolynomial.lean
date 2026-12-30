import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GenericTranslation.QuadraticIdentity
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels

section F
variable {S : Type} [NormedField S] [IsUltrametricDist S]

def TranslateValuePolynomial (la u v c : S) : S[X] :=
  QuadraticSqSubLegendreCubic la (c - u) (-(2 * c * u) - (u ^ 2 - 2 * (1 + la) * u + la)) (c * u ^ 2 - la * u) (4 * v ^ 2)

def TranslateFixedPolynomial (la u v : S) : S[X] :=
  CubicSqSubLegendreCubic la (-(3 * u)) (2 * (1 + la) * u - la) (-(la * u)) (4 * v ^ 2)

theorem norm_x_sub_eq_one_of_translateValuePolynomial {la u v m n c : S} (h2 : ‖(2 : S)‖ = 1) (hmu : ‖m - u‖ = 1)
    (hn : n ^ 2 = m * (m - 1) * (m - la)) (hv2 : v ^ 2 = u * (u - 1) * (u - la))
    (hx : ‖((n - -v) / (m - u)) ^ 2 + (1 + la) - m - u‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hn1 : ‖n‖ ≤ 1) (hv1 : ‖v‖ ≤ 1)
    (hq : ‖(TranslateValuePolynomial la u v c).eval m‖ = 1) : ‖((n - -v) / (m - u)) ^ 2 + (1 + la) - m - u - c‖ = 1 := by
  rw [TranslateValuePolynomial, eval_quadraticSqSubLegendreCubic] at hq
  exact norm_x_sub_point_sub_eq_one h2 hmu hn hv2 hx hc hn1 hv1 (by ring) hq

theorem norm_x_sub_eq_one_of_translateFixedPolynomial {la u v m n : S} (h2 : ‖(2 : S)‖ = 1) (hmu : ‖m - u‖ = 1)
    (hn : n ^ 2 = m * (m - 1) * (m - la)) (hv2 : v ^ 2 = u * (u - 1) * (u - la))
    (hx : ‖((n - -v) / (m - u)) ^ 2 + (1 + la) - m - u‖ ≤ 1) (hm : ‖m‖ ≤ 1) (hn1 : ‖n‖ ≤ 1) (hv1 : ‖v‖ ≤ 1)
    (hq : ‖(TranslateFixedPolynomial la u v).eval m‖ = 1) : ‖((n - -v) / (m - u)) ^ 2 + (1 + la) - m - u - m‖ = 1 := by
  rw [TranslateFixedPolynomial, eval_cubicSqSubLegendreCubic] at hq
  exact norm_x_sub_point_sub_eq_one h2 hmu hn hv2 hx hm hn1 hv1 (by ring) hq

theorem norm_four_eq_one_of_norm_two (h2 : ‖(2 : S)‖ = 1) : ‖(4 : S)‖ = 1 := by
  rw [show (4 : S) = 2 * 2 by norm_num, norm_mul, h2, one_mul]

theorem translateValuePolynomial_unit_leadingCoeff {la u v c : S} (h2 : ‖(2 : S)‖ = 1) (hla : ‖la‖ = 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ = 1)
    (hc : ‖c‖ ≤ 1) (hα : ‖c - u‖ = 1 ∨ c - u = 0) :
    0 < (TranslateValuePolynomial la u v c).natDegree ∧ ‖(TranslateValuePolynomial la u v c).leadingCoeff‖ = 1 ∧
      HasIntegralCoeffs₂ (TranslateValuePolynomial la u v c) := by
  have u2 : ‖u ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
  have h1la : ‖1 + la‖ ≤ 1 := ultrametric_norm_add_le_of_le₁₁ norm_one.le hla.le
  have hβ : ‖-(2 * c * u) - (u ^ 2 - 2 * (1 + la) * u + la)‖ ≤ 1 :=
    ultrametric_norm_sub_le_of_le₈ (by rw [norm_neg]; exact norm_mul_le_of_le_one_of_le₄ (norm_mul_le_of_le_one_of_le₄ h2.le hc) hu)
      (ultrametric_norm_add_le_of_le₁₁ (ultrametric_norm_sub_le_of_le₈ u2 (norm_mul_le_of_le_one_of_le₄ (norm_mul_le_of_le_one_of_le₄ h2.le h1la) hu)) hla.le)
  have hγ : ‖c * u ^ 2 - la * u‖ ≤ 1 := ultrametric_norm_sub_le_of_le₈ (norm_mul_le_of_le_one_of_le₄ hc u2) (norm_mul_le_of_le_one_of_le₄ hla.le hu)
  have hκ : ‖4 * v ^ 2‖ = 1 := by rw [norm_mul, norm_pow, norm_four_eq_one_of_norm_two h2, hv]; norm_num
  exact quadraticSqSubLegendreCubic_unit_leadingCoeff hla.le (ultrametric_norm_sub_le_of_le₈ hc hu) hβ hγ hκ hα

theorem translateFixedPolynomial_unit_leadingCoeff {la u v : S} (h2 : ‖(2 : S)‖ = 1) (hla : ‖la‖ = 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ = 1) :
    0 < (TranslateFixedPolynomial la u v).natDegree ∧ ‖(TranslateFixedPolynomial la u v).leadingCoeff‖ = 1 ∧
      HasIntegralCoeffs₂ (TranslateFixedPolynomial la u v) := by
  have h1la : ‖1 + la‖ ≤ 1 := ultrametric_norm_add_le_of_le₁₁ norm_one.le hla.le
  have h3 : ‖(3 : S)‖ ≤ 1 := by
    rw [show (3 : S) = 1 + 1 + 1 by norm_num]
    exact ultrametric_norm_add_le_of_le₁₁ (ultrametric_norm_add_le_of_le₁₁ norm_one.le norm_one.le) norm_one.le
  have hκ : ‖4 * v ^ 2‖ ≤ 1 := by rw [norm_mul, norm_pow, norm_four_eq_one_of_norm_two h2, hv]; norm_num
  exact cubicSqSubLegendreCubic_unit_leadingCoeff hla.le (by rw [norm_neg]; exact norm_mul_le_of_le_one_of_le₄ h3 hu)
    (ultrametric_norm_sub_le_of_le₈ (norm_mul_le_of_le_one_of_le₄ (norm_mul_le_of_le_one_of_le₄ h2.le h1la) hu) hla.le)
    (by rw [norm_neg]; exact norm_mul_le_of_le_one_of_le₄ hla.le hu) hκ
end F

section P
variable {S : Type} [NormedField S] [IsUltrametricDist S]

theorem exists_unit_values_translate_polynomials [IsAlgClosed S] {la x₀ y₀ a₀ b₀ : S} (J : Finset S) (h2 : ‖(2 : S)‖ = 1) (hla : ‖la‖ = 1)
    (hx₀ : ‖x₀‖ ≤ 1) (hy₀ : ‖y₀‖ = 1) (ex : y₀ ^ 2 = x₀ * (x₀ - 1) * (x₀ - la))
    (ha₀ : ‖a₀‖ ≤ 1) (hb₀ : ‖b₀‖ = 1) (ea : b₀ ^ 2 = a₀ * (a₀ - 1) * (a₀ - la))
    (hJ : ∀ c ∈ J, ‖c‖ ≤ 1 ∧ ‖x₀ - c‖ = 1 ∧ ‖a₀ - c‖ = 1) :
    ∃ m, ‖m‖ ≤ 1 ∧ ‖m - x₀‖ = 1 ∧ ‖m - a₀‖ = 1 ∧ ‖m * (m - 1) * (m - la)‖ = 1 ∧ (∀ c ∈ J, ‖m - c‖ = 1) ∧
      (∀ c ∈ insert x₀ (insert 0 (insert 1 (insert la J))), ‖(TranslateValuePolynomial la x₀ y₀ c).eval m‖ = 1) ∧
      (∀ c ∈ insert 0 (insert 1 (insert la J)), ‖(TranslateValuePolynomial la a₀ b₀ c).eval m‖ = 1) ∧
      ‖(TranslateFixedPolynomial la a₀ b₀).eval m‖ = 1 := by
  obtain ⟨ux, ux1, uxl⟩ := norm_legendre_factors_eq_one ex hy₀ hx₀ hla.le
  obtain ⟨ua, ua1, ual⟩ := norm_legendre_factors_eq_one ea hb₀ ha₀ hla.le
  have hT : ∀ c ∈ insert x₀ (insert 0 (insert 1 (insert la J))), ‖c‖ ≤ 1 ∧ (‖c - x₀‖ = 1 ∨ c - x₀ = 0) := by
    intro c hc
    simp only [Finset.mem_insert] at hc
    rcases hc with rfl | rfl | rfl | rfl | hc
    · exact ⟨hx₀, Or.inr (sub_self _)⟩
    · exact ⟨by simp, Or.inl (by rw [zero_sub, norm_neg, ux])⟩
    · exact ⟨norm_one.le, Or.inl (by rw [norm_sub_rev, ux1])⟩
    · exact ⟨hla.le, Or.inl (by rw [norm_sub_rev, uxl])⟩
    · obtain ⟨h1, h2', -⟩ := hJ c hc
      exact ⟨h1, Or.inl (by rw [norm_sub_rev, h2'])⟩
  have hS : ∀ c ∈ insert 0 (insert 1 (insert la J)), ‖c‖ ≤ 1 ∧ (‖c - a₀‖ = 1 ∨ c - a₀ = 0) := by
    intro c hc
    simp only [Finset.mem_insert] at hc
    rcases hc with rfl | rfl | rfl | hc
    · exact ⟨by simp, Or.inl (by rw [zero_sub, norm_neg, ua])⟩
    · exact ⟨norm_one.le, Or.inl (by rw [norm_sub_rev, ua1])⟩
    · exact ⟨hla.le, Or.inl (by rw [norm_sub_rev, ual])⟩
    · obtain ⟨h1, -, h3⟩ := hJ c hc
      exact ⟨h1, Or.inl (by rw [norm_sub_rev, h3])⟩
  have hg3 : (ScaledLegendreCubic la 1).natDegree = 3 := natDegree_cubic one_ne_zero
  have hgl : (ScaledLegendreCubic la 1).leadingCoeff = 1 := leadingCoeff_cubic one_ne_zero
  have hgood : ∀ P ∈ (({X - C x₀, X - C a₀, ScaledLegendreCubic la 1} : Finset S[X]) ∪ J.image (fun c => X - C c)) ∪
      ((insert x₀ (insert 0 (insert 1 (insert la J)))).image (TranslateValuePolynomial la x₀ y₀) ∪
        ((insert 0 (insert 1 (insert la J))).image (TranslateValuePolynomial la a₀ b₀) ∪ {TranslateFixedPolynomial la a₀ b₀})),
      0 < P.natDegree ∧ ‖P.leadingCoeff‖ = 1 ∧ HasIntegralCoeffs₂ P := by
    intro P hP
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hP
    rcases hP with ((rfl | rfl | rfl) | ⟨c, hc, rfl⟩) | (⟨c, hc, rfl⟩ | (⟨c, hc, rfl⟩ | rfl))
    · exact X_sub_C_unit_leadingCoeff hx₀
    · exact X_sub_C_unit_leadingCoeff ha₀
    · exact ⟨by rw [hg3]; omega, by rw [hgl, norm_one], hasIntegralCoeffs_scaledLegendreCubic hla.le norm_one.le⟩
    · exact X_sub_C_unit_leadingCoeff (hJ c hc).1
    · have hc' : c ∈ insert x₀ (insert 0 (insert 1 (insert la J))) := by simpa only [Finset.mem_insert] using hc
      exact translateValuePolynomial_unit_leadingCoeff h2 hla hx₀ hy₀ (hT c hc').1 (hT c hc').2
    · have hc' : c ∈ insert 0 (insert 1 (insert la J)) := by simpa only [Finset.mem_insert] using hc
      exact translateValuePolynomial_unit_leadingCoeff h2 hla ha₀ hb₀ (hS c hc').1 (hS c hc').2
    · exact translateFixedPolynomial_unit_leadingCoeff h2 hla ha₀ hb₀
  obtain ⟨m, hm, hall⟩ := exists_forall_norm_eval_eq_one _ (fun P => P) (fun P hP => (hgood P hP).2.1) (fun P hP => (hgood P hP).2.2)
    ⟨ScaledLegendreCubic la 1, Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)), by rw [hg3]; omega⟩
  have e1 := hall (X - C x₀) (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)))
  have e2 := hall (X - C a₀) (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)))
  have e3 := hall (ScaledLegendreCubic la 1) (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)))
  simp only [eval_sub, eval_X, eval_C] at e1 e2
  rw [eval_scaledLegendreCubic, one_mul] at e3
  refine ⟨m, hm, e1, e2, e3, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, ?_⟩
  · have := hall (X - C c) (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨c, hc, rfl⟩)))
    simpa only [eval_sub, eval_X, eval_C] using this
  · exact hall _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨c, hc, rfl⟩)))
  · exact hall _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image.2 ⟨c, hc, rfl⟩))))
  · exact hall _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
end P

end PadicSections.G.LocalCurveModels
