import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion

open Filter MeasureTheory
open scoped Classical Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyCosetLemma

theorem key {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [MeasurableSpace H] [BorelSpace H] (μ : Measure G) (ν : Measure H) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] [ν.IsHaarMeasure] [ν.IsInvInvariant] (j : H →* G) (π : G → H) (F : G → ℂ)
    (hj : Continuous j) (hπ : Continuous π) (hπj : ∀ y x, π (y * j x) = π y * x) (hF : Continuous F)
    (KF : Set G) (hKF : IsCompact KF) (hF0 : ∀ y ∉ KF, F y = 0) (b : H → ℂ) (hb : Continuous b)
    (Kb : Set H) (hKb : IsCompact Kb) (hb0 : ∀ x ∉ Kb, b x = 0) (h0 : ∀ y, ∫ x, F (y * j x) ∂ν = 0) :
    (∫ y, F y ∂μ) * ∫ x, b x ∂ν = 0 := by
  have hKx : IsCompact (Kb⁻¹ * π '' KF) := hKb.inv.mul (hKF.image hπ)
  have hKy : IsCompact (KF * (j '' (Kb⁻¹ * π '' KF))⁻¹) := hKF.mul (hKx.image hj).inv
  have e1 : ∀ y, ∫ x, F y * b (π y * x⁻¹) ∂ν = F y * ∫ x, b x ∂ν := by
    intro y
    rw [integral_const_mul]
    congr 1
    rw [integral_inv_eq_self (fun x => b (π y * x)) ν, integral_mul_left_eq_self]
  have s1 : ∫ y, ∫ x, F y * b (π y * x⁻¹) ∂ν ∂μ = ∫ x, ∫ y, F y * b (π y * x⁻¹) ∂μ ∂ν := by
    refine integral_integral_swap_of_hasCompactSupport (f := fun y x => F y * b (π y * x⁻¹)) ?_ ?_
    · exact (hF.comp continuous_fst).mul (hb.comp ((hπ.comp continuous_fst).mul continuous_snd.inv))
    · refine HasCompactSupport.intro (hKF.prod hKx) ?_
      rintro ⟨y, x⟩ hyx
      show F y * b (π y * x⁻¹) = 0
      by_contra hne
      have hy : y ∈ KF := by by_contra h; exact hne (by rw [hF0 y h, zero_mul])
      have hx : π y * x⁻¹ ∈ Kb := by by_contra h; exact hne (by rw [hb0 _ h, mul_zero])
      exact hyx ⟨hy, Set.mem_mul.2 ⟨(π y * x⁻¹)⁻¹, Set.inv_mem_inv.2 hx, π y, ⟨y, hy, rfl⟩, by group⟩⟩
  have e2 : ∀ x, ∫ y, F y * b (π y * x⁻¹) ∂μ = ∫ y, F (y * j x) * b (π y) ∂μ := by
    intro x
    rw [← integral_mul_right_eq_self (fun y => F y * b (π y * x⁻¹)) (j x)]
    congr 1
    funext y
    rw [hπj, mul_inv_cancel_right]
  have s2 : ∫ x, ∫ y, F (y * j x) * b (π y) ∂μ ∂ν = ∫ y, ∫ x, F (y * j x) * b (π y) ∂ν ∂μ := by
    refine integral_integral_swap_of_hasCompactSupport (f := fun x y => F (y * j x) * b (π y)) ?_ ?_
    · exact (hF.comp (continuous_snd.mul (hj.comp continuous_fst))).mul (hb.comp (hπ.comp continuous_snd))
    · refine HasCompactSupport.intro (hKx.prod hKy) ?_
      rintro ⟨x, y⟩ hyx
      show F (y * j x) * b (π y) = 0
      by_contra hne
      have hy : y * j x ∈ KF := by by_contra h; exact hne (by rw [hF0 _ h, zero_mul])
      have hx : π y ∈ Kb := by by_contra h; exact hne (by rw [hb0 _ h, mul_zero])
      have hxx : x ∈ Kb⁻¹ * π '' KF :=
        Set.mem_mul.2 ⟨(π y)⁻¹, Set.inv_mem_inv.2 hx, π (y * j x), ⟨_, hy, rfl⟩, by rw [hπj]; group⟩
      exact hyx ⟨hxx, Set.mem_mul.2 ⟨y * j x, hy, (j x)⁻¹, Set.inv_mem_inv.2 ⟨x, hxx, rfl⟩, by group⟩⟩
  have e3 : ∀ y, ∫ x, F (y * j x) * b (π y) ∂ν = 0 := by
    intro y
    rw [integral_mul_const, h0, zero_mul]
  calc (∫ y, F y ∂μ) * ∫ x, b x ∂ν = ∫ y, F y * ∫ x, b x ∂ν ∂μ := (integral_mul_const _ _).symm
    _ = ∫ y, ∫ x, F y * b (π y * x⁻¹) ∂ν ∂μ := by simp only [e1]
    _ = ∫ x, ∫ y, F y * b (π y * x⁻¹) ∂μ ∂ν := s1
    _ = ∫ x, ∫ y, F (y * j x) * b (π y) ∂μ ∂ν := by simp only [e2]
    _ = ∫ y, ∫ x, F (y * j x) * b (π y) ∂ν ∂μ := s2
    _ = 0 := by simp only [e3, integral_zero]

theorem main : GeneralLinearForms.CayleyRelation.St_cos := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ ν j π F h1 h2 h3 h4 hj hπ hπj hF hFc h0
  obtain ⟨β, hβc, hβ0, hβ1⟩ := exists_continuous_nonneg_pos (1 : H)
  have hpos : 0 < ∫ x, β x ∂ν :=
    β.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hβc hβ0 hβ1
  have hk := key μ ν j π F hj hπ hπj hF (tsupport F) hFc (fun y hy => image_eq_zero_of_notMem_tsupport hy)
    (fun x => (β x : ℂ)) (Complex.continuous_ofReal.comp β.continuous) (tsupport β) hβc
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx]; rfl) h0
  rw [integral_complex_ofReal] at hk
  rcases mul_eq_zero.1 hk with h | h
  · exact h
  · exact absurd (Complex.ofReal_eq_zero.1 h) hpos.ne'

end GeneralLinearForms.Proofs₂.CayleyCosetLemma
