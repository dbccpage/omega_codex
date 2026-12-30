import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.WhittakerCoefficientBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_endI
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.Proofs₂.ArchimedeanConvolutionBound
theorem main : ReductionTheory.St_mat → AdelicAnalysis.St_cusp → AdelicAnalysis.St_cmp → MirabolicExpansion.St_co1 → EisensteinSums.MirabolicCoefficientProperties → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassInnerProductProperties → PoincareParseval.AllPlaceFactorProperties → ArchimedeanBounds.HaarMeasureAndTestFunctionsExist → ArchimedeanBounds.St_der → ArchimedeanBounds.CapelliOperatorSmoothEquivariant → ArchimedeanBounds.WeakInfinitesimalCharacterTranslates → GlobalArchimedeanVectors.St_pkg → GlobalArchimedeanVectors.ArchimedeanConvolutionPreservesLevel → HarishChandraFunction.ExistsArchimedeanHarishChandraXi → HarishChandraFunction.CuspFormCoefficientBoundedByXi → GlobalArchimedeanVectors.St_endI := by
  intro hm cusp cmp co1 coC clX ipT pc hh der cps wk pkg cjC xiR l2c k _ _ _ 𝕜 _ P m ν φ hφ l r hP hν hE hW hB
  have := hν.1
  have A := pc k 𝕜 P (m + 1)
  have Cm := cmp k (m + 1)
  obtain ⟨p, M, σ₀, C₀, Ω₀, p1, p2, p3, p4, p5, p6⟩ := pkg k m φ hφ hE
  have hp : IsCuspForm p := p1.1
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hp.ne
  have hg₀ : 0 < ‖p g₀‖ := norm_pos_iff.2 hg₀
  have c : Continuous fun x => p (g₀ * P.j x) := hp.cont.comp (continuous_const.mul A.cont.1)
  obtain ⟨α, a1, a2, a3, a4⟩ := (hh 𝕜 (m + 1)).2 ν hν {x | ‖p (g₀ * P.j x) - p g₀‖ < ‖p g₀‖ / 2}
    ((isOpen_lt (c.sub continuous_const).norm continuous_const).mem_nhds (by simpa using norm_pos_iff.1 hg₀))
  have h0 : cj ν P.j (fun x => (α x : ℂ)) p ≠ 0 := fun e => by
    have := ArchimedeanBounds_low.near ν α a1.1 (fun x => (a2 x).1) a4 _ c _ _ fun x hx => (a3 hx).le
    rw [show ∫ x, α x * p (g₀ * P.j x) ∂ν = 0 from congrFun e g₀, zero_sub, norm_neg] at this
    linarith
  set a : GL (Fin (m + 1)) 𝕜 → ℂ := fun x => (α x : ℂ) with ha
  obtain ⟨i1, i2⟩ := iter_cl cjC ipT P ν a hP hν a1.1 (by ext x; simp [a, (a2 x).2]) _ φ hφ p p1 h0
  set ψ := (cj ν P.j a)^[r + 1] p with hψ
  have ψ1 := i1 (r + 1)
  have ψ2 : IsCuspForm ψ := ψ1.1
  obtain ⟨Ξ, hΞ⟩ := xiR 𝕜 m
  refine ⟨ψ, ψ1, l2c k 𝕜 m _ P.j Ξ ψ A.cont.1 hΞ ψ2 fun ε hε => ?_⟩
  obtain ⟨p', rfl⟩ := cuspForm_exists_boundedContinuous hp
  obtain ⟨ψ', b1, b2, b3⟩ := exists_boundedContinuous_iterate_convolution cjC P ν a hP hν a1.1 p' (r + 1)
  rw [b1] at b2 b3
  set Y := (fun y => glInfiniteComponent (P.off (jE y))) '' Ω₀
  have hY : IsCompact Y := p4.image (Cm.cont.1.comp (A.cont.2.2.comp Cm.cont.2.1))
  have e1 : ∀ y : GL (Fin (m + 1)) (EE k), jE (glInfiniteComponent (P.off (jE y))) = P.off (jE y) := fun y => Cm.ext _ _ (Cm.jE _).1 fun v => by
    rw [(Cm.jE _).2, AdelicFactorPlace.off, map_mul, map_inv, (Cm.jE _).2, (A.ap v (hP.fin v)).1]; simp
  have e2 : ∀ y : Y, P.π (jE y.1) = 1 := by
    rintro ⟨_, y, -, rfl⟩; rw [e1]; exact A.off.2.1 _
  have e3 : ∀ y : Y, ∀ x, jE y.1 * P.j x = P.j x * jE y.1 := fun y x => A.commuteOfProjEqOne _ x (e2 y)
  have wl := fun y : Y => whittakerCoefficient_bound_of_cuspForm hm pc cusp coC cjC P ν hP hν l p' hp (hW _ p1) _ (e2 y)
  obtain ⟨σ, s1, s2, s3⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 / 2 ∧ 2 * m * dd 𝕜 * σ ≤ ε := by
    have q : (0 : ℝ) < 2 * m * dd 𝕜 + 1 := by positivity
    refine ⟨min (1 / 4) (ε / (2 * m * dd 𝕜 + 1)), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    have := (le_div_iff₀ q).1 (min_le_right (1 / 4) (ε / (2 * m * dd 𝕜 + 1)))
    have : 0 < min (1 / 4) (ε / (2 * m * dd 𝕜 + 1)) := by positivity
    nlinarith
  have e4 : ∀ y : Y, (cj ν (MonoidHom.id _) a)^[r + 1] (fun g => co 1 0 p' (P.j g * jE y.1)) = fun g => co 1 0 ψ (P.j g * jE y.1) := fun y => by
    rw [← iter_j ν P.j a _ _ (e3 y), ← b3]
  have pt := hB a Y _ σ₀ σ a1 p3 s1 s2 wl (p6 𝕜 P Y hP hY)
  simp only [e4] at pt
  obtain ⟨Ω, B, hΩ, hB', hb⟩ := iter_le ν a a1.1 r _ (p4.image (A.cont.2.1.comp Cm.cont.2.1))
  obtain ⟨C, hC⟩ := hΞ.maj ν σ Y _ Ω hν.1 s1.le (fun y => ⟨fun x g hx => by
      have := (ArchimedeanBootstrapBound.weakSolution_iterate_convolution der cps wk ν hν l a a1 _ (wl y) (r + 1)).2.1
      rw [e4] at this
      have := this x g hx
      simp only at this ⊢
      rw [this, norm_mul, norm_additiveChar, one_mul], fun z g => by
      obtain ⟨e, he⟩ := ψ2.cen (P.ι z)
      simp only [map_mul, mul_assoc, A.dg.2.1]
      rw [(co1 k _ 1).cen 0 ψ _ e he, norm_mul, norm_eq_one_of_cuspForm_eigen ψ2 _ e he, one_mul]⟩) pt hΩ
  refine ⟨|C₀| * (B.toReal * |C|), fun h => ?_⟩
  have sz1 : 1 ≤ AdaptedFunctions.sz h := by unfold AdaptedFunctions.sz; exact le_add_of_nonneg_right (by positivity)
  have x0 : 0 ≤ Ξ h * AdaptedFunctions.sz h ^ ε := mul_nonneg (hΞ.pos h) (by positivity)
  have w1 := clX k _ _ (P.j h) ψ1
  obtain ⟨j1, j2⟩ := i2 (r + 1) _ (.inl w1)
  simp only
  rw [j1]
  rcases j2 with j2 | j2
  swap
  · rw [j2]; simp only [ip, Pi.zero_apply, zero_mul, integral_zero, norm_zero]; positivity
  obtain ⟨w₀, hw₀⟩ := cuspForm_exists_boundedContinuous (show IsCuspForm fun g => ψ (g * P.j h) from w1.1)
  obtain ⟨w, d1, d2, d3⟩ := exists_boundedContinuous_iterate_convolution cjC P ν a hP hν a1.1 w₀ (r + 1)
  rw [d1, hw₀] at d2 d3
  refine (p5 _ (B.toReal * |C| * (Ξ h * AdaptedFunctions.sz h ^ ε)) j2 (d2 M fun y g hy => ?_) fun y hy => ?_).trans ?_
  · have : glInfiniteComponent y = 1 := by
      open scoped Matrix.Norms.Operator in exact Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
    simp only
    rw [mul_assoc, A.commuteOfProjEqOne y h ((A.inf hP.fin).2 y this), ← mul_assoc]; exact b2 M p2 y _ hy
  · let y' : Y := ⟨_, y, hy, rfl⟩
    have f1 : jE y = P.j (P.π (jE y)) * jE y'.1 := by rw [← e3 y', e1, A.off.2.2.2.2]
    have f2 := congrFun (iter_j ν P.j a (co 1 0 fun g => ψ (g * P.j h)) _ (e3 y') (r + 1)) (P.π (jE y))
    rw [d3, f1, f2, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
    refine (hb _ _ ⟨y, hy, rfl⟩).trans ?_
    have := hC y' h
    simp only [(co1 k _ 1).rt, mul_assoc, e3 y', map_mul] at this ⊢
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB']
    refine mul_le_mul_right (this.trans (ENNReal.ofReal_le_ofReal ?_)) _
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg (hΞ.pos h) (by positivity))).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le sz1 (by linarith)) (hΞ.pos h)) (abs_nonneg _)
  · rw [mul_assoc |C₀|]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

end GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_endI
