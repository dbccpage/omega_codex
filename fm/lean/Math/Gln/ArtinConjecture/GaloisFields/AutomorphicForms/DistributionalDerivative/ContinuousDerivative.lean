import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DistributionalDerivative.IntegrationByParts
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Topology MeasureTheory Metric Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
def TestApproximateIdentities : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (a : LieAlgebraBasisIndex k r),
  ∃ β : ℕ → RamanujanSelberg.G k r → ℂ,
    (∀ n (s : ℝ), IsAdelicTestFunction₂ Sg (fun h => β n (h * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((s : ℂ) • a.X)).unit)) ∧
      IsAdelicTestFunction₂ Sg (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (fun h => β n (h * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((s : ℂ) • a.X)).unit)))) ∧
    ∀ K : RamanujanSelberg.G k r → ℂ, Continuous K → (∀ v ∉ Sg, ∀ y ∈ RamanujanSelberg.KO v r, ∀ g, K (g * RamanujanSelberg.finitePlaceEmbedding v y) = K g) →
      ∀ g, Tendsto (fun n => Z.R (β n) K g) atTop (𝓝 (K g))
end ArtinGalois.AutomorphicHeckeAnalysis
namespace ArtinGaloisProofs.OneParameterDerivative
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}
theorem finiteEmbedding_comm_oneParameterSubgroup (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) (a : LieAlgebraBasisIndex k r) (t : ℝ) :
    RamanujanSelberg.finitePlaceEmbedding v y * ee a t = ee a t * RamanujanSelberg.finitePlaceEmbedding v y := fin_arch v y a.1 _
theorem shift_eq (Z : Fix k r) (hR : Z.μ.IsMulRightInvariant) (β F : RamanujanSelberg.G k r → ℂ) (a : LieAlgebraBasisIndex k r) (y : RamanujanSelberg.G k r) (t : ℝ) :
    ∫ h, β h * F (y * h * ee a t) ∂Z.μ = ∫ h, β (h * ee a (-t)) * F (y * h) ∂Z.μ := by
  rw [← integral_mul_right_eq_self (fun h => β (h * ee a (-t)) * F (y * h)) (ee a t)]
  congr 1; funext h
  simp only [mul_assoc, oneParameterSubgroup_mul_neg, mul_one]
theorem hasDerivAt_shifted_convolution (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (β F : RamanujanSelberg.G k r → ℂ) (a : LieAlgebraBasisIndex k r) (hβ : IsAdelicTestFunction₂ Sg β)
    (cF : Continuous F) (y : RamanujanSelberg.G k r) :
    HasDerivAt (fun t : ℝ => ∫ h, β (h * ee a (-t)) * F (y * h) ∂Z.μ)
      (∫ h, -(RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β (h * ee a (-0)) * F (y * h)) ∂Z.μ) 0 := by
  have : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have := Z.h
  have sβ : IsSmoothAtInfinity₃ β := hβ.1
  have cβ : Continuous β := (sβ []).1
  have clb : Continuous (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β) := (sβ [a]).1
  have kβ : HasCompactSupport β := hβ.2.2.1
  have hT : IsCompact (tsupport β) := kβ
  have hI : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  have cm : Continuous (fun p : RamanujanSelberg.G k r × ℝ => p.1 * ee a p.2) :=
    continuous_fst.mul ((continuous_oneParameterSubgroup₂ a).comp continuous_snd)
  have hKb : IsCompact ((fun p : RamanujanSelberg.G k r × ℝ => p.1 * ee a p.2) '' (tsupport β ×ˢ Set.Icc (-1) 1)) :=
    (hT.prod hI).image cm
  obtain ⟨C2, hC2⟩ := hT.exists_bound_of_continuousOn (f := RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β) clb.continuousOn
  obtain ⟨C3, hC3⟩ := hKb.exists_bound_of_continuousOn (f := fun z => F (y * z))
    (cF.comp (continuous_const.mul continuous_id)).continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Z.μ) (F := fun t h => β (h * ee a (-t)) * F (y * h))
    (F' := fun t h => -(RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β (h * ee a (-t)) * F (y * h)))
    (bound := ((fun p : RamanujanSelberg.G k r × ℝ => p.1 * ee a p.2) '' (tsupport β ×ˢ Set.Icc (-1) 1)).indicator
      fun _ => max C2 0 * max C3 0) (ball_mem_nhds (0 : ℝ) zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun t =>
      ((cβ.comp (continuous_id.mul continuous_const)).mul (cF.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · simp only [neg_zero, oneParameterSubgroup_zero₄, mul_one]
    exact (cβ.mul (cF.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport (kβ.mul_right)
  · exact ((clb.comp (continuous_id.mul continuous_const)).mul
      (cF.comp (continuous_const.mul continuous_id))).neg.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun h t ht => ?_
    by_cases hh : h * ee a (-t) ∈ tsupport β
    · have hm : h ∈ (fun p : RamanujanSelberg.G k r × ℝ => p.1 * ee a p.2) '' (tsupport β ×ˢ Set.Icc (-1) 1) :=
        ⟨(h * ee a (-t), t), ⟨hh, icc_of_ball ht⟩, by simp only [mul_assoc, ee_neg_mul_ee, mul_one]⟩
      rw [Set.indicator_of_mem hm, norm_neg, norm_mul]
      exact mul_le_mul ((hC2 _ hh).trans (le_max_left _ _)) ((hC3 _ hm).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
    · rw [lie_supp β a _ hh, zero_mul, neg_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg (le_max_right _ _) (le_max_right _ _)) _
  · exact (ContinuousOn.integrableOn_compact hKb continuousOn_const).integrable_indicator hKb.isClosed.measurableSet
  · refine Filter.Eventually.of_forall fun h t ht => ?_
    have h1 := ((hasDerivAt_mul_oneParameterSubgroup sβ a h (-t)).scomp t (hasDerivAt_neg t)).mul_const (F (y * h))
    have e2 : -(RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β (h * ee a (-t)) * F (y * h)) =
        ((-1 : ℝ) • RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β (h * ee a (-t))) * F (y * h) := by
      rw [show ((-1 : ℝ) • RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β (h * ee a (-t))) = -RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β (h * ee a (-t)) from by simp]
      ring
    rw [e2]; exact h1
theorem P_deriv (Z : Fix k r) (hR : Z.μ.IsMulRightInvariant) (Sg : Finset (RamanujanSelberg.Pl k)) (β F W : RamanujanSelberg.G k r → ℂ)
    (a : LieAlgebraBasisIndex k r)
    (hcl : ∀ s : ℝ, IsAdelicTestFunction₂ Sg (fun h => β (h * ee a s)) ∧ IsAdelicTestFunction₂ Sg (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (fun h => β (h * ee a s))))
    (cF : Continuous F)
    (hd : ∀ γ, IsAdelicTestFunction₂ Sg γ → IsAdelicTestFunction₂ Sg (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X γ) → Z.R γ W = fun g => -Z.R (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X γ) F g)
    (g : RamanujanSelberg.G k r) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ h, β h * F (g * h * ee a t) ∂Z.μ) (∫ h, β h * W (g * h * ee a t₀) ∂Z.μ) t₀ := by
  have d := hasDerivAt_shifted_convolution Z Sg (fun h => β (h * ee a (-t₀))) F a (hcl (-t₀)).1 cF g
  have d' : HasDerivAt (fun t : ℝ => ∫ h, β (h * ee a (-(t - t₀)) * ee a (-t₀)) * F (g * h) ∂Z.μ)
      (∫ h, -(RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (fun h => β (h * ee a (-t₀))) (h * ee a (-0)) * F (g * h)) ∂Z.μ) t₀ :=
    HasDerivAt.comp_sub_const t₀ t₀ (by rw [sub_self]; exact d)
  have e1 : (fun t : ℝ => ∫ h, β h * F (g * h * ee a t) ∂Z.μ) =
      fun t : ℝ => ∫ h, β (h * ee a (-(t - t₀)) * ee a (-t₀)) * F (g * h) ∂Z.μ := by
    funext t
    rw [shift_eq Z hR β F a g t]
    congr 1; funext h
    rw [mul_assoc, ← oneParameterSubgroup_add₂, show -(t - t₀) + -t₀ = -t by ring]
  have e2 : (∫ h, -(RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (fun h => β (h * ee a (-t₀))) (h * ee a (-0)) * F (g * h)) ∂Z.μ) =
      ∫ h, β h * W (g * h * ee a t₀) ∂Z.μ := by
    rw [shift_eq Z hR β W a g t₀]
    have := congrFun (hd _ (hcl (-t₀)).1 (hcl (-t₀)).2) g
    simp only [neg_zero, oneParameterSubgroup_zero₄, mul_one, integral_neg]
    exact this.symm
  rw [e1, ← e2]; exact d'
theorem Q_deriv (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (β W : RamanujanSelberg.G k r → ℂ) (a : LieAlgebraBasisIndex k r) (hβ : IsAdelicTestFunction₂ Sg β)
    (cW : Continuous W) (g : RamanujanSelberg.G k r) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ h, β h * (∫ s in (0 : ℝ)..t, W (g * h * ee a s)) ∂Z.μ)
      (∫ h, β h * W (g * h * ee a t₀) ∂Z.μ) t₀ := by
  have : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have := Z.h
  have cβ : Continuous β := (hβ.1 []).1
  have kβ : HasCompactSupport β := hβ.2.2.1
  have hT : IsCompact (tsupport β) := kβ
  have hI : IsCompact (Set.Icc (t₀ - 1) (t₀ + 1)) := isCompact_Icc
  have cu : Continuous (fun p : RamanujanSelberg.G k r × ℝ => W (g * p.1 * ee a p.2)) :=
    cW.comp ((continuous_const.mul continuous_fst).mul ((continuous_oneParameterSubgroup₂ a).comp continuous_snd))
  obtain ⟨C, hC⟩ := (hT.prod hI).exists_bound_of_continuousOn cu.continuousOn
  have cI : ∀ t : ℝ, Continuous (fun h : RamanujanSelberg.G k r => ∫ s in (0 : ℝ)..t, W (g * h * ee a s)) := fun t =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun h s => W (g * h * ee a s)) cu 0 t
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Z.μ)
    (F := fun t h => β h * ∫ s in (0 : ℝ)..t, W (g * h * ee a s))
    (F' := fun t h => β h * W (g * h * ee a t)) (bound := fun h => ‖β h‖ * max C 0)
    (ball_mem_nhds t₀ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun t => (cβ.mul (cI t)).aestronglyMeasurable
  · exact (cβ.mul (cI t₀)).integrable_of_hasCompactSupport kβ.mul_right
  · exact (cβ.mul (cW.comp ((continuous_const.mul continuous_id).mul continuous_const))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun h t ht => ?_
    rw [norm_mul]
    by_cases hh : h ∈ tsupport β
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have ht' : t ∈ Set.Icc (t₀ - 1) (t₀ + 1) := by
        rw [mem_ball, Real.dist_eq] at ht
        obtain ⟨h1, h2⟩ := abs_lt.1 ht
        exact ⟨by linarith, by linarith⟩
      exact (hC (h, t) ⟨hh, ht'⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hh]; simp
  · exact (cβ.norm.mul continuous_const).integrable_of_hasCompactSupport kβ.norm.mul_right
  · refine Filter.Eventually.of_forall fun h t ht => ?_
    exact ((cW.comp (continuous_const.mul (continuous_oneParameterSubgroup₂ a))).integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul (β h)
theorem distributionalDerivativeIsDerivative_of_approxIdentities (hC1 : ArtinGalois.AutomorphicHeckeAnalysis.TestApproximateIdentities) : ArtinGalois.AutomorphicHeckeAnalysis.DistributionalDerivativeIsDerivative := by
  intro hU k _ _ r Z hr Sg F W a cF cW hinv hd g
  have hR : Z.μ.IsMulRightInvariant := (hU k r Z).1
  obtain ⟨β, hcl, happ⟩ := hC1 hU k r Z hr Sg a
  have : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have := Z.h
  have key : ∀ t : ℝ, F (g * ee a t) - F g - ∫ s in (0 : ℝ)..t, W (g * ee a s) = 0 := by
    intro t
    have cK : Continuous (fun y => F (y * ee a t) - F y - ∫ s in (0 : ℝ)..t, W (y * ee a s)) :=
      ((cF.comp (continuous_id.mul continuous_const)).sub cF).sub
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun y s => W (y * ee a s))
          (cW.comp (continuous_fst.mul ((continuous_oneParameterSubgroup₂ a).comp continuous_snd))) 0 t)
    have iK : ∀ v ∉ Sg, ∀ y ∈ RamanujanSelberg.KO v r, ∀ x,
        (fun y => F (y * ee a t) - F y - ∫ s in (0 : ℝ)..t, W (y * ee a s)) (x * RamanujanSelberg.finitePlaceEmbedding v y) =
        (fun y => F (y * ee a t) - F y - ∫ s in (0 : ℝ)..t, W (y * ee a s)) x := by
      intro v hv y hy x
      show F (x * RamanujanSelberg.finitePlaceEmbedding v y * ee a t) - F (x * RamanujanSelberg.finitePlaceEmbedding v y) - ∫ s in (0 : ℝ)..t, W (x * RamanujanSelberg.finitePlaceEmbedding v y * ee a s) =
        F (x * ee a t) - F x - ∫ s in (0 : ℝ)..t, W (x * ee a s)
      rw [mul_assoc x, finiteEmbedding_comm_oneParameterSubgroup, ← mul_assoc, (hinv v hv y hy _).1, (hinv v hv y hy x).1]
      congr 1
      refine intervalIntegral.integral_congr fun s _ => ?_
      show W (x * RamanujanSelberg.finitePlaceEmbedding v y * ee a s) = W (x * ee a s)
      rw [mul_assoc x, finiteEmbedding_comm_oneParameterSubgroup, ← mul_assoc, (hinv v hv y hy _).2]
    have zero : ∀ n, Z.R (β n) (fun y => F (y * ee a t) - F y - ∫ s in (0 : ℝ)..t, W (y * ee a s)) g = 0 := by
      intro n
      have h0 : IsAdelicTestFunction₂ Sg (fun h => β n (h * ee a 0)) := (hcl n 0).1
      have e0 : (fun h => β n (h * ee a 0)) = β n := funext fun h => by rw [oneParameterSubgroup_zero₄, mul_one]
      rw [e0] at h0
      have cβ : Continuous (β n) := (h0.1 []).1
      have kβ : HasCompactSupport (β n) := h0.2.2.1
      have hP := P_deriv Z hR Sg (β n) F W a (fun s => hcl n s) cF hd g
      have hQ := Q_deriv Z Sg (β n) W a h0 cW g
      have hc := is_const_of_deriv_eq_zero
        (f := fun t => (∫ h, β n h * F (g * h * ee a t) ∂Z.μ) - ∫ h, β n h * (∫ s in (0 : ℝ)..t, W (g * h * ee a s)) ∂Z.μ)
        (fun t => ((hP t).sub (hQ t)).differentiableAt) (fun t => ((hP t).sub (hQ t)).deriv.trans (sub_self _)) t 0
      simp only [oneParameterSubgroup_zero₄, mul_one, intervalIntegral.integral_same, mul_zero, integral_zero, sub_zero] at hc
      have I1 : Integrable (fun h => β n h * F (g * h * ee a t)) Z.μ :=
        (cβ.mul (cF.comp ((continuous_const.mul continuous_id).mul continuous_const))).integrable_of_hasCompactSupport
          kβ.mul_right
      have I2 : Integrable (fun h => β n h * F (g * h)) Z.μ :=
        (cβ.mul (cF.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport kβ.mul_right
      have I3 : Integrable (fun h => β n h * ∫ s in (0 : ℝ)..t, W (g * h * ee a s)) Z.μ :=
        (cβ.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun h s => W (g * h * ee a s))
          (cW.comp ((continuous_const.mul continuous_fst).mul ((continuous_oneParameterSubgroup₂ a).comp continuous_snd))) 0 t)).integrable_of_hasCompactSupport
          kβ.mul_right
      show ∫ h, β n h * (F (g * h * ee a t) - F (g * h) - ∫ s in (0 : ℝ)..t, W (g * h * ee a s)) ∂Z.μ = 0
      simp only [mul_sub]
      rw [integral_sub (f := fun h => β n h * F (g * h * ee a t) - β n h * F (g * h)) (I1.sub I2) I3,
        integral_sub I1 I2]
      linear_combination hc
    have h2 : Tendsto (fun n => Z.R (β n) (fun y => F (y * ee a t) - F y - ∫ s in (0 : ℝ)..t, W (y * ee a s)) g)
        atTop (𝓝 0) := by
      rw [show (fun n => Z.R (β n) (fun y => F (y * ee a t) - F y - ∫ s in (0 : ℝ)..t, W (y * ee a s)) g) =
        fun _ => (0 : ℂ) from funext zero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (happ _ cK iK g) h2
  have hF : (fun t : ℝ => F (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) =
      fun t : ℝ => F g + ∫ s in (0 : ℝ)..t, W (g * ee a s) := by
    funext t
    have := key t
    show F (g * ee a t) = _
    linear_combination this
  rw [hF]
  have hw : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, W (g * ee a s)) (W (g * ee a 0)) 0 :=
    ((cW.comp (continuous_const.mul (continuous_oneParameterSubgroup₂ a))).integral_hasStrictDerivAt 0 0).hasDerivAt
  rw [oneParameterSubgroup_zero₄, mul_one] at hw
  exact hw.const_add (F g)
end ArtinGaloisProofs.OneParameterDerivative
