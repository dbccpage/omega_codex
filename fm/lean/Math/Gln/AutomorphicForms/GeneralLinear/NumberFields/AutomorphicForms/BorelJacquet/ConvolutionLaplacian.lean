import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.Basic
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps m1 sc IsContinuousCompactSupport₄ rightConvolution₆ IsSubrep space)
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous IsCuspidalFunction₂ Lev Near AdeleTopologyProperties IsSmoothVector₃ gv lnd jE glInfiniteComponent)
open GeneralLinearForms.ConverseTheoremPreliminaries (cv)
open GeneralLinearForms.GodementJacquet (HasModerateGrowthOfOrder IsRapidlyDecreasingOnBands)
open GeneralLinearForms.KernelsHeckeCharacters (Ker)
open GeneralLinearForms.Main.Top
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {η : (Ad k)ˣ →* ℂ} {r : ℕ} {e : Fin r → Lie k n} {μ : Measure (G k n ⧸ RationalTimesCentre k n)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}

namespace ConvolutionLaplacian
theorem hasDerivAt_integral_oneParameterGroup {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ] (m : Measure Γ)
    [IsFiniteMeasureOnCompacts m] {β : Γ → ℂ} (hβ : Continuous β) (cβ : HasCompactSupport β) {c : ℝ → Γ} (cc : Continuous c) (c0 : c 0 = 1)
    (ca : ∀ s t, c (s + t) = c s * c t) {F F' : Γ → Γ → ℂ} (hF : Continuous fun p : Γ × Γ => F p.1 p.2) (hF' : Continuous fun p : Γ × Γ => F' p.1 p.2)
    (h : ∀ y g, HasDerivAt (fun t => F y (g * c t)) (F' y g) 0) (g : Γ) :
    HasDerivAt (fun t => ∫ y, β y * F y (g * c t) ∂m) (∫ y, β y * F' y g ∂m) 0 := by
  obtain ⟨B, hB⟩ := (IsCompact.prod cβ (isCompact_closedBall (0 : ℝ) 1)).exists_bound_of_continuousOn (f := fun p => F' p.1 (g * c p.2))
    (hF'.comp (continuous_fst.prodMk (continuous_const.mul (cc.comp continuous_snd)))).continuousOn
  have i : ∀ x, Integrable (fun y => β y * F y x) m := fun x => (hβ.mul (hF.comp (.prodMk_left x))).integrable_of_hasCompactSupport cβ.mul_right
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := m) (F := fun t y => β y * F y (g * c t)) (F' := fun t y => β y * F' y (g * c t))
    (bound := fun y => ‖β y‖ * B) (Metric.closedBall_mem_nhds (0 : ℝ) one_pos) (.of_forall fun t => (i _).1) (i _)
    (hβ.mul (hF'.comp (.prodMk_left _))).aestronglyMeasurable (.of_forall fun y t ht => ?_)
    ((hβ.integrable_of_hasCompactSupport cβ).norm.mul_const B) (.of_forall fun y t _ => HasDerivAt.const_mul _ ?_)
  · simpa only [c0, mul_one] using this.2
  · by_cases e : β y = 0
    · simp [e]
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB (y, t) ⟨subset_tsupport _ e, ht⟩) (norm_nonneg _)
  · have := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h y (g * c t))
    simpa only [mul_assoc, ← ca, add_sub_cancel] using this

theorem joint {A Y : Type} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] [T2Space A]
    [FiniteDimensional ℝ A] [TopologicalSpace Y] {L : A → Y → ℂ} (l : IsLinearMap ℝ L) (c : ∀ Z, Continuous (L Z)) : Continuous fun p : A × Y => L p.1 p.2 := by
  let b := Module.finBasis ℝ A
  refine (continuous_finsetSum Finset.univ fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional.comp continuous_fst).smul ((c (b i)).comp continuous_snd)).congr fun p => ?_
  have := congrFun (congrArg (l.mk' L) (b.sum_repr p.1)) p.2
  simp only [map_sum, map_smul, Finset.sum_apply] at this
  exact this

variable (h3 : St_lie k n) {φ : G k n → ℂ} (hφ : IsSmoothWithLevel φ)
include h3 hφ
theorem ccD (X : Lie k n) : IsSmoothWithLevel (D X φ) := by
  obtain ⟨P, d, hP, hd, -⟩ := h3.2.2.2
  exact (hP _).1 (hd X ⟨φ, (hP φ).2 hφ⟩ ▸ (d X ⟨φ, (hP φ).2 hφ⟩).2)
theorem ccS (a b : Fin r → Lie k n) : IsSmoothWithLevel (∑ i, D (a i) (D (b i) φ)) := by
  obtain ⟨P, d, hP, -⟩ := h3.2.2.2
  exact (hP _).1 (sum_mem fun i _ => (hP _).2 (ccD h3 (ccD h3 hφ _) _))
theorem lin : IsLinearMap ℝ (fun X => D X φ) ∧ ∀ Y, IsLinearMap ℝ fun X => D Y (D X φ) := by
  obtain ⟨P, d, hP, hd, -⟩ := h3.2.2.2
  have : ∀ X, D X φ = (d X ⟨φ, (hP φ).2 hφ⟩).1 := fun X => (hd X ⟨φ, _⟩).symm
  simp only [this, ← hd]
  exact ⟨⟨fun _ _ => by rw [map_add]; rfl, fun _ _ => by rw [map_smul]; rfl⟩, fun Y => ⟨fun _ _ => by rw [map_add, LinearMap.add_apply, map_add]; rfl,
    fun _ _ => by rw [map_smul, LinearMap.smul_apply, LinearMap.map_smul_of_tower]; rfl⟩⟩
theorem jc (X Y : Lie k n) : (Continuous fun p : G k n × G k n => D Y (R p.1 φ) p.2) ∧ Continuous fun p : G k n × G k n => D X (D Y (R p.1 φ)) p.2 := by
  have c := (adelicAnalysis_aux_three_holds k n).cont.1.comp (continuous_fst (Y := G k n))
  have a : ∀ X : Lie k n, Continuous fun p : G k n × G k n => (infPart p.1).inv * X * (infPart p.1).val := fun X =>
    ((Units.continuous_coe_inv.comp c).mul continuous_const).mul (Units.continuous_val.comp c)
  have m : Continuous fun p : G k n × G k n => p.2 * p.1 := continuous_snd.mul continuous_fst
  have j1 := joint (lin h3 hφ).1 fun Z => (h3.2.2.1 _ (ccD h3 hφ Z)).1
  have j2 := joint (L := fun Z (p : Lie k n × G k n) => D Z (D p.1 φ) p.2)
    ⟨fun _ _ => funext fun p => congrFun ((lin h3 (ccD h3 hφ p.1)).1.1 _ _) p.2, fun _ _ => funext fun p => congrFun ((lin h3 (ccD h3 hφ p.1)).1.2 _ _) p.2⟩
    fun Z => joint ((lin h3 hφ).2 Z) fun Z' => (h3.2.2.1 _ (ccD h3 (ccD h3 hφ Z') Z)).1
  refine ⟨(j1.comp ((a Y).prodMk m)).congr fun p => ?_, (j2.comp ((a X).prodMk ((a Y).prodMk m))).congr fun p => ?_⟩
  · rw [((h3.2.2.1 φ hφ).2.2 p.1).2]; rfl
  · rw [((h3.2.2.1 φ hφ).2.2 p.1).2, ((h3.2.2.1 _ (ccD h3 hφ _)).2.2 p.1).2]; rfl
variable (h2 : St_gen k n) {β : G k n → ℂ} (hβ : Good η β)
include h2 hβ
theorem dd (X Y : Lie k n) (g : G k n) : D X (D Y (rightConvolution₆ β φ)) g = ∫ y, β y * D X (D Y (R y φ)) g ∂Measure.haar := by
  have t := fun y => ((h3.2.2.1 φ hφ).2.2 y).1
  rw [show D Y (rightConvolution₆ β φ) = fun g => ∫ y, β y * D Y (R y φ) g ∂Measure.haar from funext fun g =>
    (hasDerivAt_integral_oneParameterGroup _ hβ.cc.1.1 hβ.cc.1.2 (h2.2.1 Y).1 (h2.2.1 Y).2.1 (h2.2.1 Y).2.2.1 (F := fun y => R y φ) (F' := fun y => D Y (R y φ))
      ((h3.2.2.1 φ hφ).1.comp (continuous_snd.mul continuous_fst)) (jc h3 hφ X Y).1 (fun y => (h3.2.2.1 _ (t y)).2.1 Y) g).deriv]
  exact (hasDerivAt_integral_oneParameterGroup _ hβ.cc.1.1 hβ.cc.1.2 (h2.2.1 X).1 (h2.2.1 X).2.1 (h2.2.1 X).2.2.1 (F := fun y => D Y (R y φ)) (F' := fun y => D X (D Y (R y φ)))
    (jc h3 hφ X Y).1 (jc h3 hφ X Y).2 (fun y => (h3.2.2.1 _ (ccD h3 (t y) Y)).2.1 X) g).deriv
theorem skew {X : Lie k n} (hX : star X = -X) : D X (rightConvolution₆ β φ) = rightConvolution₆ β (D X φ) := funext fun g => by
  have m : Continuous fun p : G k n × G k n => g * p.1 * p.2 := (continuous_const.mul continuous_fst).mul continuous_snd
  have := (hasDerivAt_integral_oneParameterGroup .haar hβ.cc.1.1 hβ.cc.1.2 (h2.2.1 X).1 (h2.2.1 X).2.1 (h2.2.1 X).2.2.1 (F := fun y x => φ (g * y * x)) (F' := fun y x => D X φ (g * y * x))
    ((h3.2.2.1 φ hφ).1.comp m) ((h3.2.2.1 _ (ccD h3 hφ X)).1.comp m) (fun y x => by
      simpa only [mul_assoc] using (h3.2.2.1 φ hφ).2.1 X (g * y * x)) 1).deriv
  simp only [mul_one, one_mul] at this
  refine Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) this
  obtain ⟨κ, e⟩ := (h2.2.1 (t • X)).2.2.2 (by rw [star_smul, hX, star_trivial, smul_neg])
  rw [e]
  exact (congrFun (hβ.convolutionCommMaximalCompact _ φ (inMax_maximalCompactInclusion κ)) g).symm
theorem la (h4 : St_env e) : LieLaplacian e (rightConvolution₆ β φ) = rightConvolution₆ β (LieLaplacian e φ) := by
  have o : CasimirOperator₃ e (rightConvolution₆ β φ) = rightConvolution₆ β (CasimirOperator₃ e φ) := funext fun g => by
    simp only [CasimirOperator₃, Finset.sum_apply, dd h3 hφ h2 hβ]
    rw [← integral_finsetSum (f := fun i y => β y * D (e i) (D (star (e i)) (R y φ)) g) _ fun i _ =>
      (hβ.cc.1.1.mul ((jc h3 hφ _ _).2.comp (.prodMk_left g))).integrable_of_hasCompactSupport hβ.cc.1.2.mul_right]
    refine congrArg _ (funext fun y => ?_)
    refine (Finset.mul_sum _ _ _).symm.trans (congrArg _ ?_)
    exact (Finset.sum_apply _ _ _).symm.trans (congrFun ((h4 φ hφ).2.2.2 y).1 g)
  have s : ∀ i, star (e i - star (e i)) = -(e i - star (e i)) := fun i => by rw [star_sub, star_star, neg_sub]
  have l : CompactLaplacian e (rightConvolution₆ β φ) = rightConvolution₆ β (CompactLaplacian e φ) := by
    rw [CompactLaplacian, CompactLaplacian, convolution_finset_sum hβ.cc.1 _ fun i => (h3.2.2.1 _ (ccD h3 (ccD h3 hφ _) _)).1]
    exact Finset.sum_congr rfl fun i _ => by rw [skew h3 hφ h2 hβ (s i), skew h3 (ccD h3 hφ _) h2 hβ (s i)]
  rw [(h4 _ (hβ.smooth φ (h3.2.2.1 φ hφ).1).1).1, (h4 φ hφ).1, o, l, ← convolution_smul_right]
  exact (convolution_add_of_continuous hβ.cc.1 (h3.2.2.1 _ (ccS h3 hφ _ _)).1 ((h3.2.2.1 _ (ccS h3 hφ _ _)).1.const_smul _)).symm
end ConvolutionLaplacian

theorem convolutionCommutesLaplacian_of_casimir (hn : 0 < n) (he : IsCasimirFamily e) (h2 : St_gen k n) (h3 : St_lie k n) (h4 : St_env e) :
    ConvolutionCommutesLaplacian η e := by
  intro β φ hβ hφ
  have : ∀ m, IsSmoothWithLevel ((LieLaplacian e)^[m] φ) ∧ (LieLaplacian e)^[m] (rightConvolution₆ β φ) = rightConvolution₆ β ((LieLaplacian e)^[m] φ) := fun m => by
    induction m with
    | zero => exact ⟨hφ, rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2]
      exact ⟨ConvolutionLaplacian.ccS h3 ih.1 _ _, ConvolutionLaplacian.la h3 ih.1 h2 hβ h4⟩
  refine ⟨ConvolutionLaplacian.la h3 hφ h2 hβ h4, fun p => ?_⟩
  rw [pl, pl, Polynomial.sum, Polynomial.sum, convolution_finset_sum hβ.cc.1 _ fun m => (h3.2.2.1 _ (this m).1).1.const_smul _]
  simp only [convolution_smul_right, (this _).2]
end GeneralLinearForms.BorelJacquet
