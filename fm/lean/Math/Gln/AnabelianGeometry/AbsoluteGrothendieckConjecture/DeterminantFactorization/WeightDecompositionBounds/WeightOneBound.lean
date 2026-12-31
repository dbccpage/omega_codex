import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightDecompositionBounds.Saturation
namespace AbsoluteGrothendieck.DeterminantFactorization.Hi
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}

open Classical in
def hi_x (V : Subgroup F) : (V → ℂ_[p]) →ₗ[ℂ_[p]] (F → ℂ_[p]) where
  toFun φ y := if h : y ∈ V then φ ⟨y, h⟩ else 0
  map_add' φ ψ := by funext y; by_cases h : y ∈ V <;> simp [h]
  map_smul' c φ := by funext y; by_cases h : y ∈ V <;> simp [h]
theorem hi_x_in {V : Subgroup F} (φ : V → ℂ_[p]) {y : F} (h : y ∈ V) : hi_x V φ y = φ ⟨y, h⟩ := dif_pos h
theorem hi_x_out {V : Subgroup F} (φ : V → ℂ_[p]) {y : F} (h : y ∉ V) : hi_x V φ y = 0 := dif_neg h
open Classical in
theorem hi_x_mul {V : Subgroup F} {φ : V → ℂ_[p]} (hφ : φ ∈ ContinuousPadicComplexHoms p V) {v : F} (hv : v ∈ V) (y : F) :
    hi_x V φ (v * y) - hi_x V φ y = if y ∈ V then φ ⟨v, hv⟩ else 0 := by
  split_ifs with h
  · rw [hi_x_in φ h, hi_x_in φ (V.mul_mem hv h)]
    exact sub_eq_of_eq_add (hφ.2 ⟨v, hv⟩ ⟨y, h⟩)
  · rw [hi_x_out φ h, hi_x_out φ fun h' => h ((V.mul_mem_cancel_left hv).1 h'), sub_zero]
theorem hi_x_pol {V N : Subgroup F} (hV : IsOpen (V : Set F)) (hN : N ≤ V) {φ : V → ℂ_[p]} (hφ : φ ∈ ContinuousPadicComplexHoms p V) :
    hi_x V φ ∈ Pol p N 2 := by
  refine ⟨?_, fun l hl h2 y => ?_⟩
  · rw [← continuousOn_univ, ← Set.union_compl_self (V : Set F)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (V.isClosed_of_isOpen hV) hV.isClosed_compl
    · rw [continuousOn_iff_continuous_restrict]
      exact hφ.1.congr fun v => (hi_x_in φ v.2).symm
    · exact continuousOn_const.congr fun y hy => hi_x_out φ hy
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 h2
    have ha : a ∈ V := hN (hl a (by simp))
    have hb : b ∈ V := hN (hl b (by simp))
    simp only [dif, mul_one, one_mul, mul_assoc]
    have h1 := hi_x_mul hφ ha (b * y)
    have h2 := hi_x_mul hφ ha y
    have h3 := hi_x_mul hφ hb (a * y)
    have h4 := hi_x_mul hφ hb y
    by_cases hy : y ∈ V
    · rw [if_pos (V.mul_mem hb hy)] at h1
      rw [if_pos (V.mul_mem ha hy)] at h3
      rw [if_pos hy] at h2 h4
      first | linear_combination h1 - h2 | linear_combination h3 - h4
    · rw [if_neg fun h => hy ((V.mul_mem_cancel_left hb).1 h)] at h1
      rw [if_neg fun h => hy ((V.mul_mem_cancel_left ha).1 h)] at h3
      rw [if_neg hy] at h2 h4
      first | linear_combination h1 - h2 | linear_combination h3 - h4

theorem hi_th (hG : GalHyp p H0 F ρ) (hW : OnlyWeightsZeroOne p ρ) : ∃ c : ℝ, ∀ (k : ℕ) (V : Subgroup F),
    (∀ v, v ∈ V ↔ ∀ l, AbH p ρ ⊤ l → (p : ℤ_[p]) ^ k ∣ l v) → IsOpen (V : Set F) ∧
      ∀ φ ∈ ContinuousPadicComplexHoms p V, ∀ D : ℝ, (∀ v, ‖φ v‖ ≤ D) → ∃ φ1 ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ V 1),
        φ - φ1 ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p ρ V 0) ∧ ∀ v, ‖φ1 v‖ ≤ (p : ℝ) ^ ((k : ℝ) + c) * D := by
  have hC := ctx_of_galHyp_of_W01 hG hW
  obtain ⟨T, hT⟩ := AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence.ext_main p hG.1 F (ac p ρ)
  obtain ⟨c, hc⟩ := AbsoluteGrothendieck.SenOperatorOnFunctions.Top.functionNormBound_holds₃ p (AbsoluteGrothendieck.SenOperatorTraceBound.senOperator_traceBound_holds p) H0 F ρ hC T hT ⊤ inferInstance isOpen_univ 2
  refine ⟨c, fun k V hV => ?_⟩
  obtain ⟨N, hNn, hNo, -, hN, hb⟩ := hc k
  have hNV : N ≤ V := fun v hv => (hV v).2 fun l hl => hN v hv l hl.1
  have hVo : IsOpen (V : Set F) := Subgroup.isOpen_mono hNV hNo
  refine ⟨hVo, fun φ hφ D hD => ?_⟩
  obtain ⟨H, hHo, hH0, hK, hdec⟩ := hG.2.2.2.2.2 V hVo
  obtain ⟨n, a, ψ, w, hψ, rfl⟩ := hdec φ hφ
  have eig : ∀ i, T (hi_x V (ψ i)) = (w i : ℂ_[p]) • hi_x V (ψ i) := fun i => by
    refine AbsoluteGrothendieck.SenOperatorOnFunctions.Top.weightVectorIsEigenvector_holds p hG.1 F _ T hT _
      ((AbsoluteGrothendieck.SenOperatorOnFunctions.Top.polyDifferenceFiniteDim_holds p H0 F ρ hC T hT N hNn hNo 2).1 _ (hi_x_pol hVo hNV (hψ i).1)).1 H (w i) hHo
      fun σ hσ y => ?_
    have e : ac p ρ σ y = ρ ⟨σ, hH0 hσ⟩ y := dif_pos (hH0 hσ)
    rw [e]
    by_cases hy : y ∈ V
    · rw [hi_x_in _ hy, hi_x_in _ ((hK ⟨σ, hH0 hσ⟩ hσ y).2 hy)]
      exact (hψ i).2 ⟨σ, hH0 hσ⟩ hσ ⟨y, hy⟩ _
    · rw [hi_x_out _ hy, hi_x_out _ fun h => hy ((hK ⟨σ, hH0 hσ⟩ hσ y).1 h), AbsoluteGrothendieck.SenOperatorOnFunctions.Top.inertia_smul_zero, mul_zero]
  have cas : ∀ i, ψ i = 0 ∨ w i = 0 ∨ w i = 1 := fun i =>
    or_iff_not_imp_left.2 fun h => hW V H (w i) (ψ i) hVo hHo hH0 h (hψ i)
  have e0 : (fun u => ∑ i, a i * ψ i u) = ∑ i, a i • ψ i := by funext u; simp
  refine ⟨∑ i, a i • (w i : ℂ_[p]) • ψ i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_, ?_, fun v => ?_⟩
  · rcases cas i with h | h | h
    · simp [h]
    · simp [h]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨H, hHo, hH0, h ▸ hψ i⟩)
  · rw [e0, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases cas i with h | h | h
    · simp [h]
    · simpa [h] using Submodule.smul_mem _ (a i) (Submodule.subset_span (R := ℂ_[p]) (s := HomsOfWeight₂ p ρ V 0)
        ⟨H, hHo, hH0, h ▸ hψ i⟩)
    · simp [h]
  · have := hb _ (hi_x_pol hVo hNV hφ) D (fun y => by
      by_cases hy : y ∈ V
      · rw [hi_x_in _ hy]; exact hD _
      · rw [hi_x_out _ hy, norm_zero]; exact (norm_nonneg _).trans (hD 1)) v
    rw [e0, map_sum, map_sum] at this
    simp only [map_smul, eig, Finset.sum_apply, Pi.smul_apply, hi_x_in _ v.2] at this
    simpa using this
end
end AbsoluteGrothendieck.DeterminantFactorization.Hi
