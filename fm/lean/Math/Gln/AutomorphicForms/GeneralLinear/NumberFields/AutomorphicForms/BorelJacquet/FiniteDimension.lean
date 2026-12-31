import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.SmoothFunctionOperators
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

namespace BorelJacquetFiniteDimension
theorem ker_fin {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (h : ∀ c : ℂ, FiniteDimensional ℂ (T.eigenspace c))
    (p : Polynomial ℂ) : p ≠ 0 → FiniteDimensional ℂ (LinearMap.ker (Polynomial.aeval T p)) := by
  induction IsAlgClosed.splits p using Submonoid.closure_induction with
  | mem p m =>
    rcases m with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> intro ne
    · rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.ker_smul _ _ (by simpa using ne), Module.End.one_eq_id, LinearMap.ker_id]
      infer_instance
    · have := h (-a)
      rw [Module.End.eigenspace_def] at this
      rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      rwa [neg_smul, sub_neg_eq_add] at this
  | one => intro; rw [map_one, Module.End.one_eq_id, LinearMap.ker_id]; infer_instance
  | mul p q _ _ a b =>
    intro ne
    have := a (left_ne_zero_of_mul ne)
    have := b (right_ne_zero_of_mul ne)
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.ker_comp]
    infer_instance

omit [CompleteSpace H] in
theorem hs {V X : Type} [AddCommGroup V] [Module ℂ V] [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m] (j : V →ₗ[ℂ] H)
    (hj : Function.Injective j) (A : V →ₗ[ℂ] X → ℂ) (C : ℝ) (up : ∀ φ x, ‖A φ x‖ ≤ C * ‖j φ‖) (i : ∀ φ, Integrable (fun x => ‖A φ x‖ ^ 2) m)
    (lo : ∀ φ, (‖j φ‖ / 2) ^ 2 ≤ ∫ x, ‖A φ x‖ ^ 2 ∂m) : FiniteDimensional ℂ V := by
  by_contra c
  rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff, not_lt, (LinearEquiv.ofInjective j hj).rank_eq] at c
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * C ^ 2)
  obtain ⟨v, hv⟩ := Module.le_rank_iff.1 ((Cardinal.natCast_lt_aleph0 (n := N)).le.trans c)
  have o := (InnerProductSpace.gramSchmidtNormed_orthonormal hv).comp_linearIsometry (LinearMap.range j).subtypeₗᵢ
  choose φ hφ using fun a => (InnerProductSpace.gramSchmidtNormed ℂ v a).2
  replace o : Orthonormal ℂ fun a => j (φ a) := by simp only [hφ]; exact o
  have p : ∀ x, ∑ a, ‖A (φ a) x‖ ^ 2 ≤ C ^ 2 := fun x => by
    have s0 : 0 ≤ ∑ a, ‖A (φ a) x‖ ^ 2 := by positivity
    have u := up (∑ a, conj (A (φ a) x) • φ a) x
    have w := o.inner_sum (fun a => conj (A (φ a) x)) (fun a => conj (A (φ a) x)) Finset.univ
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.conj_mul', inner_self_eq_norm_sq_to_K, Complex.norm_conj] at u w
    norm_cast at u
    replace w : ‖∑ a, conj (A (φ a) x) • j (φ a)‖ ^ 2 = ∑ a, ‖A (φ a) x‖ ^ 2 := Complex.ofReal_injective (by push_cast; exact w)
    rw [Real.norm_of_nonneg s0] at u
    generalize ‖∑ a, conj (A (φ a) x) • j (φ a)‖ = t at u w
    rw [← w] at u ⊢
    nlinarith [sq_nonneg (t - C)]
  have q := integral_mono (integrable_finsetSum _ fun a _ => i (φ a)) (integrable_const (C ^ 2)) p
  rw [integral_finsetSum _ fun a _ => i (φ a)] at q
  have := (Finset.sum_le_sum fun a _ => lo (φ a)).trans q
  simp only [o.1 _, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const, probReal_univ, one_smul] at this
  linarith

omit [CompleteSpace H] in
theorem mv {u : ℝ → H ≃ₗᵢ[ℂ] H} (h0 : u 0 = 1) (h : ∀ s t, u (s + t) = u s * u t) {ξ ζ : H} (d : HasDerivAt (fun t => u t ξ) ζ 0) :
    ‖u 1 ξ - ξ‖ ≤ ‖ζ‖ := by
  have : ∀ s, HasDerivAt (fun t => u t ξ) (u s ζ) s := fun s => by
    have d' : HasDerivAt (fun t => u t ξ) ζ (s - s) := by rwa [sub_self]
    have := (((u s).toContinuousLinearEquiv : H →L[ℂ] H).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (d'.comp_sub_const s s)
    refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
    show u t ξ = (u s * u (t - s)) ξ
    rw [← h, add_sub_cancel]
  simpa [h0] using norm_image_sub_le_of_norm_deriv_le_segment_01' (fun s _ => (this s).hasDerivWithinAt) fun s _ => ((u s).norm_map ζ).le

theorem low {X : Type} [MeasurableSpace X] {m : Measure X} {β F : X → ℂ} {a : ℝ} (a0 : 0 ≤ a) (i : Integrable β m) (i' : Integrable (fun y => β y * F y) m)
    (h : ∫ y, ‖β y‖ ∂m = 1) (h' : ‖∫ y, β y ∂m - 1‖ ≤ 1 / 4) (s : ∀ y, β y ≠ 0 → ‖F y - a‖ ≤ a / 4) : a / 2 ≤ ‖∫ y, β y * F y ∂m‖ := by
  have p : ‖∫ y, (β y * F y - β y * a) ∂m‖ ≤ ∫ y, ‖β y‖ * (a / 4) ∂m :=
    norm_integral_le_of_norm_le (i.norm.mul_const _) (.of_forall fun y => by
      rw [← mul_sub, norm_mul]
      by_cases c : β y = 0
      · simp [c]
      · exact mul_le_mul_of_nonneg_left (s y c) (norm_nonneg _))
  rw [integral_sub i' (i.mul_const _), integral_mul_const, integral_mul_const, h] at p
  have q := norm_sub_norm_le ((∫ y, β y ∂m) * a) (∫ y, β y * F y ∂m)
  have t := norm_sub_norm_le 1 (∫ y, β y ∂m)
  rw [norm_sub_rev] at p h'
  rw [norm_mul, Complex.norm_of_nonneg a0] at q
  rw [norm_one] at t
  nlinarith

theorem coef {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {v : Fin r → V} (h : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ∃ c : Fin r → ℝ, ∑ i, c i • v i = x ∧ ∀ i, ‖c i‖ ≤ K * ‖x‖ := by
  obtain ⟨g, hg⟩ := (Fintype.linearCombination ℝ v).exists_rightInverse_of_surjective ((Fintype.range_linearCombination ℝ v).trans h)
  exact ⟨_, norm_nonneg g.toContinuousLinearMap, fun x => ⟨g x, LinearMap.congr_fun hg x, fun i =>
    (norm_le_pi_norm _ i).trans (g.toContinuousLinearMap.le_opNorm x)⟩⟩

theorem grad (he : IsCasimirFamily e) (h3 : St_lie k n) (h12 : SmoothVectorSpaceProperties η U J) (c : ℂ) :
    ∃ K : ℝ, 0 < K ∧ ∀ φ X, IsSmoothBoundedCuspidalVector η φ → LieLaplacian e φ = c • φ → ‖J (D X φ)‖ ≤ K * ‖X‖ * ‖J φ‖ := by
  obtain ⟨K, K0, hK⟩ := coef he.1
  refine ⟨r * K * (‖c‖ + 1) + 1, by positivity, fun φ X s l => ?_⟩
  obtain ⟨cc, -, -, -, h⟩ := h12.2 φ s
  have a : ∑ i, ‖J (D (e i) φ)‖ ^ 2 ≤ ‖c‖ * ‖J φ‖ ^ 2 := by
    have : ((∑ i, ‖J (D (e i) φ)‖ ^ 2 : ℝ) : ℂ) = -(c * ⟪J φ, J φ⟫_ℂ) := by
      rw [← inner_smul_right, ← map_smul, ← l, LieLaplacian, map_sum, inner_sum, ← Finset.sum_neg_distrib, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (h _).2.2.1 _ (h _).1, inner_self_eq_norm_sq_to_K]; simp
    have := congrArg norm this
    rw [Complex.norm_of_nonneg (by positivity), norm_neg, norm_mul, inner_self_eq_norm_sq_to_K] at this
    simpa using this.le
  have a' : ∀ i, ‖J (D (e i) φ)‖ ≤ (‖c‖ + 1) * ‖J φ‖ := fun i => (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    (((Finset.single_le_sum (f := fun i => ‖J (D (e i) φ)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans a).trans (by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg c]) (sq_nonneg _)))
  obtain ⟨t, ht, bt⟩ := hK X
  have : J (D X φ) = ∑ i, t i • J (D (e i) φ) := by
    rw [← ht, D_sum h3 cc, map_sum]; simp only [J.map_smul_of_tower]
  rw [this]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => K * ‖X‖ * ((‖c‖ + 1) * ‖J φ‖)) fun i _ => (norm_smul_le _ _).trans
    (mul_le_mul (bt i) (a' i) (norm_nonneg _) (by positivity)))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_nonneg (norm_nonneg X) (norm_nonneg (J φ))]

theorem below (b : Base η μ U J) (he : IsCasimirFamily e) (h2 : St_gen k n) (h3 : St_lie k n) (h10 : ApproximateIdentityExists n η) (h12 : SmoothVectorSpaceProperties η U J) (M : (Ad k)ˣ) (c : ℂ) :
    ∃ β, Good η β ∧ ∀ φ, IsSmoothBoundedCuspidalVector η φ → Lev Set.univ M φ → LieLaplacian e φ = c • φ → ‖J φ‖ / 2 ≤ ‖J (rightConvolution₆ β φ)‖ := by
  obtain ⟨K, K0, hK⟩ := grad he h3 h12 c
  obtain ⟨β, g, s, t⟩ := h10
  have t1 := Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 (t 1 continuous_const).1 1) (1 / 4) (by norm_num)
  obtain ⟨i, si, ti⟩ := ((s _ (h2.2.2 M (1 / 4 / K) (by positivity))).and t1).exists
  refine ⟨β i, g i, fun φ h l a => ?_⟩
  obtain ⟨-, ll, -, ry, dx⟩ := h12.2 φ h
  obtain ⟨-, -, ll', f⟩ := b.sm φ (β i) ll (g i).cc.1
  have f := f φ ll.1
  have f' : ∀ y, sc (fun g => φ (g * y)) φ = ⟪J φ, U y (J φ)⟫_ℂ := fun y => by rw [← (ry y).2, b.inn (b.act ll y).1 ll]; rfl
  simp only [← b.inn ll' ll, f'] at f
  obtain ⟨⟨c1, c2⟩, c3⟩ := (g i).cc
  have := low (sq_nonneg ‖J φ‖) (c1.integrable_of_hasCompactSupport c2)
    ((c1.mul (continuous_const.inner (𝕜 := ℂ) (b.ex.1 (J φ)))).integrable_of_hasCompactSupport c2.mul_right) c3
    (by simpa [rightConvolution₆, dist_eq_norm] using ti.le) (F := fun y => ⟪J φ, U y (J φ)⟫_ℂ) fun y hy => by
      obtain ⟨X, hX, q⟩ := si hy
      have m := (mv (u := fun t : ℝ => U (ex (t • X))) (by rw [(h2.2.1 X).2.1, map_one]) (fun s t => by rw [(h2.2.1 X).2.2.1, map_mul])
        (dx X).2.1).trans (hK φ X h a)
      rw [one_smul, ← (ry _).2, ← q φ l, (ry _).2] at m
      have : ((‖J φ‖ ^ 2 : ℝ) : ℂ) = ⟪J φ, J φ⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp
      rw [this, ← inner_sub_right]
      rw [lt_div_iff₀' K0] at hX
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (m.trans (mul_le_mul_of_nonneg_right hX.le (norm_nonneg _)))
        (norm_nonneg _)).trans_eq (by ring))
  rw [← f] at this
  have := this.trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg (J φ)).eq_or_lt with z | z
  · rw [← z, zero_div]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by linarith) z
end BorelJacquetFiniteDimension

open BorelJacquetFiniteDimension in
theorem borelJacquet_finite_dimension (b : Base η μ U J) (he : IsCasimirFamily e) (h2 : St_gen k n) (h3 : St_lie k n) (h4 : St_env e) (h10 : ApproximateIdentityExists n η) (h12 : SmoothVectorSpaceProperties η U J) :
    St_rel η e := by
  intro M p hp
  obtain ⟨Q, hQ, o⟩ := sm h3 h12 M
  have oL : IsEndomorphismOn Q (LieLaplacian e) := .la o
  obtain ⟨T, hT⟩ := id oL
  have := b.ms.1
  have := ker_fin T (fun c => by
    obtain ⟨β, g, lo⟩ := below b he h2 h3 h10 h12 M c
    obtain ⟨C, -, hC⟩ := BorelJacquetSmoothVectors.godement_good_kernel_convolution_bound b g
    have s : ∀ φ : T.eigenspace c, IsSmoothBoundedCuspidalVector η φ.1.1 := fun φ => ((hQ _).1 φ.1.2).1
    have ct : ∀ φ : T.eigenspace c, Continuous φ.1.1 := fun φ => (h3.2.2.1 _ (h12.2 _ (s φ)).1).1
    have ll := fun φ => (b.sm _ β (h12.2 _ (s φ)).2.1 g.cc.1).2.2.1
    refine hs (m1 k n) (J ∘ₗ Q.subtype ∘ₗ (T.eigenspace c).subtype) ((injective_iff_map_eq_zero _).2 fun φ z => ?_)
      ⟨⟨fun φ => rightConvolution₆ β φ.1.1, fun φ ψ => convolution_add_of_continuous g.cc.1 (ct φ) (ct ψ)⟩, fun a φ => convolution_smul_right β _ a⟩ C (fun φ x => ?_)
      (fun φ => BorelJacquetSmoothVectors.int2 (ll φ)) fun φ => (pow_le_pow_left₀ (by positivity) (lo _ (s φ) ((hQ _).1 φ.1.2).2 ?_) 2).trans_eq (BorelJacquetSmoothVectors.nsq b (ll φ))
    · by_contra ne
      exact ((h12.2 _ (s φ)).2.2.1 fun z => ne (Subtype.ext (Subtype.ext z))).2 z
    · obtain ⟨-, cu, z, w, hw, -⟩ := s φ
      have := (hC w (hw ▸ cu) (hw ▸ z) x).2
      rwa [hw] at this
    · rw [← hT, Module.End.mem_eigenspace_iff.1 φ.2]; rfl) p hp
  have v : ∀ φ, φ ∈ (LinearMap.ker (Polynomial.aeval T p)).map Q.subtype ↔ IsKilledByLaplacianPolynomial η e M p φ := fun φ =>
    ⟨by rintro ⟨φ, z, rfl⟩; exact ⟨((hQ _).1 φ.2).1, ((hQ _).1 φ.2).2, (pl_coe_eq_aeval T hT p φ).trans (congrArg Subtype.val z)⟩,
      fun h => ⟨⟨φ, (hQ _).2 ⟨h.1, h.2.1⟩⟩, Subtype.ext ((pl_coe_eq_aeval T hT p _).symm.trans h.2.2), rfl⟩⟩
  refine ⟨⟨_, v⟩, fs_le fun φ h => (v φ).2 h, fun φ h => ?_⟩
  have m := (hQ _).2 ⟨h.1, h.2.1⟩
  exact ⟨((hQ _).1 (oL.mem m)).1, ((hQ _).1 (oL.mem m)).2, oL.pl oL (fun _ _ => rfl) m h.2.2⟩
end GeneralLinearForms.BorelJacquet
