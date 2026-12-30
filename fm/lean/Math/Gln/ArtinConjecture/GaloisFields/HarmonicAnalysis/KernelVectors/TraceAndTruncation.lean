import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex
open scoped ComplexConjugate Classical
noncomputable section
namespace ArtinGaloisProofs.KernelTraceTruncation

lemma integrable_bdd {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℂ}
    (hm : Measurable f) (b : ℝ) (hb : ∀ x, ‖f x‖ ≤ b) : Integrable f μ :=
  (integrable_const b).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)

lemma apply_eq_sum {d : ℕ} (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    (u : EuclideanSpace ℂ (Fin d)) (a : Fin d) :
    T u a = ∑ b, u b * T (EuclideanSpace.single b 1) a := by
  have h : u = ∑ b, u b • EuclideanSpace.single b (1 : ℂ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℂ).sum_repr u).symm
  conv_lhs => rw [h]
  simp [map_sum]

lemma norm_sq_le_one {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (T : E →L[ℂ] F) (hT : ‖T‖ ≤ 1) (u : E) (hu : ‖u‖ = 1) : ‖T u‖ ^ 2 ≤ 1 := by
  refine pow_le_one₀ (norm_nonneg _) ?_
  simpa [hu] using T.le_of_opNorm_le hT u

lemma weight_bound {d : ℕ} (w : Fin d → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) (hT : ‖T‖ ≤ 1) :
    ∑ p : Fin d × Fin d, √(w p.1) * √(w p.2) * ‖T (EuclideanSpace.single p.2 1) p.1‖ ^ 2 ≤ 1 := by
  have col : ∀ b, ∑ a, ‖T (EuclideanSpace.single b 1) a‖ ^ 2 ≤ 1 := fun b => by
    rw [← EuclideanSpace.norm_sq_eq]
    exact norm_sq_le_one T hT _ (by simp)
  have row : ∀ a, ∑ b, ‖T (EuclideanSpace.single b 1) a‖ ^ 2 ≤ 1 := fun a => by
    have he : ∀ b, ‖T (EuclideanSpace.single b 1) a‖ =
        ‖ContinuousLinearMap.adjoint T (EuclideanSpace.single a 1) b‖ := fun b => by
      have h := ContinuousLinearMap.adjoint_inner_left T (EuclideanSpace.single b (1 : ℂ)) (EuclideanSpace.single a 1)
      simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] at h
      rw [← h, RCLike.norm_conj]
    simp_rw [he]
    rw [← EuclideanSpace.norm_sq_eq]
    exact norm_sq_le_one _ (by simpa using hT) _ (by simp)
  rw [Fintype.sum_prod_type]
  calc ∑ a, ∑ b, √(w a) * √(w b) * ‖T (EuclideanSpace.single b 1) a‖ ^ 2
      ≤ ∑ a, ∑ b, (w a / 2 * ‖T (EuclideanSpace.single b 1) a‖ ^ 2 + w b / 2 * ‖T (EuclideanSpace.single b 1) a‖ ^ 2) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith [sq_nonneg (√(w a) - √(w b)), Real.sq_sqrt (hw a), Real.sq_sqrt (hw b)]
    _ ≤ ∑ a, w a / 2 + ∑ b, w b / 2 := by
        simp_rw [Finset.sum_add_distrib]
        refine add_le_add (Finset.sum_le_sum fun a _ => ?_) ?_
        · rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right (by linarith [hw a]) (row a)
        · rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun b _ => ?_
          rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right (by linarith [hw b]) (col b)
    _ = 1 := by rw [← Finset.sum_div, hs]; norm_num

lemma trunc {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {d : ℕ} (e : Fin d → X → ℂ)
    (w : Fin d → ℝ) (k : X → EuclideanSpace ℂ (Fin d))
    (he : ∀ a, Measurable (e a) ∧ (∃ b, ∀ x, ‖e a x‖ ≤ b) ∧ 0 ≤ w a)
    (hk : ∀ x a, k x a = Real.sqrt (w a) * conj (e a x)) (hs : ∑ a, w a = 1)
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) (h : X → ℂ) (hT : ‖T‖ ≤ 1)
    (hm : Measurable h) (hb : ∃ b, ∀ x, ‖h x‖ ≤ b) :
    ‖∫ x, h x * inner ℂ (k x) (T (k x)) ∂μ‖ ^ 2 ≤
      ‖∫ x, h x * ∫ x', conj (h x') * (‖∑ a, (Real.sqrt (w a) : ℂ) * conj (e a x) * e a x'‖ ^ 2 : ℝ) ∂μ ∂μ‖ := by
  have hi : ∀ (p : Fin d × Fin d), Integrable (fun x => h x * (e p.1 x * conj (e p.2 x))) μ := fun p => by
    obtain ⟨bh, hbh⟩ := hb
    obtain ⟨b₁, hb₁⟩ := (he p.1).2.1
    obtain ⟨b₂, hb₂⟩ := (he p.2).2.1
    refine integrable_bdd (hm.mul ((he p.1).1.mul (Complex.continuous_conj.measurable.comp (he p.2).1)))
      (bh * (b₁ * b₂)) fun x => ?_
    have n0 := (norm_nonneg (h x)).trans (hbh x)
    have n1 := (norm_nonneg (e p.1 x)).trans (hb₁ x)
    simp only [norm_mul, RCLike.norm_conj]
    gcongr
    exacts [hbh x, hb₁ x, hb₂ x]
  let c : Fin d × Fin d → ℝ := fun p => √(w p.1) * √(w p.2)
  let t : Fin d × Fin d → ℂ := fun p => T (EuclideanSpace.single p.2 1) p.1
  let m : Fin d × Fin d → ℂ := fun p => ∫ x, h x * (e p.1 x * conj (e p.2 x)) ∂μ
  have hc : ∀ p, 0 ≤ c p := fun p => by positivity
  have hin : ∀ x, h x * inner ℂ (k x) (T (k x)) =
      ∑ p, ((c p : ℂ) * t p) * (h x * (e p.1 x * conj (e p.2 x))) := fun x => by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RCLike.inner_apply, apply_eq_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hk, c, t, map_mul, conj_ofReal, conj_conj, ofReal_mul]
    ring
  have lhs : ∫ x, h x * inner ℂ (k x) (T (k x)) ∂μ = ∑ p, ((c p : ℂ) * t p) * m p := by
    simp_rw [hin]
    rw [integral_finsetSum _ fun p _ => (hi p).const_mul _]
    simp_rw [integral_const_mul]
    rfl
  have hg : ∀ x x', ((‖∑ a, (√(w a) : ℂ) * conj (e a x) * e a x'‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : Fin d × Fin d, ((c p : ℂ) * (e p.1 x * conj (e p.2 x))) * conj (e p.1 x' * conj (e p.2 x')) := fun x x' => by
    rw [ofReal_pow, ← conj_mul', map_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [c, map_mul, conj_ofReal, conj_conj, ofReal_mul]
    ring
  have hconj : ∀ p : Fin d × Fin d, Integrable (fun x => conj (h x * (e p.1 x * conj (e p.2 x)))) μ :=
    fun p => Complex.conjCLE.toContinuousLinearMap.integrable_comp (hi p)
  have hinner : ∀ x, h x * ∫ x', conj (h x') * ((‖∑ a, (√(w a) : ℂ) * conj (e a x) * e a x'‖ ^ 2 : ℝ) : ℂ) ∂μ =
      ∑ p : Fin d × Fin d, ((c p : ℂ) * conj (m p)) * (h x * (e p.1 x * conj (e p.2 x))) := fun x => by
    have he' : ∀ x', conj (h x') * ((‖∑ a, (√(w a) : ℂ) * conj (e a x) * e a x'‖ ^ 2 : ℝ) : ℂ) =
        ∑ p : Fin d × Fin d, ((c p : ℂ) * (e p.1 x * conj (e p.2 x))) * conj (h x' * (e p.1 x' * conj (e p.2 x'))) := fun x' => by
      rw [hg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [map_mul]
      ring
    simp_rw [he']
    rw [integral_finsetSum _ fun p _ => Integrable.const_mul
      (hconj p) _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul, integral_conj]
    ring
  have rhs : ∫ x, h x * ∫ x', conj (h x') * ((‖∑ a, (√(w a) : ℂ) * conj (e a x) * e a x'‖ ^ 2 : ℝ) : ℂ) ∂μ ∂μ =
      ((∑ p, c p * ‖m p‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hinner]
    rw [integral_finsetSum _ fun p _ => (hi p).const_mul _, ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul, ofReal_mul (c p) (‖m p‖ ^ 2), ofReal_pow, ← conj_mul', ← mul_assoc]
  rw [lhs, rhs, norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (hc p) (sq_nonneg _))]
  calc ‖∑ p, ((c p : ℂ) * t p) * m p‖ ^ 2
      ≤ (∑ p, c p * ‖t p‖ * ‖m p‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (hc p)]
    _ ≤ (∑ p, c p * ‖t p‖ ^ 2) * ∑ p, c p * ‖m p‖ ^ 2 :=
        Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => mul_nonneg (hc p) (sq_nonneg _))
          (fun p _ => mul_nonneg (hc p) (sq_nonneg _)) (fun p _ => le_of_eq (by ring))
    _ ≤ ∑ p, c p * ‖m p‖ ^ 2 :=
        mul_le_of_le_one_left (Finset.sum_nonneg fun p _ => mul_nonneg (hc p) (sq_nonneg _)) (weight_bound w (fun a => (he a).2.2) hs T hT)

lemma proj_sum_le {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (v : ι → E) (hv : Orthonormal ℂ v) (s : Finset ι) (V : Submodule ℂ E) (hs : ∀ i ∈ s, v i ∈ V) :
    ∑ i ∈ s, ‖S.starProjection (v i)‖ ^ 2 ≤ Module.finrank ℂ (Submodule.map S.starProjection.toLinearMap V) := by
  set U := Submodule.map S.starProjection.toLinearMap V with hU
  let u := stdOrthonormalBasis ℂ U
  have huS : ∀ j, S.starProjection (u j : E) = (u j : E) := fun j => by
    obtain ⟨z, -, hz⟩ := Submodule.mem_map.1 (u j).2
    refine Submodule.starProjection_eq_self_iff.2 ?_
    rw [← hz]
    exact Submodule.starProjection_apply_mem _ _
  have key : ∀ i ∈ s, ‖S.starProjection (v i)‖ ^ 2 = ∑ j, ‖inner ℂ (v i) (u j : E)‖ ^ 2 := fun i hi => by
    have hm : S.starProjection (v i) ∈ U := Submodule.mem_map_of_mem (hs i hi)
    have h := u.sum_sq_norm_inner_left (⟨_, hm⟩ : U)
    change _ = ‖S.starProjection (v i)‖ ^ 2 at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.coe_inner, Submodule.inner_starProjection_left_eq_right, huS]
  rw [Finset.sum_congr rfl key, Finset.sum_comm]
  calc ∑ j, ∑ i ∈ s, ‖inner ℂ (v i) (u j : E)‖ ^ 2 ≤ ∑ _j : Fin (Module.finrank ℂ U), (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => (hv.sum_inner_products_le (u j : E)).trans_eq ?_
        have h := u.orthonormal.1 j
        rw [Submodule.coe_norm] at h
        rw [h, one_pow]
    _ = _ := by simp

lemma trace_bound {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {d : ℕ} (e : Fin d → X → ℂ)
    (w : Fin d → ℝ) (k : X → EuclideanSpace ℂ (Fin d))
    (he : ∀ a, Measurable (e a) ∧ (∃ b, ∀ x, ‖e a x‖ ≤ b) ∧ 0 ≤ w a)
    (ho : ∀ a b, ∫ x, e a x * conj (e b x) ∂μ = if a = b then 1 else 0)
    (hk : ∀ x a, k x a = Real.sqrt (w a) * conj (e a x)) (hs : ∑ a, w a = 1)
    (J : Type) [Fintype J] (S : Submodule ℂ (EuclideanSpace ℂ (Fin d × J))) (n : ℝ → ℝ)
    (hn : ∀ y > (0 : ℝ), (Module.finrank ℂ
      (Submodule.map S.starProjection.toLinearMap (Submodule.span ℂ {v | ∃ a t, y ≤ w a ∧ v = EuclideanSpace.single (a, t) 1})) : ℝ) ≤ n y)
    (hni : IntegrableOn n (Set.Ioc 0 1)) :
    ∫ x, ∑ t, ‖S.starProjection (ArtinGalois.BalanceStatements.tens (k x) (Pi.single t 1))‖ ^ 2 ∂μ ≤ ∫ y in Set.Ioc (0 : ℝ) 1, n y := by
  classical
  let v : Fin d × J → EuclideanSpace ℂ (Fin d × J) := fun p => S.starProjection (EuclideanSpace.single p 1)
  have hp : ∀ x t, S.starProjection (ArtinGalois.BalanceStatements.tens (k x) (Pi.single t 1)) = ∑ a, k x a • v (a, t) := fun x t => by
    have h : ArtinGalois.BalanceStatements.tens (k x) (Pi.single t 1) = ∑ a, k x a • EuclideanSpace.single (a, t) (1 : ℂ) := by
      ext p
      obtain ⟨a, s⟩ := p
      simp [ArtinGalois.BalanceStatements.tens, Pi.single_apply, ite_and]
    rw [h, map_sum]
    simp only [map_smul]
    rfl
  have hi : ∀ a b (z : ℂ), Integrable (fun x => e a x * conj (e b x) * z) μ := fun a b z => by
    obtain ⟨b₁, hb₁⟩ := (he a).2.1
    obtain ⟨b₂, hb₂⟩ := (he b).2.1
    refine (integrable_bdd ((he a).1.mul (Complex.continuous_conj.measurable.comp (he b).1)) (b₁ * b₂) fun x => ?_).mul_const z
    have n1 := (norm_nonneg (e a x)).trans (hb₁ x)
    simp only [Pi.mul_apply, Function.comp_apply, norm_mul, RCLike.norm_conj]
    gcongr
    exacts [hb₁ x, hb₂ x]
  let g : J → X → ℂ := fun t x => ∑ a, ∑ b, e a x * conj (e b x) * ((√(w a) * √(w b) : ℂ) * inner ℂ (v (a, t)) (v (b, t)))
  have hgi : ∀ t, Integrable (g t) μ := fun t => integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b _
  have hg : ∀ x t, ‖S.starProjection (ArtinGalois.BalanceStatements.tens (k x) (Pi.single t 1))‖ ^ 2 = RCLike.re (g t x) := fun x t => by
    rw [hp, @norm_sq_eq_re_inner ℂ, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [inner_smul_left, inner_smul_right, hk, map_mul, conj_ofReal, conj_conj]
    ring
  have hv : ∀ t, ∫ x, g t x ∂μ = ((∑ a, w a * ‖v (a, t)‖ ^ 2 : ℝ) : ℂ) := fun t => by
    simp only [g]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b _, ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hi a b _]
    simp_rw [integral_mul_const, ho, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [inner_self_eq_norm_sq_to_K, ← ofReal_mul, Real.mul_self_sqrt (he a).2.2]
    push_cast
    rfl
  have hlhs : ∫ x, ∑ t, ‖S.starProjection (ArtinGalois.BalanceStatements.tens (k x) (Pi.single t 1))‖ ^ 2 ∂μ = ∑ a, ∑ t, w a * ‖v (a, t)‖ ^ 2 := by
    simp_rw [hg]
    rw [integral_finsetSum _ fun t _ => (hgi t).re, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_re (hgi t), hv]
    exact ofReal_re _
  rw [hlhs]
  let q : Fin d → ℝ := fun a => ∑ t, ‖v (a, t)‖ ^ 2
  let f : Fin d → ℝ → ℝ := fun a => (Set.Ioc 0 (w a)).indicator fun _ => q a
  have hw1 : ∀ a, w a ≤ 1 := fun a => hs ▸ Finset.single_le_sum (fun b _ => (he b).2.2) (Finset.mem_univ a)
  have hfi : ∀ a, IntegrableOn (f a) (Set.Ioc 0 1) := fun a => (integrableOn_const (by simp)).indicator measurableSet_Ioc
  have hf : ∀ a, ∫ y in Set.Ioc (0 : ℝ) 1, f a y = ∑ t, w a * ‖v (a, t)‖ ^ 2 := fun a => by
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 (Set.Ioc_subset_Ioc_right (hw1 a)),
      setIntegral_const, Real.volume_real_Ioc_of_le (he a).2.2, sub_zero, smul_eq_mul, Finset.mul_sum]
  simp_rw [← hf]
  rw [← integral_finsetSum _ fun a _ => hfi a]
  refine setIntegral_mono_on (integrable_finsetSum _ fun a _ => hfi a) hni measurableSet_Ioc fun y hy => le_trans ?_ (hn y hy.1)
  have hsum : ∑ a, f a y = ∑ p ∈ Finset.univ.filter (fun p : Fin d × J => y ≤ w p.1), ‖v p‖ ^ 2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : y ≤ w a
    · simp [f, q, h, hy.1]
    · simp [f, h]
  rw [hsum]
  refine proj_sum_le S _ (EuclideanSpace.orthonormal_single) _ _ fun p hp => Submodule.subset_span ⟨p.1, p.2, (Finset.mem_filter.1 hp).2, rfl⟩

end ArtinGaloisProofs.KernelTraceTruncation

namespace ArtinGalois.MeanValueTheory

theorem kernLin_holds : ArtinGalois.MeanValueTheory.KernLin := by
  intro X _ μ _ d e w k he ho hk hs
  exact ⟨fun T h hT hm hb => ArtinGaloisProofs.KernelTraceTruncation.trunc μ e w k he hk hs T h hT hm hb,
    fun J _ S n hn hni => ArtinGaloisProofs.KernelTraceTruncation.trace_bound μ e w k he ho hk hs J S n hn hni⟩

end ArtinGalois.MeanValueTheory
