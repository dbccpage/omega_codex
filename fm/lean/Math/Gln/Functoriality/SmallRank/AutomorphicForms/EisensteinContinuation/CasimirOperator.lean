import Mathlib
section
open Filter Topology
noncomputable section
namespace EisensteinContinuation.M
abbrev RealMatrixProduct (W ι : Type) := W → ι → ι → ℝ
variable {W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
def mul (a b : RealMatrixProduct W ι) : RealMatrixProduct W ι := fun w i k => ∑ l, a w i l * b w l k
def one (W ι : Type) [DecidableEq ι] : RealMatrixProduct W ι := fun _ i k => if i = k then 1 else 0
def ElementaryMatrixAtPlace (w : W) (i k : ι) : RealMatrixProduct W ι := fun w' i' k' => if w' = w ∧ i' = i ∧ k' = k then 1 else 0
variable {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
structure Ctx (π : G →* (H →L[ℂ] H)) (U : Set (RealMatrixProduct W ι)) (j : RealMatrixProduct W ι → G) : Prop where
  iso : ∀ g x, ‖π g x‖ = ‖x‖
  irr : ∀ Z : Submodule ℂ H, IsClosed (Z : Set H) → (∀ g, ∀ x ∈ Z, π g x ∈ Z) → Z = ⊥ ∨ Z = ⊤
  op : IsOpen U
  one_mem : one W ι ∈ U
  mul_mem : ∀ a ∈ U, ∀ b ∈ U, mul a b ∈ U ∧ j (mul a b) = j a * j b
  inv : ∀ a ∈ U, ∃ a' ∈ U, mul a a' = one W ι ∧ mul a' a = one W ι
  conj : ∀ g, ∃ p p', mul p p' = one W ι ∧ ∀ a ∈ U, g⁻¹ * j a * g = j (mul (mul p a) p')
def IsTwiceDifferentiableVector (π : G →* (H →L[ℂ] H)) (j : RealMatrixProduct W ι → G) (v : H) : Prop :=
  ContDiffAt ℝ 2 (fun a => π (j a) v) (one W ι)
def dv (π : G →* (H →L[ℂ] H)) (j : RealMatrixProduct W ι → G) (X : RealMatrixProduct W ι) (v : H) : H :=
  fderiv ℝ (fun a => π (j a) v) (one W ι) X
def IsWeakLimitOfCombinations (π : G →* (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop := ∀ v v' u u' : H,
  (∀ g, inner ℂ u (π g v) = inner ℂ u' (π g v')) → inner ℂ u (T v) = inner ℂ u' (T v')
def StLip : Prop := ∀ (W ι G H : Type) [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : G →* (H →L[ℂ] H)) (U : Set (RealMatrixProduct W ι))
  (j : RealMatrixProduct W ι → G), Ctx π U j → ∀ T : H →L[ℂ] H, IsWeakLimitOfCombinations π T →
  (∀ V : Submodule ℂ H, (∀ v ∈ V, T v = v) → FiniteDimensional ℂ V) → (∃ v, v ≠ 0 ∧ T v = v) →
  (∀ v, T v = v → IsTwiceDifferentiableVector π j v) → ∀ c : ℝ, ∃ C δ : ℝ, 0 < δ ∧ ∀ v, IsTwiceDifferentiableVector π j v →
    (∀ w i k, ‖dv π j (ElementaryMatrixAtPlace w i k - ElementaryMatrixAtPlace w k i) v‖ ≤ c * ‖v‖) →
    ∀ a, ‖a - one W ι‖ < δ → ‖π (j a) v - v‖ ≤ C * ‖a - one W ι‖ * ‖v‖
def StFd : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H),
  (∃ M : ℝ, ∀ (k : ℕ) (e : Fin k → H), Orthonormal ℂ e → ∑ i, ‖T (e i)‖ ^ 2 ≤ M) →
  ∀ V : Submodule ℂ H, (∀ v ∈ V, ‖T v - v‖ ≤ 1 / 2 * ‖v‖) → FiniteDimensional ℂ V
end EisensteinContinuation.M
end
end
section
open Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.M
theorem stFd : StFd := by
  intro H _ _ T ⟨M, hM⟩ V hV
  by_contra hfd
  let b := Module.Basis.ofVectorSpace ℂ V
  have : Infinite (Module.Basis.ofVectorSpaceIndex ℂ V) := by
    by_contra h
    have := not_infinite_iff_finite.1 h
    exact hfd (Module.Finite.of_basis b)
  have li := b.linearIndependent.comp _ (Infinite.natEmbedding _).injective
  have on := InnerProductSpace.gramSchmidtNormed_orthonormal li
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * M)
  set e := InnerProductSpace.gramSchmidtNormed ℂ (b ∘ Infinite.natEmbedding _)
  have o2 : Orthonormal ℂ fun i : Fin k => (e i).1 := (on.comp _ Fin.val_injective).comp_linearIsometry V.subtypeₗᵢ
  have h1 := hM k _ o2
  have h2 : ∀ i : Fin k, (1 / 4 : ℝ) ≤ ‖T (e i).1‖ ^ 2 := fun i => by
    have a := hV _ (e i).2
    have c := o2.1 i
    have d := norm_sub_norm_le (e i).1 (T (e i).1)
    rw [norm_sub_rev] at d
    nlinarith
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  simp at this
  linarith
variable {W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
theorem mul_assoc' (a b c : RealMatrixProduct W ι) : mul (mul a b) c = mul a (mul b c) := by
  funext w i k
  simp only [mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem one_mul' (a : RealMatrixProduct W ι) : mul (one W ι) a = a := by funext w i k; simp [mul, one]
theorem mul_one' (a : RealMatrixProduct W ι) : mul a (one W ι) = a := by funext w i k; simp [mul, one]
def mulL (a : RealMatrixProduct W ι) : RealMatrixProduct W ι →L[ℝ] RealMatrixProduct W ι := LinearMap.toContinuousLinearMap
  { toFun := mul a
    map_add' := fun b c => by funext w i k; simp [mul, mul_add, Finset.sum_add_distrib]
    map_smul' := fun t b => by funext w i k; simp [mul, Finset.mul_sum, mul_left_comm] }
def mulR (b : RealMatrixProduct W ι) : RealMatrixProduct W ι →L[ℝ] RealMatrixProduct W ι := LinearMap.toContinuousLinearMap
  { toFun := fun a => mul a b
    map_add' := fun a c => by funext w i k; simp [mul, add_mul, Finset.sum_add_distrib]
    map_smul' := fun t a => by funext w i k; simp [mul, Finset.mul_sum, mul_assoc] }
theorem mulL_apply (a b : RealMatrixProduct W ι) : mulL a b = mul a b := rfl
theorem mulR_apply (a b : RealMatrixProduct W ι) : mulR b a = mul a b := rfl
theorem norm_mul_le' (a b : RealMatrixProduct W ι) : ‖mul a b‖ ≤ Fintype.card ι * (‖a‖ * ‖b‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => (pi_norm_le_iff_of_nonneg (by positivity)).2
    fun i => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  have e : ∀ (c : RealMatrixProduct W ι) i k, ‖c w i k‖ ≤ ‖c‖ := fun c i k =>
    (norm_le_pi_norm _ k).trans ((norm_le_pi_norm _ i).trans (norm_le_pi_norm c w))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => (norm_mul_le _ _).trans
    (mul_le_mul (e a i l) (e b l k) (norm_nonneg _) (norm_nonneg _))).trans (by simp))
theorem expand (X : RealMatrixProduct W ι) : X = ∑ w, ∑ i, ∑ k, X w i k • ElementaryMatrixAtPlace w i k := by
  funext w i k
  simp [ElementaryMatrixAtPlace, Finset.sum_apply, ite_and]
theorem mul_elementaryMatrixAtPlace_mul (p p' : RealMatrixProduct W ι) (w : W) (i k : ι) :
    mul (mul p (ElementaryMatrixAtPlace w i k)) p' = ∑ a, ∑ b, (p w a i * p' w k b) • ElementaryMatrixAtPlace w a b := by
  funext w' a' b'
  by_cases h : w' = w
  · subst h; simp [mul, ElementaryMatrixAtPlace, Finset.sum_apply, ite_and]
  · simp [mul, ElementaryMatrixAtPlace, Finset.sum_apply, h]
theorem trace_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (β : RealMatrixProduct W ι →ₗ[ℝ] RealMatrixProduct W ι →ₗ[ℝ] E)
    {p p' : RealMatrixProduct W ι} (h : mul p p' = one W ι) :
    ∑ w, ∑ i, ∑ k, β (mul (mul p (ElementaryMatrixAtPlace w i k)) p') (mul (mul p (ElementaryMatrixAtPlace w k i)) p') =
      ∑ w, ∑ i, ∑ k, β (ElementaryMatrixAtPlace w i k) (ElementaryMatrixAtPlace w k i) := by
  refine Finset.sum_congr rfl fun w _ => ?_
  have d : ∀ a b, ∑ i, p w a i * p' w i b = if a = b then 1 else 0 := fun a b => congrFun (congrFun (congrFun h w) a) b
  simp only [mul_elementaryMatrixAtPlace_mul, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  calc _ = ∑ c, ∑ e, ∑ a, ∑ b, ((∑ k, p w c k * p' w k b) * ∑ i, p w a i * p' w i e) • β (ElementaryMatrixAtPlace w a b) (ElementaryMatrixAtPlace w c e) := by
        simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_smul]
        simp only [← Finset.sum_product', Finset.univ_product_univ]
        refine Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, x.1, x.2.1),
          fun y => (y.2.2.2.2.1, y.2.2.2.2.2, y.1, y.2.1, y.2.2.1, y.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun x => ?_
        simp only [Equiv.coe_fn_mk]; congr 1; ring
    _ = _ := by
        simp only [d, mul_ite, mul_one, mul_zero, ite_smul, one_smul, zero_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single e (fun a _ ha => by simp [ha]) (by simp)]
        simp
variable {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : G →* (H →L[ℂ] H)} {U : Set (RealMatrixProduct W ι)} {j : RealMatrixProduct W ι → G} (c : Ctx π U j)
include c
theorem Ctx.inner_map (g x y) : inner ℂ (π g x) (π g y) = inner ℂ x y :=
  LinearIsometry.inner_map_map ⟨(π g).toLinearMap, c.iso g⟩ x y
theorem π_mul (g h x) : π (g * h) x = π g (π h x) := by rw [map_mul]; rfl
theorem Ctx.adj (g x y) : inner ℂ x (π g y) = inner ℂ (π g⁻¹ x) y := by
  rw [← c.inner_map g⁻¹, ← π_mul c, inv_mul_cancel, map_one]; rfl
theorem Ctx.j_one : j (one W ι) = 1 := by
  have := (c.mul_mem _ c.one_mem _ c.one_mem).2
  rw [one_mul'] at this
  exact mul_left_cancel (a := j (one W ι)) (by rw [← this, mul_one])
def IsDifferentiableVector (π : G →* (H →L[ℂ] H)) (j : RealMatrixProduct W ι → G) (v : H) : Prop := DifferentiableAt ℝ (fun a => π (j a) v) (one W ι)
theorem Ctx.fd_at {v} (h : IsDifferentiableVector π j v) {a a'} (ha : a ∈ U) (ha' : a' ∈ U) (e : mul a a' = one W ι)
    (e' : mul a' a = one W ι) : HasFDerivAt (fun b => π (j b) v) (((π (j a)).restrictScalars ℝ).comp
      ((fderiv ℝ (fun b => π (j b) v) (one W ι)).comp (mulL a'))) a := by
  have h1 : HasFDerivAt (fun b => π (j b) v) (fderiv ℝ (fun b => π (j b) v) (one W ι)) (mulL a' a) := by rw [mulL_apply, e']; exact h.hasFDerivAt
  refine (((π (j a)).restrictScalars ℝ).hasFDerivAt.comp a (h1.comp a (mulL a').hasFDerivAt)).congr_of_eventuallyEq ?_
  filter_upwards [c.op.mem_nhds ha] with b hb
  show _ = π (j a) (π (j (mul a' b)) v)
  rw [← π_mul c, ← (c.mul_mem a ha _ (c.mul_mem a' ha' b hb).1).2, ← mul_assoc', e, one_mul']
omit c in
theorem IsTwiceDifferentiableVector.dd {v} (h : IsTwiceDifferentiableVector π j v) : IsDifferentiableVector π j v := h.differentiableAt (by norm_num)
theorem Ctx.isDifferentiableVector_derivVector {v} (h : IsTwiceDifferentiableVector π j v) (Y) : IsDifferentiableVector π j (dv π j Y v) := by
  have h1 : ContDiffAt ℝ 1 (fun a => fderiv ℝ (fun b => π (j b) v) a (mulR Y a)) (one W ι) :=
    (h.fderiv_right (by norm_num)).clm_apply (mulR Y).contDiff.contDiffAt
  refine (h1.differentiableAt (by norm_num)).congr_of_eventuallyEq ?_
  filter_upwards [c.op.mem_nhds c.one_mem] with a ha
  obtain ⟨a', ha', e, e'⟩ := c.inv a ha
  rw [(c.fd_at h.dd ha ha' e e').fderiv]
  show _ = π (j a) (fderiv ℝ _ _ (mul a' (mul a Y)))
  rw [← mul_assoc', e', one_mul']; rfl
theorem Ctx.skew {u v} (hu : IsDifferentiableVector π j u) (hv : IsDifferentiableVector π j v) (X) :
    inner ℂ u (dv π j X v) = -inner ℂ (dv π j X u) v := by
  have h1 := hu.hasFDerivAt.inner ℂ hv.hasFDerivAt
  simp only [c.inner_map] at h1
  have := congrArg (fun L => L X) (h1.unique (hasFDerivAt_const _ _))
  simp only [c.j_one, map_one] at this
  exact eq_neg_of_add_eq_zero_left (by simpa [dv] using this)
theorem Ctx.ev_conj (g) : ∃ p p', mul p p' = one W ι ∧ ∀ v, (fun a => π (j a) (π g v)) =ᶠ[𝓝 (one W ι)]
    ((π g).restrictScalars ℝ) ∘ (fun a => π (j a) v) ∘ (mulR p').comp (mulL p) := by
  obtain ⟨p, p', e, h⟩ := c.conj g
  refine ⟨p, p', e, fun v => ?_⟩
  filter_upwards [c.op.mem_nhds c.one_mem] with a ha
  show _ = π g (π (j (mul (mul p a) p')) v)
  rw [← h a ha, ← π_mul c, ← π_mul c]; congr 2; group
theorem Ctx.act (g) : ∃ p p', mul p p' = one W ι ∧ ∀ v, (IsTwiceDifferentiableVector π j v → IsTwiceDifferentiableVector π j (π g v)) ∧
    (IsDifferentiableVector π j v → ∀ X, dv π j X (π g v) = π g (dv π j (mul (mul p X) p') v)) := by
  obtain ⟨p, p', e, h⟩ := c.ev_conj g
  have e1 : (mulR p').comp (mulL p) (one W ι) = one W ι := by
    show mul (mul p _) p' = _
    rw [mul_one', e]
  refine ⟨p, p', e, fun v => ⟨fun hv => ?_, fun hv X => ?_⟩⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (h v)
    exact ((π g).restrictScalars ℝ).contDiff.contDiffAt.comp _
      (ContDiffAt.comp _ (by rw [e1]; exact hv) ((mulR p').comp (mulL p)).contDiff.contDiffAt)
  · have h1 : HasFDerivAt (fun a => π (j a) v) (fderiv ℝ (fun a => π (j a) v) (one W ι)) ((mulR p').comp (mulL p) (one W ι)) := by
      rw [e1]; exact hv.hasFDerivAt
    rw [dv, (h v).fderiv_eq, (((π g).restrictScalars ℝ).hasFDerivAt.comp _
      (h1.comp _ ((mulR p').comp (mulL p)).hasFDerivAt)).fderiv]
    rfl
end EisensteinContinuation.M
end
end
section
open Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.M
theorem contDiff_parametric_setIntegral {A Z X : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [ProperSpace A] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] {K : Set X} (hK : IsCompact K) {z : X → Z} (hz : Continuous z)
    (n : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (Θ : A × Z → F), ContDiff ℝ n Θ →
      ContDiff ℝ n fun a => ∫ h in K, Θ (a, z h) ∂μ := by
  induction n with
  | zero =>
    intro F _ _ Θ hΘ
    exact contDiff_zero.2 (continuous_parametric_integral_of_continuous (f := fun a h => Θ (a, z h))
      (hΘ.continuous.comp (continuous_fst.prodMk (hz.comp continuous_snd))) hK)
  | succ n ih =>
    intro F _ _ Θ hΘ
    push_cast at hΘ ⊢
    obtain ⟨Θ', h1, h2⟩ := contDiff_succ_iff_hasFDerivAt.1 hΘ
    have h3 : ContDiff ℝ n fun p => (Θ' p).comp (ContinuousLinearMap.inl ℝ A Z) := h1.clm_comp contDiff_const
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨_, ih _ _ h3, fun a => ?_⟩
    obtain ⟨B, hB⟩ := ((isCompact_closedBall a 1).prod (hK.image hz)).exists_bound_of_continuousOn
      h3.continuous.continuousOn
    have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    have c1 : ∀ b, Continuous fun h => Θ (b, z h) := fun b => hΘ.continuous.comp (continuous_const.prodMk hz)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.closedBall a 1) (bound := fun _ => B)
      (F' := fun b h => (Θ' (b, z h)).comp (ContinuousLinearMap.inl ℝ A Z))
      (Metric.closedBall_mem_nhds a one_pos) (.of_forall fun b => (c1 b).aestronglyMeasurable)
      ((c1 a).continuousOn.integrableOn_compact hK)
      (h3.continuous.comp (continuous_const.prodMk hz)).aestronglyMeasurable ?_ (integrable_const B)
      (.of_forall fun h b _ => (h2 (b, z h)).comp b (hasFDerivAt_prodMk_left b (z h)))
    filter_upwards [ae_restrict_mem hK.measurableSet] with h hh b hb using hB (b, z h) ⟨hb, h, hh, rfl⟩
variable {W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
theorem contDiff_algebra_mul : ContDiff ℝ 2 fun p : RealMatrixProduct W ι × RealMatrixProduct W ι => mul p.1 p.2 := by
  unfold mul; fun_prop
def matrixAlgebraInverse (a : RealMatrixProduct W ι) : RealMatrixProduct W ι := Ring.inverse (mulL a) (one W ι)
theorem matrixAlgebraInverse_eq {a a' : RealMatrixProduct W ι} (e : mul a a' = one W ι) (e' : mul a' a = one W ι) : matrixAlgebraInverse a = a' := by
  let u : (RealMatrixProduct W ι →L[ℝ] RealMatrixProduct W ι)ˣ := ⟨mulL a, mulL a', ContinuousLinearMap.ext fun b => by
    show mul a (mul a' b) = b
    rw [← mul_assoc', e, one_mul'], ContinuousLinearMap.ext fun b => by
    show mul a' (mul a b) = b
    rw [← mul_assoc', e', one_mul']⟩
  exact (congrArg (fun L : RealMatrixProduct W ι →L[ℝ] RealMatrixProduct W ι => L (one W ι)) (Ring.inverse_unit u)).trans (mul_one' a')
theorem contDiffAt_matrixAlgebraInverse_one : ContDiffAt ℝ 2 matrixAlgebraInverse (one W ι) := by
  let m : RealMatrixProduct W ι →L[ℝ] RealMatrixProduct W ι →L[ℝ] RealMatrixProduct W ι := LinearMap.toContinuousLinearMap
    { toFun := mulL
      map_add' := fun a b => ContinuousLinearMap.ext fun c => (mulR c).map_add a b
      map_smul' := fun t a => ContinuousLinearMap.ext fun c => (mulR c).map_smul t a }
  have e : m (one W ι) = ((1 : (RealMatrixProduct W ι →L[ℝ] RealMatrixProduct W ι)ˣ) : _) := ContinuousLinearMap.ext fun b => one_mul' b
  exact (ContDiffAt.comp _ (g := Ring.inverse) (by rw [e]; exact contDiffAt_ringInverse ℝ 1)
    m.contDiff.contDiffAt).clm_apply contDiffAt_const
variable {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : G →* (H →L[ℂ] H)} {U : Set (RealMatrixProduct W ι)} {j : RealMatrixProduct W ι → G}
  {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsMulLeftInvariant]
  [IsLocallyFiniteMeasure μ] {i : X →* G} {η : X → ℂ}
theorem garding_vector_contDiff_two (c : Ctx π U j) {u : H} (hu : Continuous fun h => π (i h) u) (hs : HasCompactSupport η)
    {η₁ : RealMatrixProduct W ι → ℂ} (h1 : ContDiff ℝ 2 η₁) {η₂ : X → ℂ} (h2 : Continuous η₂) {r : X → RealMatrixProduct W ι}
    (hr : Continuous r) (hη : ∀ h, η h = η₁ (r h) * η₂ h) {e : RealMatrixProduct W ι → X} (he : ContinuousAt e (one W ι))
    (hj : ∀ a ∈ U, j a = i (e a)) (hre : ∀ a ∈ U, ∀ h, r (e a * h) = mul a (r h) ∧ η₂ (e a * h) = η₂ h) :
    IsTwiceDifferentiableVector π j (∫ h, η h • π (i h) u ∂μ) := by
  obtain ⟨K₀, hK₀, hn⟩ := exists_compact_mem_nhds (e (one W ι))
  have cη : Continuous η := (funext hη : η = _) ▸ (h1.continuous.comp hr).mul h2
  have it := (cη.smul hu).integrable_of_hasCompactSupport (μ := μ) hs.smul_right
  have cd := contDiff_parametric_setIntegral μ (hK₀.mul hs) (z := fun h => (r h, η₂ h • π (i h) u)) (hr.prodMk (h2.smul hu)) 2 H
    (fun p : RealMatrixProduct W ι × RealMatrixProduct W ι × H => η₁ (mul p.1 p.2.1) • p.2.2)
    ((h1.comp (contDiff_algebra_mul.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))).smul
      (contDiff_snd.comp contDiff_snd))
  refine (cd.contDiffAt.comp _ contDiffAt_matrixAlgebraInverse_one).congr_of_eventuallyEq ?_
  filter_upwards [c.op.mem_nhds c.one_mem, he.preimage_mem_nhds hn] with a ha hK
  obtain ⟨a', ha', e1, e2⟩ := c.inv a ha
  have k : ∀ h, η₁ (mul a' (r (e a * h))) • η₂ (e a * h) • π (i (e a * h)) u = π (j a) (η h • π (i h) u) := fun h => by
    rw [(hre a ha h).1, (hre a ha h).2, ← mul_assoc', e2, one_mul', smul_smul, ← hη, map_smul, hj a ha, map_mul,
      π_mul c]
  show _ = ∫ h in _, η₁ (mul (matrixAlgebraInverse a) (r h)) • η₂ h • π (i h) u ∂μ
  rw [matrixAlgebraInverse_eq e1 e2, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine ((π (j a)).integral_comp_comm it).symm.trans (Eq.trans ?_ (integral_mul_left_eq_self _ (e a)))
    exact integral_congr_ae (.of_forall fun h => (k h).symm)
  · intro h hh
    have := k ((e a)⁻¹ * h)
    rw [mul_inv_cancel_left] at this
    rw [this, image_eq_zero_of_notMem_tsupport fun h' => hh ⟨_, hK, _, h', mul_inv_cancel_left _ _⟩]
    simp
theorem isWeakLimitOfCombinations_of_integral {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {k : Y → G} {α : Y → ℂ} {T : H →L[ℂ] H}
    (hi : ∀ u, Integrable (fun y => α y • π (k y) u) ν) (hT : ∀ u, T u = ∫ y, α y • π (k y) u ∂ν) : IsWeakLimitOfCombinations π T := by
  intro v v' u u' h
  rw [hT, hT, ← integral_inner (hi v), ← integral_inner (hi v')]
  simp only [inner_smul_right, h]
theorem IsWeakLimitOfCombinations.comp {S T : H →L[ℂ] H} (c : Ctx π U j) (hS : IsWeakLimitOfCombinations π S) (hT : IsWeakLimitOfCombinations π T) : IsWeakLimitOfCombinations π (S.comp T) := by
  intro v v' u u' h
  refine hS _ _ _ _ fun g => ?_
  rw [c.adj, c.adj]
  refine hT _ _ _ _ fun g' => ?_
  rw [← c.adj, ← c.adj, ← π_mul c, ← π_mul c, h]
end EisensteinContinuation.M
end
end
section
open Filter Topology Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.M
variable {W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
def RotationGenerator (w : W) (i k : ι) : RealMatrixProduct W ι := ElementaryMatrixAtPlace w i k - ElementaryMatrixAtPlace w k i
def rot (w : W) (i k : ι) (t : ℝ) : RealMatrixProduct W ι :=
  one W ι + Real.sin t • RotationGenerator w i k + (1 - Real.cos t) • mul (RotationGenerator w i k) (RotationGenerator w i k)
theorem of_mul (a b : RealMatrixProduct W ι) (w : W) : of (mul a b w) = of (a w) * of (b w) := by
  ext i k; simp [mul, Matrix.mul_apply]
theorem of_one (w : W) : of (one W ι w) = (1 : Matrix ι ι ℝ) := by ext i k; simp [one, Matrix.one_apply]
theorem Y_props (w : W) (i k : ι) (w' : W) : (of (RotationGenerator w i k w'))ᵀ = -of (RotationGenerator w i k w') ∧
    of (RotationGenerator w i k w') * of (RotationGenerator w i k w') * of (RotationGenerator w i k w') = -of (RotationGenerator w i k w') := by
  by_cases h : w' = w
  · have e : of (RotationGenerator w i k w') = single i k (1 : ℝ) - single k i 1 := by
      ext a b; simp [RotationGenerator, ElementaryMatrixAtPlace, h, single, eq_comm]
    rw [e]
    refine ⟨by simp [transpose_single], ?_⟩
    by_cases hik : i = k
    · simp [hik]
    · have h2 : k ≠ i := fun e => hik e.symm
      simp [mul_sub, sub_mul, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hik,
        single_mul_single_of_ne _ _ _ _ h2]
      abel
  · have e : of (RotationGenerator w i k w') = (0 : Matrix ι ι ℝ) := by ext a b; simp [RotationGenerator, ElementaryMatrixAtPlace, h]
    simp [e]
theorem rot_orth (w : W) (i k : ι) (t : ℝ) (w' : W) : of (rot w i k t w') * (of (rot w i k t w'))ᵀ = 1 := by
  obtain ⟨h1, h2⟩ := Y_props w i k w'
  have e : of (rot w i k t w') = 1 + Real.sin t • of (RotationGenerator w i k w') +
      (1 - Real.cos t) • (of (RotationGenerator w i k w') * of (RotationGenerator w i k w')) := by
    rw [← of_mul, ← of_one w']; rfl
  rw [e]
  generalize of (RotationGenerator w i k w') = Y at h1 h2
  have h3 : Y * (Y * Y) = -Y := by rw [← Matrix.mul_assoc, h2]
  have h4 : Y * Y * (Y * Y) = -(Y * Y) := by rw [← Matrix.mul_assoc, h2, Matrix.neg_mul]
  simp only [transpose_add, transpose_smul, transpose_mul, transpose_one, h1, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h2, h3, h4, smul_neg, smul_smul,
    smul_add]
  have := Real.sin_sq_add_cos_sq t
  have e2 : (1 - Real.cos t) * (1 - Real.cos t) = 2 * (1 - Real.cos t) - Real.sin t * Real.sin t := by
    nlinarith
  rw [e2]; module
theorem rot_zero (w : W) (i k : ι) : rot w i k 0 = one W ι := by simp [rot]
theorem rot_deriv (w : W) (i k : ι) : HasDerivAt (rot w i k) (RotationGenerator w i k) 0 := by
  have := (((Real.hasDerivAt_sin 0).smul_const (RotationGenerator w i k)).const_add (one W ι)).add
    (((Real.hasDerivAt_cos 0).const_sub 1).smul_const (mul (RotationGenerator w i k) (RotationGenerator w i k)))
  exact this.congr_deriv (by simp)
variable {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : G →* (H →L[ℂ] H)} {U : Set (RealMatrixProduct W ι)} {j : RealMatrixProduct W ι → G} {v : H}
theorem hasDerivAt_rotation_action (c : Ctx π U j) (h : IsTwiceDifferentiableVector π j v) (w i k) :
    HasDerivAt (fun t => π (j (rot w i k t)) v - v) (dv π j (ElementaryMatrixAtPlace w i k - ElementaryMatrixAtPlace w k i) v) 0 := by
  have h1 : HasFDerivAt (fun a => π (j a) v) (fderiv ℝ (fun a => π (j a) v) (one W ι)) (rot w i k 0) := by
    rw [rot_zero]; exact h.dd.hasFDerivAt
  exact (h1.comp_hasDerivAt 0 (rot_deriv w i k)).sub_const v
theorem rot_lip (c : Ctx π U j) (h : IsTwiceDifferentiableVector π j v) (w i k) :
    ∃ C, ∀ᶠ t in 𝓝 (0 : ℝ), ‖π (j (rot w i k t)) v - v‖ ≤ C * |t| := by
  obtain ⟨C, hC⟩ := (hasDerivAt_rotation_action c h w i k).isBigO_sub.bound
  refine ⟨C, hC.mono fun t ht => ?_⟩
  simpa [rot_zero, c.j_one] using ht
theorem norm_derivVector_rotation_le (c : Ctx π U j) (h : IsTwiceDifferentiableVector π j v) (w i k) {C : ℝ}
    (hC : ∀ᶠ t in 𝓝 (0 : ℝ), ‖π (j (rot w i k t)) v - v‖ ≤ C * |t|) : ‖dv π j (ElementaryMatrixAtPlace w i k - ElementaryMatrixAtPlace w k i) v‖ ≤ C := by
  have t := (hasDerivAt_rotation_action c h w i k).tendsto_slope.norm
  refine le_of_tendsto t ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hC, self_mem_nhdsWithin] with s hs h0
  have h0' : 0 < |s| := abs_pos.2 h0
  rw [slope_def_module, norm_smul, rot_zero, c.j_one, map_one]
  simp only [one_apply_eq_self, sub_self, sub_zero, norm_inv, Real.norm_eq_abs]
  rw [inv_mul_le_iff₀ h0', mul_comm]; exact hs
end EisensteinContinuation.M
end
end
section
open Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.M
variable {W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
  {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : G →* (H →L[ℂ] H)} {U : Set (RealMatrixProduct W ι)} {j : RealMatrixProduct W ι → G}
def SmS (π : G →* (H →L[ℂ] H)) (j : RealMatrixProduct W ι → G) : Submodule ℂ H where
  carrier := {v | IsTwiceDifferentiableVector π j v}
  zero_mem' := by simp only [Set.mem_ofPred_eq, IsTwiceDifferentiableVector, map_zero]; exact contDiffAt_const
  add_mem' := fun a b => by simp only [Set.mem_ofPred_eq, IsTwiceDifferentiableVector, map_add] at a b ⊢; exact a.add b
  smul_mem' := fun t _ a => by simp only [Set.mem_ofPred_eq, IsTwiceDifferentiableVector, map_smul] at a ⊢; exact a.const_smul t
def Om (π : G →* (H →L[ℂ] H)) (j : RealMatrixProduct W ι → G) (v : H) : H :=
  ∑ w, ∑ i, ∑ k, dv π j (ElementaryMatrixAtPlace w i k) (dv π j (ElementaryMatrixAtPlace w k i) v)
def CasimirForm (π : G →* (H →L[ℂ] H)) (j : RealMatrixProduct W ι → G) (u v : H) : ℂ :=
  ∑ w, ∑ i, ∑ k, inner ℂ (dv π j (ElementaryMatrixAtPlace w i k) u) (dv π j (ElementaryMatrixAtPlace w k i) v)
variable (c : Ctx π U j)
include c
theorem Ctx.inner_casimirAction_right {u v} (hu : IsTwiceDifferentiableVector π j u) (hv : IsTwiceDifferentiableVector π j v) : inner ℂ u (Om π j v) = -CasimirForm π j u v := by
  simp only [Om, CasimirForm, inner_sum, c.skew hu.dd (c.isDifferentiableVector_derivVector hv _), Finset.sum_neg_distrib]
theorem Ctx.inner_casimirAction_left {u v} (hu : IsTwiceDifferentiableVector π j u) (hv : IsTwiceDifferentiableVector π j v) : inner ℂ (Om π j u) v = -CasimirForm π j u v := by
  rw [← inner_conj_symm, c.inner_casimirAction_right hv hu, map_neg, CasimirForm, CasimirForm]
  simp only [map_sum, inner_conj_symm]
  exact congrArg _ (Finset.sum_congr rfl fun w _ => Finset.sum_comm)
theorem Ctx.smoothVector_action (g) {v} (h : IsTwiceDifferentiableVector π j v) : IsTwiceDifferentiableVector π j (π g v) := ((c.act g).choose_spec.choose_spec.2 v).1 h
theorem Ctx.B_inv (g) {u v} (hu : IsTwiceDifferentiableVector π j u) (hv : IsTwiceDifferentiableVector π j v) : CasimirForm π j (π g u) (π g v) = CasimirForm π j u v := by
  obtain ⟨p, p', e, h⟩ := c.act g
  simp only [CasimirForm, (h u).2 hu.dd, (h v).2 hv.dd, c.inner_map]
  exact trace_inv (LinearMap.mk₂ ℝ (fun X Y => inner ℂ (dv π j X u) (dv π j Y v))
    (fun _ _ _ => by simp only [dv, map_add, inner_add_left])
    (fun t _ _ => by simp only [dv, map_smul, ← Complex.coe_smul, inner_smul_left]; simp)
    (fun _ _ _ => by simp only [dv, map_add, inner_add_right])
    (fun t _ _ => by simp only [dv, map_smul, ← Complex.coe_smul, inner_smul_right]; simp)) e
theorem Ctx.inner_casimirAction_action (g) {u v} (hu : IsTwiceDifferentiableVector π j u) (hv : IsTwiceDifferentiableVector π j v) :
    inner ℂ (Om π j u) (π g v) = inner ℂ u (π g (Om π j v)) := by
  rw [c.inner_casimirAction_left hu (c.smoothVector_action g hv), c.adj g u, c.inner_casimirAction_right (c.smoothVector_action _ hu) hv, ← c.B_inv g (c.smoothVector_action _ hu) hv,
    ← π_mul c, mul_inv_cancel, map_one]; rfl
theorem Ctx.dense {v₀} (h0 : v₀ ≠ 0) (h : IsTwiceDifferentiableVector π j v₀) {x : H} (hx : ∀ u, IsTwiceDifferentiableVector π j u → inner ℂ u x = 0) : x = 0 := by
  rcases c.irr (SmS π j)ᗮ (Submodule.isClosed_orthogonal _) (fun g y hy u hu => by
    rw [c.adj]; exact hy _ (c.smoothVector_action _ hu)) with e | e
  · exact (Submodule.mem_bot ℂ).1 (e ▸ (hx : x ∈ (SmS π j)ᗮ))
  · exact absurd (inner_self_eq_zero.1 ((e ▸ Submodule.mem_top : v₀ ∈ (SmS π j)ᗮ) v₀ h)) h0
theorem Ctx.scalar {T : H →L[ℂ] H} (hT : IsWeakLimitOfCombinations π T)
    (fd : ∀ V : Submodule ℂ H, (∀ v ∈ V, T v = v) → FiniteDimensional ℂ V) {v₀} (h0 : v₀ ≠ 0) (h1 : T v₀ = v₀)
    (hs : ∀ v, T v = v → IsTwiceDifferentiableVector π j v) : ∃ lam : ℂ, ∀ v, IsTwiceDifferentiableVector π j v → CasimirForm π j v v = -lam * inner ℂ v v := by
  have dn := fun x => c.dense (x := x) h0 (hs _ h1)
  let V : Submodule ℂ H := LinearMap.ker (T.toLinearMap - LinearMap.id)
  have mV : ∀ v, v ∈ V ↔ T v = v := fun v => by simp [V, sub_eq_zero]
  have := fd V fun v hv => (mV v).1 hv
  have : Nontrivial V := ⟨⟨⟨v₀, (mV _).2 h1⟩, 0, fun e => h0 (congrArg Subtype.val e)⟩⟩
  have sV : ∀ v : V, IsTwiceDifferentiableVector π j v.1 := fun v => hs _ ((mV _).1 v.2)
  let L : Module.End ℂ V :=
    { toFun := fun v => ⟨Om π j v.1, (mV _).2 (sub_eq_zero.1 (dn _ fun u hu => by
        rw [inner_sub_right, ← hT _ _ _ _ fun g => c.inner_casimirAction_action g hu (sV v), (mV _).1 v.2, c.inner_casimirAction_left hu (sV v),
          c.inner_casimirAction_right hu (sV v), sub_self]))⟩
      map_add' := fun a b => Subtype.ext (sub_eq_zero.1 (dn _ fun u hu => by
        simp only [Submodule.coe_add, inner_sub_right, inner_add_right]
        rw [c.inner_casimirAction_right hu (sV a), c.inner_casimirAction_right hu (sV b), ← c.inner_casimirAction_left hu (sV a), ← c.inner_casimirAction_left hu (sV b), ← inner_add_right]
        exact sub_eq_zero.2 ((c.inner_casimirAction_right hu (sV (a + b))).trans (c.inner_casimirAction_left hu (sV (a + b))).symm)))
      map_smul' := fun t a => Subtype.ext (sub_eq_zero.1 (dn _ fun u hu => by
        simp only [Submodule.coe_smul, inner_sub_right, inner_smul_right, RingHom.id_apply]
        rw [c.inner_casimirAction_right hu (sV a), ← c.inner_casimirAction_left hu (sV a), ← inner_smul_right]
        exact sub_eq_zero.2 ((c.inner_casimirAction_right hu (sV (t • a))).trans (c.inner_casimirAction_left hu (sV (t • a))).symm))) }
  obtain ⟨lam, hl⟩ := L.exists_eigenvalue
  obtain ⟨x, hx⟩ := hl.exists_hasEigenvector
  have ex : Om π j x.1 = lam • x.1 := congrArg Subtype.val hx.apply_eq_smul
  let Z : Submodule ℂ H :=
    { carrier := {y | ∀ u, IsTwiceDifferentiableVector π j u → inner ℂ (Om π j u) y = lam * inner ℂ u y}
      zero_mem' := fun u _ => by simp
      add_mem' := fun a b u hu => by rw [inner_add_right, inner_add_right, a u hu, b u hu, mul_add]
      smul_mem' := fun t y a u hu => by rw [inner_smul_right, inner_smul_right, a u hu, mul_left_comm] }
  have cZ : IsClosed (Z : Set H) := by
    simp only [Z, Submodule.coe_set_mk, AddSubmonoid.coe_set_mk, AddSubsemigroup.coe_set_mk, Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  rcases c.irr Z cZ (fun g y hy u hu => by
    have : π g⁻¹ (Om π j u) = Om π j (π g⁻¹ u) := sub_eq_zero.1 (dn _ fun t ht => by
      rw [inner_sub_right, ← c.inner_casimirAction_action _ ht hu, c.inner_casimirAction_left ht (c.smoothVector_action _ hu), c.inner_casimirAction_right ht (c.smoothVector_action _ hu), sub_self])
    rw [c.adj, c.adj, this, hy _ (c.smoothVector_action _ hu)]) with e | e
  · have : x.1 ∈ Z := fun u hu => by rw [c.inner_casimirAction_left hu (sV x), ← c.inner_casimirAction_right hu (sV x), ex, inner_smul_right]
    rw [e] at this
    exact absurd (Subtype.ext ((Submodule.mem_bot ℂ).1 this)) hx.2
  · refine ⟨lam, fun v hv => ?_⟩
    have := (e ▸ Submodule.mem_top : v ∈ Z) v hv
    rw [c.inner_casimirAction_left hv hv] at this
    linear_combination -this
omit c in
theorem le_of_sq_le_sq' {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2
omit c in
theorem stLip : StLip := by
  intro W ι G H _ _ _ _ _ _ _ _ π U j c T hT fd ⟨v₀, h0, h1⟩ hs c₀
  obtain ⟨lam, hl⟩ := c.scalar hT fd h0 h1 hs
  set N : ℝ := Fintype.card W * (Fintype.card ι * Fintype.card ι) with hN
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  set K := Real.sqrt (N * c₀ ^ 2 + 2 * ‖lam‖)
  obtain ⟨δ₀, d0, hδ⟩ := Metric.isOpen_iff.1 c.op _ c.one_mem
  have o1 : ‖one W ι‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
      unfold one; split_ifs <;> simp
  refine ⟨N * K * (n * 2), min δ₀ (1 / (2 * (n + 1))), by positivity, fun v hv hc a ha => ?_⟩
  have b1 : ∀ w i k, ‖dv π j (ElementaryMatrixAtPlace w i k) v‖ ≤ K * ‖v‖ := fun w i k => by
    set d : W → ι → ι → H := fun w i k => dv π j (ElementaryMatrixAtPlace w i k) v with hd
    have e1 : ∀ w i k, ‖d w i k‖ ^ 2 + ‖d w k i‖ ^ 2 ≤ c₀ ^ 2 * ‖v‖ ^ 2 + 2 * (inner ℂ (d w i k) (d w k i)).re :=
      fun w i k => by
        have h1 := norm_sub_sq (𝕜 := ℂ) (d w i k) (d w k i)
        have h2 := hc w i k
        rw [dv, map_sub] at h2
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        rw [mul_pow] at h3
        change ‖d w i k - d w k i‖ ^ 2 ≤ _ at h3
        simp only [RCLike.re_to_complex] at h1
        linarith
    have e2 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e1 w i k
    have e3 : ∑ w, ∑ i, ∑ k, (inner ℂ (d w i k) (d w k i)).re ≤ ‖lam‖ * ‖v‖ ^ 2 := by
      have := (Complex.re_le_norm _).trans_eq (congrArg norm (hl v hv))
      rw [norm_mul, norm_neg, inner_self_eq_norm_sq_to_K, norm_pow, CasimirForm] at this
      simpa using this
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e2
    have p : ∀ w i k, 0 ≤ ‖d w i k‖ ^ 2 := fun _ _ _ => sq_nonneg _
    have e4 : ‖d w i k‖ ^ 2 ≤ ∑ w, ∑ i, ∑ k, ‖d w i k‖ ^ 2 :=
      (Finset.single_le_sum (fun k _ => p w i k) (Finset.mem_univ k)).trans
        ((Finset.single_le_sum (f := fun i => ∑ k, ‖d w i k‖ ^ 2)
          (fun i _ => Finset.sum_nonneg fun k _ => p w i k) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun w => ∑ i, ∑ k, ‖d w i k‖ ^ 2)
          (fun w _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => p w i k) (Finset.mem_univ w)))
    have e5 : 0 ≤ ∑ w, ∑ i, ∑ k, ‖d w k i‖ ^ 2 :=
      Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => p w k i
    refine le_of_sq_le_sq' ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), hN]
    nlinarith
  have b2 : ∀ X, ‖dv π j X v‖ ≤ N * K * ‖X‖ * ‖v‖ := fun X => by
    have e : ∀ w i k, ‖X w i k‖ ≤ ‖X‖ := fun w i k =>
      (norm_le_pi_norm _ k).trans ((norm_le_pi_norm _ i).trans (norm_le_pi_norm X w))
    conv_lhs => rw [dv, expand X]
    simp only [map_sum, map_smul]
    refine (norm_sum_le_of_le _ fun w _ => norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun k _ =>
      (norm_smul_le _ _).trans (mul_le_mul (e w i k) (b1 w i k) (norm_nonneg _) (norm_nonneg _))).trans
      (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]; ring
  have key : ∀ b ∈ Metric.ball (one W ι) (min δ₀ (1 / (2 * (n + 1)))), ∃ D, HasFDerivAt (fun b => π (j b) v) D b ∧
      ‖D‖ ≤ N * K * (n * 2) * ‖v‖ := fun b hb => by
    have hb' := mem_ball_iff_norm.1 hb
    have bU := hδ (mem_ball_iff_norm.2 (hb'.trans_le (min_le_left _ _)))
    obtain ⟨b', h', e, e'⟩ := c.inv b bU
    have nb : ‖b'‖ ≤ 2 := by
      have q : b' = one W ι - mul b' (b - one W ι) := by
        rw [← mulL_apply, map_sub, mulL_apply, mulL_apply, e', mul_one']; abel
      have q1 := norm_mul_le' b' (b - one W ι)
      have q2 : ‖b'‖ ≤ ‖one W ι‖ + ‖mul b' (b - one W ι)‖ := by
        conv_lhs => rw [q]
        exact norm_sub_le _ _
      have q3 := hb'.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at q3
      have q4 : n * ‖b - one W ι‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (b - one W ι)]
      nlinarith [norm_nonneg b']
    refine ⟨_, c.fd_at hv.dd bU h' e e', ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y => ?_⟩
    show ‖π (j b) (dv π j (mul b' Y) v)‖ ≤ _
    rw [c.iso]
    refine (b2 _).trans ?_
    have := (norm_mul_le' b' Y).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right nb (norm_nonneg Y)) n0)
    calc _ ≤ N * K * (n * (2 * ‖Y‖)) * ‖v‖ := by gcongr
      _ = _ := by ring
  have := (convex_ball (one W ι) _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun b hb => (key b hb).choose_spec.1.differentiableAt)
    (fun b hb => (key b hb).choose_spec.1.fderiv ▸ (key b hb).choose_spec.2)
    (Metric.mem_ball_self (by positivity)) (mem_ball_iff_norm.2 ha)
  rw [c.j_one, map_one] at this
  exact this.trans (le_of_eq (by ring))
end EisensteinContinuation.M
end
end
