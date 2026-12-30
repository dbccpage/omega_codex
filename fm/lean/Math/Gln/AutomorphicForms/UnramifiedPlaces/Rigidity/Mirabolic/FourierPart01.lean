import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Spectrum.HilbertBoundedKernels

open Filter Topology MeasureTheory Matrix
open scoped Classical ContDiff FourierTransform RealInnerProductSpace

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Four
open PeterssonSpectrum (ent)

theorem convex {a : ℕ → ℝ} {C K : ℝ} (h0 : ∀ k, 0 ≤ a k) (h : ∀ k, a (k + 1) ^ 2 ≤ a (k + 2) * a k) (hK : 0 ≤ K)
    (hb : ∀ k, a k ≤ C * K ^ k) : a 1 ≤ K * a 0 := by
  by_contra hc
  push Not at hc
  have p1 : 0 < a 1 := (mul_nonneg hK (h0 0)).trans_lt hc
  have p0 : 0 < a 0 := by
    refine (h0 0).lt_of_ne fun e => ?_
    have := h 0
    rw [← e, mul_zero, zero_add] at this
    nlinarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = a 1 / a 0 := ⟨_, rfl⟩
  have lt : K < ρ := hρ ▸ (lt_div_iff₀ p0).2 hc
  have ρ0 : 0 < ρ := hK.trans_lt lt
  have key : ∀ k, a 0 * ρ ^ k ≤ a k ∧ ρ * a k ≤ a (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨by simp, by rw [hρ, div_mul_cancel₀ _ p0.ne']⟩
    | succ k ih =>
      have pk : 0 < a k := (mul_pos p0 (pow_pos ρ0 k)).trans_le ih.1
      refine ⟨?_, le_of_mul_le_mul_right ?_ pk⟩
      · rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left ih.1 ρ0.le, ih.2]
      · nlinarith [h k, mul_le_mul_of_nonneg_right ih.2 (h0 (k + 1))]
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hK ρ0.le) ((div_lt_one ρ0).2 lt)).const_mul C
  have := ge_of_tendsto' (b := a 0) t fun k => by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos ρ0 k)]
    exact (key k).1.trans (hb k)
  linarith

section four
variable {W X : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace X] (ν : Measure X) [SFinite ν]

theorem exists_one {K U : Set W} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ φ : W → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧ ∀ x ∈ K, φ x = 1 := by
  obtain ⟨L, hL, h1, h2⟩ := exists_compact_between hK hU h
  obtain ⟨f, hf, -, hs, he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hK.isClosed h1
  have hsub : tsupport (fun x => (f x : ℂ)) ⊆ L := closure_minimal (fun x hx => interior_subset (hs ▸ by simpa using hx)) hL.isClosed
  exact ⟨fun x => f x, Complex.ofRealCLM.contDiff.comp hf, hL.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans h2,
    fun x hx => by simp [(he x).1 hx]⟩

theorem dual (L : W →L[ℝ] W →L[ℝ] ℝ) (hL : ∀ w, ∃ v, ‖v‖ ≤ ‖w‖ ∧ ‖w‖ ^ 2 ≤ L v w) (ℓ : W →L[ℝ] ℝ) :
    ∃ w, ‖w‖ ≤ ‖ℓ‖ ∧ ∀ u, ℓ u = L u w := by
  have le (w) : ‖w‖ ≤ ‖L.flip w‖ := by
    obtain ⟨v, a, b⟩ := hL w
    have c : L v w ≤ ‖L.flip w‖ * ‖w‖ := (Real.le_norm_self _).trans ((L.flip w).le_opNorm_of_le a)
    rcases (norm_nonneg w).eq_or_lt with z | z
    · exact z ▸ norm_nonneg _
    · exact le_of_mul_le_mul_right (by nlinarith) z
  have inj : Function.Injective L.flip.toLinearMap := (injective_iff_map_eq_zero _).2 fun w e => by
    have := le w
    rw [show L.flip w = 0 from e, norm_zero] at this
    exact norm_le_zero_iff.1 this
  obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq.symm.trans (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := W) (F' := ℝ)).finrank_eq)).1 inj ℓ
  exact ⟨w, le w, fun _ => rfl⟩

def Waves (N : ℕ) (ρ : X → W) (κ : X → ℂ) (M : ℝ) : Prop := StronglyMeasurable ρ ∧ Integrable κ ν ∧
  ∀ ℓ : W →L[ℝ] ℝ, ‖∫ x, (𝐞 (ℓ (ρ x)) : ℂ) * κ x ∂ν‖ ≤ M * (1 + ‖ℓ‖) ^ N

theorem expand {Ψ : W → ℂ} (h1 : ContDiff ℝ ∞ Ψ) (h2 : HasCompactSupport Ψ) (N : ℕ) :
    ∃ C : ℝ, ∀ ρ κ M, Waves ν N ρ κ M → ‖∫ x, Ψ (ρ x) * κ x ∂ν‖ ≤ C * M := by
  let e := toEuclidean (E := W)
  let S := (h2.comp_homeomorph e.symm.toHomeomorph).toSchwartzMap (h1.comp e.symm.contDiff)
  obtain ⟨H, hH⟩ : ∃ H : SchwartzMap (EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) ℂ, ∀ w, Ψ w = ∫ ξ, H ξ * (𝐞 ⟪ξ, e w⟫ : ℂ) := by
    refine ⟨𝓕 S, fun w => ?_⟩
    have := congrFun (S.continuous.fourierInv_fourier_eq S.integrable (𝓕 S).integrable) (e w)
    rw [Real.fourierInv_eq] at this
    refine Eq.trans (show Ψ w = Ψ (e.symm (e w)) by rw [e.symm_apply_apply]) (this.symm.trans ?_)
    congr 1; funext ξ
    rw [Circle.smul_def, smul_eq_mul, mul_comm]; rfl
  have hi := (H.integrable.norm.add ((H.integrable_pow_mul volume N).const_mul (‖e.toContinuousLinearMap‖ ^ N))).const_mul (2 ^ (N - 1))
  refine ⟨∫ ξ, 2 ^ (N - 1) * (‖H ξ‖ + ‖e.toContinuousLinearMap‖ ^ N * (‖ξ‖ ^ N * ‖H ξ‖)), fun ρ κ M ⟨a, b, c⟩ => ?_⟩
  have M0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (c 0)
  simp only [hH]
  have m : Measurable fun x => e (ρ x) := (e.continuous.comp_stronglyMeasurable a).measurable
  rw [PeterssonSpectrum.swap H.integrable b (fun ξ x => (𝐞 ⟪ξ, e (ρ x)⟫ : ℂ))
    ((continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp (measurable_fst.inner (m.comp measurable_snd))) (C := 1)
    (fun _ _ => (Circle.norm_coe _).le), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.mul_const M) (.of_forall fun ξ => ?_)
  have d := c ((innerSL ℝ ξ).comp e.toContinuousLinearMap)
  have f : ‖(innerSL ℝ ξ).comp e.toContinuousLinearMap‖ ≤ ‖ξ‖ * ‖e.toContinuousLinearMap‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by rw [innerSL_apply_norm])
  have g := add_pow_le zero_le_one (mul_nonneg (norm_nonneg ξ) (norm_nonneg e.toContinuousLinearMap)) N
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (le_trans d (mul_le_mul_of_nonneg_left (le_trans ?_ g) M0)) (norm_nonneg _)).trans_eq ?_
  · gcongr
  · ring

omit [FiniteDimensional ℝ W] [SFinite ν] in
theorem step {Ψ : W → ℂ} (h1 : ContDiff ℝ ∞ Ψ) (h2 : HasCompactSupport Ψ) (v : W) {ρ : X → W} {κ : X → ℂ} (a : StronglyMeasurable ρ)
    (b : Integrable κ ν) {c Λ : ℂ} (h : ∀ᶠ t : ℝ in 𝓝 0, ∫ x, Ψ (ρ x + t • v) * κ x ∂ν = Complex.exp (c * t) * Λ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∫ x, fderiv ℝ Ψ (ρ x + t • v) v * κ x ∂ν = Complex.exp (c * t) * (c * Λ) := by
  have c1 : Continuous fun w => fderiv ℝ Ψ w v := (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := h1.continuous.bounded_above_of_compact_support h2
  obtain ⟨D, hD⟩ := c1.bounded_above_of_compact_support (h2.fderiv_apply ℝ v)
  have m {f : W → ℂ} (hf : Continuous f) (t : ℝ) : AEStronglyMeasurable (fun x => f (ρ x + t • v)) ν :=
    (hf.comp_stronglyMeasurable (a.add_const _)).aestronglyMeasurable
  filter_upwards [h.eventually_nhds] with t ht
  have d1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := fun (t : ℝ) x => Ψ (ρ x + t • v) * κ x)
    (F' := fun (t : ℝ) x => fderiv ℝ Ψ (ρ x + t • v) v * κ x) (x₀ := t) (bound := fun x => D * ‖κ x‖) univ_mem
    (.of_forall fun t => (m h1.continuous t).mul b.1) (b.bdd_mul (m h1.continuous t) (.of_forall fun x => hC _)) ((m c1 t).mul b.1)
    (.of_forall fun x t _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)) (b.norm.const_mul D)
    (.of_forall fun x t _ => by
      have : HasDerivAt (fun t : ℝ => ρ x + t • v) v t := by simpa using ((hasDerivAt_id t).smul_const v).const_add (ρ x)
      exact (((h1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t this).mul_const _)).2
  have d2 : HasDerivAt (fun t : ℝ => Complex.exp (c * t) * Λ) (Complex.exp (c * t) * (c * Λ)) t := by
    have := ((((hasDerivAt_id (t : ℂ)).const_mul c).cexp).mul_const Λ).comp_ofReal
    simpa [mul_assoc] using this
  exact d1.unique (d2.congr_of_eventuallyEq ht)

theorem decay {Ψ : W → ℂ} (h1 : ContDiff ℝ ∞ Ψ) (h2 : HasCompactSupport Ψ) (v : W) (N : ℕ) : ∃ C : ℝ, ∀ ρ κ M (c Λ : ℂ), Waves ν N ρ κ M →
    (∀ᶠ t : ℝ in 𝓝 0, ∫ x, Ψ (ρ x + t • v) * κ x ∂ν = Complex.exp (c * t) * Λ) → (1 + ‖c‖) ^ 2 * ‖Λ‖ ≤ C * M := by
  have s {f : W → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun w => fderiv ℝ f w v :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  obtain ⟨C, hC⟩ := expand ν h1 h2 N
  obtain ⟨D, hD⟩ := expand ν (s (s h1)) ((h2.fderiv_apply ℝ v).fderiv_apply ℝ v) N
  refine ⟨2 * (C + D), fun ρ κ M c Λ w h => ?_⟩
  have e0 := h.self_of_nhds
  have e2 := (step ν (s h1) (h2.fderiv_apply ℝ v) v w.1 w.2.1 (step ν h1 h2 v w.1 w.2.1 h)).self_of_nhds
  simp only [zero_smul, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at e0 e2
  have a := hC ρ κ M w
  have b := hD ρ κ M w
  rw [e0] at a
  rw [e2, norm_mul, norm_mul] at b
  nlinarith [mul_nonneg (sq_nonneg (1 - ‖c‖)) (norm_nonneg Λ)]
end four

section grp
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [SigmaFinite μ] {m : ℕ}

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
theorem split {f : (Fin (m + 1) → G) → ℂ} (h : Integrable f (.pi fun _ => μ)) :
    Integrable (fun p : G × (Fin m → G) => f (Fin.cons p.1 p.2)) (μ.prod (.pi fun _ => μ)) ∧
      ∫ x, f x ∂(.pi fun _ => μ) = ∫ p : G × (Fin m → G), f (Fin.cons p.1 p.2) ∂(μ.prod (.pi fun _ => μ)) := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm
  have e : ∀ p : G × (Fin m → G), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => G) 0).symm p = Fin.cons p.1 p.2 :=
    fun p => Fin.insertNth_zero' p.1 p.2
  simp only [← e]
  exact ⟨mp.integrable_comp_of_integrable h, (mp.integral_comp' f).symm⟩

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem prod_cont : Continuous fun x : Fin m → G => (List.ofFn x).prod := by
  simp only [List.ofFn_eq_map]
  exact continuous_list_prod (List.finRange m) fun i _ => continuous_apply i

theorem prod_int {k : Fin m → G → ℂ} (hk : ∀ i, Integrable (k i) μ) {F : G → ℂ} (hF : Continuous F) {D : ℝ} (hD : ∀ g, ‖F g‖ ≤ D) :
    Integrable (fun x : Fin m → G => (∏ i, k i (x i)) * F (List.ofFn x).prod) (.pi fun _ => μ) :=
  (Integrable.fintype_prod hk).mul_bdd (hF.comp prod_cont).aestronglyMeasurable (.of_forall fun _ => hD _)

theorem fold {Y : Type} {k : Y → G → ℂ} (hk : ∀ y, Integrable (k y) μ) (j : G →* G) (hj : Continuous j) {F : G → ℂ} (hF : Continuous F) {D : ℝ}
    (hD : ∀ g, ‖F g‖ ≤ D) : ∀ (m : ℕ) (ξ : Fin m → Y) (g : G), (List.ofFn ξ).foldr (fun y (f : G → ℂ) g => ∫ x, k y x * f (g * j x) ∂μ) F g =
      ∫ x : Fin m → G, (∏ i, k (ξ i) (x i)) * F (g * j (List.ofFn x).prod) ∂(.pi fun _ => μ)
  | 0, ξ, g => by simp [measureReal_def]
  | m + 1, ξ, g => by
    obtain ⟨a, b⟩ := split (prod_int (fun i => hk (ξ i)) (F := fun x => F (g * j x)) (hF.comp (hj.const_mul g)) fun _ => hD _)
    rw [b, integral_prod _ a, List.ofFn_succ, List.foldr_cons]
    simp only [fold hk j hj hF hD m, ← integral_const_mul, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ,
      map_mul, mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
theorem push {a b : G → ℂ} (ha : ∀ y, ∫ x, a (x * y) ∂μ = ∫ x, a x ∂μ)
    (h : Integrable (fun x : Fin (m + 1) → G => (∏ i : Fin m, b (x i.succ)) * a (List.ofFn x).prod) (.pi fun _ => μ)) :
    ∫ x : Fin (m + 1) → G, (∏ i : Fin m, b (x i.succ)) * a (List.ofFn x).prod ∂(.pi fun _ => μ) = (∫ x, b x ∂μ) ^ m * ∫ x, a x ∂μ := by
  obtain ⟨c, d⟩ := split h
  rw [d, integral_prod_symm _ c]
  simp only [List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ, integral_const_mul, ha, integral_mul_const,
    integral_fintype_prod_eq_pow, Fintype.card_fin]

variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {n : ℕ}

def Bp (φ : (Fin n × Fin n → A) → ℂ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ∀ x ∈ tsupport φ, IsUnit (of x.curry)

def pm (y : Fin m → Fin n × Fin n → A) : Matrix (Fin n) (Fin n) A := (List.ofFn fun i => of (y i).curry).prod

omit [FiniteDimensional ℝ A] in
theorem mirabolic_lemma3 : ∀ (m : ℕ) (a b : Fin n), ContDiff ℝ ∞ fun y : Fin m → Fin n × Fin n → A => pm y a b
  | 0, a, b => by simp only [pm, List.ofFn_zero]; exact contDiff_const
  | m + 1, a, b => by
    simp only [pm, List.ofFn_succ, List.prod_cons, mul_apply]
    exact ContDiff.sum fun c _ => (contDiff_apply_apply ℝ A 0 (a, c)).mul
      ((mirabolic_lemma3 m c b).comp (contDiff_pi.2 fun i => contDiff_apply ℝ _ i.succ))

theorem exists_cut {B b : (Fin n × Fin n → A) → ℂ} (hB : Bp B) (hb : Bp b) (m : ℕ) : ∃ β, Bp β ∧ (∀ y, b y ≠ 0 → β y = 1) ∧
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ y : Fin (m + 1) → Fin n × Fin n → A, (∀ i : Fin m, b (y i.succ) ≠ 0) → B (Real.exp t • ent (pm y)) ≠ 0 → β (y 0) = 1 := by
  have := FiniteDimensional.complete ℝ A
  let f : (ℝ × (Fin n × Fin n → A)) × (Fin m → Fin n × Fin n → A) → Matrix (Fin n) (Fin n) A :=
    fun p => Real.exp (-p.1.1) • (of p.1.2.curry * (pm p.2)⁻¹)
  have un (y : Fin m → Fin n × Fin n → A) (h : ∀ i, y i ∈ tsupport b) : IsUnit (pm y) :=
    List.prod_isUnit (List.forall_mem_ofFn_iff.2 fun i => hb.2.2 _ (h i))
  have ce : Continuous (ent : Matrix (Fin n) (Fin n) A → _) := continuous_pi fun p => continuous_id.matrix_elem p.1 p.2
  have co : Continuous fun x : Fin n × Fin n → A => (of x.curry : Matrix _ _ _) :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
  have cp : Continuous (pm : (Fin m → Fin n × Fin n → A) → _) := continuous_pi fun i => continuous_pi fun j => (mirabolic_lemma3 m i j).continuous
  have hK : IsCompact ((fun p => ent (f p)) '' ((Set.Icc (-1 : ℝ) 1 ×ˢ tsupport B) ×ˢ Set.univ.pi fun _ => tsupport b)) := by
    refine ((isCompact_Icc.prod hB.2.1).prod (isCompact_univ_pi fun _ => hb.2.1)).image_of_continuousOn fun p hp => ?_
    have i : ContinuousAt (fun x : Matrix (Fin n) (Fin n) A => x⁻¹) (pm p.2) := continuousAt_matrix_inv _ (by
      obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det _).1 (un _ fun i => hp.2 i trivial)
      rw [← hu]
      exact NormedRing.inverse_continuousAt u)
    refine (ContinuousAt.comp (f := f) ce.continuousAt (ContinuousAt.smul (f := fun q : (ℝ × (Fin n × Fin n → A)) × (Fin m → Fin n × Fin n → A) => Real.exp (-q.1.1))
      ?_ (ContinuousAt.mul ?_ ?_))).continuousWithinAt
    · fun_prop
    · exact (co.comp continuous_fst.snd).continuousAt
    · exact ContinuousAt.comp (f := fun q : (ℝ × (Fin n × Fin n → A)) × (Fin m → Fin n × Fin n → A) => pm q.2) i (cp.comp continuous_snd).continuousAt
  obtain ⟨β, h1, h2, h3, h4⟩ := exists_one (hK.union hb.2.1) PeterssonSpectrum.units_open (by
    rintro _ (⟨p, hp, rfl⟩ | h)
    · show IsUnit (f p)
      simp only [f, Algebra.smul_def]
      exact ((IsUnit.mk0 _ (Real.exp_ne_zero _)).map _).mul ((hB.2.2 _ hp.1.2).mul (isUnit_nonsing_inv_iff.2 (un _ fun i => hp.2 i trivial)))
    · exact hb.2.2 _ h)
  refine ⟨β, ⟨h1, h2, h3⟩, fun y hy => h4 _ (.inr (subset_tsupport _ hy)), fun t ht y hy h => h4 _ (.inl
    ⟨((t, _), fun i => y i.succ), ⟨⟨ht, subset_tsupport _ h⟩, fun i _ => subset_tsupport _ (hy i)⟩, ?_⟩)⟩
  show ent (Real.exp (-t) • ((Real.exp t • pm y) * (pm fun i => y i.succ)⁻¹)) = y 0
  have e : pm y = of (y 0).curry * pm fun i => y i.succ := by simp only [pm, List.ofFn_succ, List.prod_cons]
  rw [e, smul_mul_assoc, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
    mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (un _ fun i => subset_tsupport _ (hy i)))]
  rfl

variable (μ) in
structure Dat (j : G →* G) (P : G →* Matrix (Fin n) (Fin n) A) (z : ℝ → G) : Prop where
  cj : Continuous j
  cP : Continuous P
  jj : ∀ x, j (j x) = j x
  Pj : ∀ x, P (j x) = P x
  jz : ∀ t, j (z t) = z t
  Pz : ∀ t, P (z t) = Real.exp t • 1
  inv : ∀ (a : G → ℂ) y, ∫ x, a (x * j y) ∂μ = ∫ x, a x ∂μ

theorem separate {j : G →* G} {P : G →* Matrix (Fin n) (Fin n) A} {z : ℝ → G} (D : Dat μ j P z) {Y : Type} (w : Y → Fin n × Fin n → A)
    (L : (Fin n × Fin n → A) →L[ℝ] (Fin n × Fin n → A) →L[ℝ] ℝ) (hL : ∀ ℓ : (Fin n × Fin n → A) →L[ℝ] ℝ, ∃ ξ, ‖w ξ‖ ≤ ‖ℓ‖ ∧ ∀ u, ℓ u = L u (w ξ))
    {B b : (Fin n × Fin n → A) → ℂ} (hB : Bp B) (hb : Bp b) (b0 : ∫ x, b (ent (P x)) ∂μ ≠ 0) (m : ℕ) :
    ∃ β, Bp β ∧ ∀ (R : ℝ) (N : ℕ), ∃ C : ℝ, ∀ (w₀ : Fin n × Fin n → A) (q : G →* ℂ) (c : ℂ) (F : G → ℂ) (g : G) (M E : ℝ), ‖w₀‖ ≤ R →
      (∀ x, q (j x) = q x) → (∀ t, q (z t) = Complex.exp (c * t)) → Integrable (fun x => β (ent (P x)) * q x) μ →
      Continuous F → (∀ x, ‖F x‖ ≤ E) → (∀ x t, F (x * z t) = F x) →
      (∀ l : List Y, l.length = m + 1 → ‖l.foldr (fun ξ (f : G → ℂ) g =>
        ∫ x, β (ent (P x)) * (𝐞 (L (ent (P x)) (w ξ)) : ℂ) * q x * f (g * j x) ∂μ) F g‖ ≤ M * (l.map fun ξ => (1 + ‖w ξ‖) ^ N).prod) →
      (1 + ‖c‖) ^ 2 * ‖∫ x, B (ent (P x)) * (𝐞 (L (ent (P x)) w₀) : ℂ) * q x * F (g * j x) ∂μ‖ ≤ C * M := by
  obtain ⟨β, hβ, β1, β2⟩ := exists_cut hB hb m
  refine ⟨β, hβ, fun R N => ?_⟩
  obtain ⟨χ, χ1, χ2, -, χ3⟩ := exists_one ((isCompact_closedBall (0 : Fin n × Fin n → A) R).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    isOpen_univ (Set.subset_univ _)
  let u : ((Fin n × Fin n → A) × ℝ) × (Fin (m + 1) → Fin n × Fin n → A) → Fin n × Fin n → A := fun a => Real.exp a.1.2 • ent (pm a.2)
  let Ψ : ((Fin n × Fin n → A) × ℝ) × (Fin (m + 1) → Fin n × Fin n → A) → ℂ := fun a =>
    χ a.1 * (∏ i, β (a.2 i)) * ((∏ i : Fin m, b (a.2 i.succ)) * (B (u a) * (𝐞 (L (u a) a.1.1) : ℂ)))
  have su : ContDiff ℝ ∞ u := contDiff_fst.snd.exp.smul (contDiff_pi.2 fun p => (mirabolic_lemma3 _ p.1 p.2).comp contDiff_snd)
  have sa (i : Fin (m + 1)) : ContDiff ℝ ∞ fun a : ((Fin n × Fin n → A) × ℝ) × (Fin (m + 1) → Fin n × Fin n → A) => a.2 i :=
    (contDiff_apply ℝ _ i).comp contDiff_snd
  have Ψ1 : ContDiff ℝ ∞ Ψ := by
    refine ((χ1.comp contDiff_fst).mul (contDiff_prod fun i _ => hβ.1.comp (sa i))).mul
      ((contDiff_prod fun i _ => hb.1.comp (sa _)).mul ((hB.1.comp su).mul ?_))
    simp only [Real.fourierChar_apply]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ((L.contDiff.comp su).clm_apply contDiff_fst.fst))).mul contDiff_const).cexp
  have Ψ2 : HasCompactSupport Ψ := by
    refine .intro (IsCompact.prod χ2 (isCompact_univ_pi fun _ => hβ.2.1)) fun a ha => ?_
    by_contra h
    have h := left_ne_zero_of_mul h
    exact ha ⟨subset_tsupport _ (left_ne_zero_of_mul h), fun i _ =>
      subset_tsupport _ (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) i (Finset.mem_univ i))⟩
  obtain ⟨C, hC⟩ := decay (Measure.pi fun _ : Fin (m + 1) => μ) Ψ1 Ψ2 ((0, 1), 0) (N * (m + 1))
  have pos : 0 < ‖(∫ x, b (ent (P x)) ∂μ) ^ m‖ := norm_pos_iff.2 (pow_ne_zero _ b0)
  refine ⟨C / ‖(∫ x, b (ent (P x)) ∂μ) ^ m‖, fun w₀ q c F g M E hw qj qz hi cF bF zF h => ?_⟩
  have ce : Continuous fun x => ent (P x) := continuous_pi fun p => D.cP.matrix_elem p.1 p.2
  have cw (v) : Continuous fun x => (𝐞 (L (ent (P x)) v) : ℂ) :=
    (continuous_subtype_val.comp Real.continuous_fourierChar).comp ((L.flip v).continuous.comp ce)
  have cg : Continuous fun x => F (g * j x) := cF.comp (D.cj.const_mul g)
  let ρ : (Fin (m + 1) → G) → ((Fin n × Fin n → A) × ℝ) × (Fin (m + 1) → Fin n × Fin n → A) := fun x => ((w₀, 0), fun i => ent (P (x i)))
  let κ : (Fin (m + 1) → G) → ℂ := fun x => (∏ i, β (ent (P (x i))) * q (x i)) * F (g * j (List.ofFn x).prod)
  have cρ : Continuous ρ := continuous_const.prodMk (continuous_pi fun i => ce.comp (continuous_apply i))
  have iκ : Integrable κ (.pi fun _ => μ) := prod_int (k := fun _ x => β (ent (P x)) * q x) (fun _ => hi) cg fun _ => bF _
  rw [div_mul_eq_mul_div, le_div_iff₀ pos, mul_assoc, ← norm_mul, mul_comm (integral _ _), ← norm_neg c]
  refine hC ρ κ M (-c) _ ⟨cρ.stronglyMeasurable, iκ, fun ℓ => ?_⟩ ?_
  · choose ξ ξ1 ξ2 using fun i : Fin (m + 1) => hL (ℓ.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.single ℝ (fun _ : Fin (m + 1) => Fin n × Fin n → A) i)))
    have ξ3 (i) : ‖w (ξ i)‖ ≤ ‖ℓ‖ := (ξ1 i).trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y =>
      ℓ.le_opNorm_of_le (by simp [Pi.norm_single]))
    have h1 := h (List.ofFn ξ) (by simp)
    rw [fold (k := fun y x => β (ent (P x)) * (𝐞 (L (ent (P x)) (w y)) : ℂ) * q x) (fun y => by
      simpa only [mul_right_comm _ _ (q _)] using hi.mul_bdd (c := 1) (cw (w y)).aestronglyMeasurable (.of_forall fun _ => (Circle.norm_coe _).le))
      j D.cj cF bF, List.map_ofFn, List.prod_ofFn] at h1
    have M0 : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (Finset.prod_pos fun i _ => by
      show 0 < (1 + ‖w (ξ i)‖) ^ N
      positivity)
    have e (x) : (𝐞 (ℓ (ρ x)) : ℂ) = (𝐞 (ℓ ((w₀, 0), 0)) : ℂ) * ∏ i, (𝐞 (L (ent (P (x i))) (w (ξ i))) : ℂ) := by
      have : ℓ (ρ x) = ℓ ((w₀, 0), 0) + ∑ i, L (ent (P (x i))) (w (ξ i)) := by
        simp only [← ξ2, ContinuousLinearMap.comp_apply, ← map_sum, ← map_add, ContinuousLinearMap.single_apply, Finset.univ_sum_single]
        simp [ρ]
      simp only [this, Real.fourierChar_apply, ← Complex.exp_sum, ← Complex.exp_add, mul_add, Finset.mul_sum, Complex.ofReal_add,
        Complex.ofReal_sum, add_mul, Finset.sum_mul]
    simp only [e, mul_assoc, integral_const_mul, norm_mul, Circle.norm_coe, one_mul]
    refine (le_of_eq ?_).trans (h1.trans (mul_le_mul_of_nonneg_left ?_ M0))
    · congr 2; funext x
      simp only [κ, Finset.prod_mul_distrib]; ring
    · rw [pow_mul]
      refine (Finset.prod_le_prod₀ (g := fun _ => (1 + ‖ℓ‖) ^ N) (fun i _ => ?_) fun i _ => ?_).trans_eq (by simp)
      · show 0 ≤ (1 + ‖w (ξ i)‖) ^ N
        positivity
      · show (1 + ‖w (ξ i)‖) ^ N ≤ _
        have := ξ3 i
        gcongr
  · filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
    let a : G → ℂ := fun x => B (Real.exp t • ent (P x)) * (𝐞 (L (Real.exp t • ent (P x)) w₀) : ℂ) * q x * F (g * j x)
    have e (x : Fin (m + 1) → G) : Ψ (ρ x + t • ((0, 1), 0)) * κ x = (∏ i : Fin m, b (ent (P (x i.succ)))) * a (List.ofFn x).prod := by
      have e1 : ρ x + t • ((0, 1), 0) = ((w₀, t), fun i => ent (P (x i))) := by simp [ρ]
      have e2 : P (List.ofFn x).prod = pm fun i => ent (P (x i)) := by rw [map_list_prod, List.map_ofFn]; rfl
      have e3 : q (List.ofFn x).prod = ∏ i, q (x i) := by rw [map_list_prod, List.map_ofFn, List.prod_ofFn]; rfl
      rw [e1]
      simp only [Ψ, κ, u, a, e2, e3, χ3 (w₀, t) ⟨mem_closedBall_zero_iff.2 hw, ht⟩, Finset.prod_mul_distrib]
      by_cases z1 : ∏ i : Fin m, b (ent (P (x i.succ))) = 0
      · simp [z1]
      by_cases z2 : B (Real.exp t • ent (pm fun i => ent (P (x i)))) = 0
      · simp [z2]
      have z3 (i : Fin m) := Finset.prod_ne_zero_iff.1 z1 i (Finset.mem_univ i)
      rw [Finset.prod_eq_one (f := fun i => β (ent (P (x i)))) fun i _ => Fin.cases (β2 t ht _ z3 z2) (fun i => β1 _ (z3 i)) i]
      ring
    obtain ⟨K, hK⟩ := Ψ1.continuous.bounded_above_of_compact_support Ψ2
    have i := iκ.bdd_mul (Ψ1.continuous.comp (cρ.add_const (t • ((0, 1), 0)))).aestronglyMeasurable (.of_forall fun x => hK _)
    simp only [Function.comp_def, e] at i ⊢
    rw [push (b := fun x => b (ent (P x))) (fun y => ?_) i, mul_left_comm]
    · congr 1
      rw [← D.inv (fun x => B (ent (P x)) * (𝐞 (L (ent (P x)) w₀) : ℂ) * q x * F (g * j x)) (z t), ← integral_const_mul]
      congr 1; funext x
      have : ent (P x * Real.exp t • (1 : Matrix (Fin n) (Fin n) A)) = Real.exp t • ent (P x) := by rw [mul_smul_comm, mul_one]; rfl
      simp only [a, map_mul, D.jz, D.Pz, qz, this, ← mul_assoc g, zF, neg_mul, Complex.exp_neg]
      field_simp
    · rw [← D.inv a y]
      simp only [a, map_mul, D.jj, D.Pj, qj]
end grp

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Four
