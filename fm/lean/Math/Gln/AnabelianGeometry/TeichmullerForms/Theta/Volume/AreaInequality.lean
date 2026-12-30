import Gln.AnabelianGeometry.TeichmullerForms.Theta.Volume.Differentials

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Volume
open KaehlerDifferential Module MeasureTheory Filter Topology Asymptotics Set
open scoped Matrix.Module ENNReal NNReal

section measure
variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) {x y : X → V}

theorem measure_image_le_of_locally [PolishSpace X] (hx : Continuous x) {S : Set X} (hS : IsOpen S)
    {η : ℝ≥0∞} {n : ℕ} (hn : ∀ w, (x ⁻¹' {w}).encard ≤ n)
    (h : ∀ σ ∈ S, ∀ᶠ T in (𝓝 σ).smallSets, InjOn x T ∧ μ (y '' T) ≤ η * μ (x '' T)) :
    μ (y '' S) ≤ η * (n * μ (x '' S)) := by
  borelize X
  rcases isEmpty_or_nonempty S with e | e
  · simp [isEmpty_coe_sort.1 e]
  choose U hU hT using fun σ : S => (nhds_basis_opens σ.1).smallSets.eventually_iff.1 (h σ σ.2)
  obtain ⟨s, hs⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover U
    (fun σ => (hU σ).2) fun σ hσ => mem_iUnion.2 ⟨⟨σ, hσ⟩, (hU _).1⟩
  let T i := S ∩ disjointed (fun i => U (s i)) i
  have hT i := hT (s i) (x := T i) (inter_subset_right.trans (disjointed_subset _ i))
  have hm i : MeasurableSet (x '' T i) :=
    (hS.measurableSet.inter (.disjointed (fun i => (hU (s i)).2.measurableSet) i)).image_of_continuousOn_injOn
      hx.continuousOn (hT i).1
  have hc : S = ⋃ i, T i := by rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.2 hs]
  have key w : ∑' i, (x '' T i).indicator (1 : V → ℝ≥0∞) w ≤ (x '' S).indicator (fun _ => (n : ℝ≥0∞)) w := by
    by_cases hw : w ∈ x '' S
    · have : Nonempty X := e.map (↑)
      choose! σ h₁ h₂ using fun i (hi : w ∈ x '' T i) => hi
      have : {i | w ∈ x '' T i}.encard ≤ n := (encard_le_encard_of_injOn (f := σ) (s := {i | w ∈ x '' T i})
        (t := x ⁻¹' {w}) h₂ fun i hi j hj e =>
        (disjoint_disjointed _).eq (not_disjoint_iff.2 ⟨σ i, (h₁ i hi).2, e ▸ (h₁ j hj).2⟩)).trans (hn w)
      rw [indicator_of_mem hw]
      refine le_trans (le_of_eq ?_) (ENat.toENNReal_le.2 this)
      rw [← ENNReal.tsum_set_one, tsum_subtype _ fun _ => (1 : ℝ≥0∞)]
      rfl
    · simp only [fun i => indicator_of_notMem (s := x '' T i) (fun h => hw (image_mono inter_subset_left h))
        (1 : V → ℝ≥0∞), tsum_zero, zero_le]
  calc μ (y '' S) ≤ ∑' i, μ (y '' T i) := by rw [hc, image_iUnion]; exact measure_iUnion_le _
    _ ≤ ∑' i, η * μ (x '' T i) := ENNReal.tsum_le_tsum fun i => (hT i).2
    _ = η * ∫⁻ w, ∑' i, (x '' T i).indicator 1 w ∂μ := by
      rw [ENNReal.tsum_mul_left, lintegral_tsum fun i => (measurable_one.indicator (hm i)).aemeasurable]
      simp only [lintegral_indicator_one (hm _)]
    _ ≤ _ := by gcongr; exact (lintegral_mono key).trans (lintegral_indicator_const_le _ _)

theorem eventually_measure_image_le [NormedSpace ℝ V] [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure] {σ : X}
    (A : V →L[ℝ] V) {η : ℝ≥0} (hA : |A.det| < η) (hx : ∀ᶠ s in 𝓝 σ ×ˢ 𝓝 σ, x s.1 = x s.2 → s.1 = s.2)
    (h : (fun s => y s.1 - y s.2 - A (x s.1 - x s.2)) =o[𝓝 σ ×ˢ 𝓝 σ] fun s => x s.1 - x s.2) :
    ∀ᶠ T in (𝓝 σ).smallSets, InjOn x T ∧ μ (y '' T) ≤ η * μ (x '' T) := by
  obtain ⟨δ, hδ, h0⟩ := ((addHaar_image_le_mul_of_det_lt μ A
    ((ENNReal.ofReal_lt_coe_iff (abs_nonneg _)).2 hA)).and self_mem_nhdsWithin).exists
  obtain ⟨U, hU, H⟩ := mem_prod_self_iff.1 (hx.and (h.bound (NNReal.coe_pos.2 h0)))
  refine eventually_smallSets.2 ⟨U, hU, fun T hT => ?_⟩
  have : Nonempty X := ⟨σ⟩
  have hi : InjOn x T := fun a ha b hb => (H (mk_mem_prod (hT ha) (hT hb))).1
  have := hδ (x '' T) (y ∘ Function.invFunOn x T) <| by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    simpa only [Function.comp, hi.leftInvOn_invFunOn ha, hi.leftInvOn_invFunOn hb] using
      (H (mk_mem_prod (hT ha) (hT hb))).2
  rw [image_comp, hi.invFunOn_image subset_rfl] at this
  exact ⟨hi, this⟩

end measure

variable {k K E ι : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E] [Algebra k ℂ]
  [Fintype ι] [DecidableEq ι]

theorem isLittleO_of_D_eq [Algebra.EssFiniteType k E] {α : Type} {l : Filter α} {s t : α → E →ₐ[k] ℂ}
    {σ : E →ₐ[k] ℂ} (hs : ∀ f, Tendsto (s · f) l (𝓝 (σ f))) (ht : ∀ f, Tendsto (t · f) l (𝓝 (σ f)))
    {x : ι → E} (hx : ∀ f, ∃ c : ι → E, D k E f = ∑ i, c i • D k E (x i)) :
    (∀ᶠ a in l, s a ∘ x = t a ∘ x → s a = t a) ∧ ∀ (f : E) (c : ι → E), D k E f = ∑ i, c i • D k E (x i) →
      (fun a => s a f - t a f - ∑ i, σ (c i) * (s a (x i) - t a (x i))) =o[l] fun a => s a ∘ x - t a ∘ x := by
  obtain ⟨u, hu⟩ := IntermediateField.fg_top k E
  let Δ a (g : u) := s a g - t a g
  have big f : (fun a => s a f - t a f) =O[l] Δ := by
    have mul {b e : α → ℂ} {c : ℂ} (hb : Tendsto b l (𝓝 c)) (he : e =O[l] Δ) : (fun a => b a * e a) =O[l] Δ := by
      simpa using (hb.isBigO_one ℂ).smul he
    induction hu.ge (IntermediateField.mem_top (x := f)) using IntermediateField.adjoin_induction with
    | mem f hf => exact isBigO_pi.1 (isBigO_refl Δ l) ⟨f, hf⟩
    | algebraMap c => simpa using isBigO_zero Δ l
    | add f g _ _ hf hg => exact (hf.add hg).congr_left fun a => by simp only [map_add]; ring
    | mul f g _ _ hf hg =>
      exact ((mul (hs g) hf).add (mul (ht f) hg)).congr_left fun a => by simp only [map_mul]; ring
    | inv f _ hf =>
      refine (mul ((hs f⁻¹).mul (ht f⁻¹)).neg hf).congr_left fun a => ?_
      by_cases h : f = 0
      · simp [h]
      · rw [map_inv₀, map_inv₀, inv_sub_inv' (by simpa) (by simpa)]; ring
  have small (f : E) (c : ι → E) (h : D k E f = ∑ i, c i • D k E (x i)) :
      (fun a => s a f - t a f - ∑ i, σ (c i) * (s a (x i) - t a (x i))) =o[l] Δ := by
    let := σ.toRingHom.toAlgebra
    have := IsScalarTower.of_algHom σ
    have e (f : E) (z : ℂ) : f • z = σ f * z := rfl
    let N : Submodule E (α → ℂ) :=
      { carrier := {g | g =o[l] Δ}
        zero_mem' := isLittleO_zero _ _
        add_mem' := IsLittleO.add
        smul_mem' := fun c _ h => IsLittleO.const_mul_left h (σ c) }
    have mul {b : α → ℂ} {c : ℂ} (hb : Tendsto b l (𝓝 c)) f : (fun a => (b a - c) * (s a f - t a f)) =o[l] Δ := by
      simpa using ((isLittleO_one_iff ℂ).2 (tendsto_sub_nhds_zero_iff.2 hb)).smul_isBigO (big f)
    let δ : E →ₗ[k] α → ℂ := .pi fun a => (s a).toLinearMap - (t a).toLinearMap
    let d : Derivation k E ((α → ℂ) ⧸ N) := .mk' (N.mkQ.restrictScalars k ∘ₗ δ) fun f g =>
      (Submodule.Quotient.eq N (x := δ (f * g)) (y := f • δ g + g • δ f)).2 <|
        ((mul (hs g) f).add (mul (ht f) g)).congr_left fun a => by simp [δ, e]; ring
    have : N.mkQ (δ f) = N.mkQ (∑ i, c i • δ (x i)) := by
      have := congrArg d.liftKaehlerDifferential h
      simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D] at this ⊢
      exact this
    exact IsLittleO.congr_left ((Submodule.Quotient.eq N).1 this) fun a => by simp [δ, e]
  have key : Δ =O[l] fun a => s a ∘ x - t a ∘ x := by
    choose c hc using hx
    refine (isLittleO_pi.2 fun g : u => small g _ (hc g)).right_isBigO_sub.trans (isBigO_pi.2 fun g => ?_)
    refine (IsBigO.fun_sum (s := .univ) fun i _ => (isBigO_pi.1
      (isBigO_refl (fun a => s a ∘ x - t a ∘ x) l) i).const_mul_left (σ (c g i))).congr_left ?_
    simp [Δ]
  refine ⟨key.eq_zero_imp.mono fun a h e => ?_, fun f c h => (small f c h).trans_isBigO key⟩
  ext f
  induction hu.ge (IntermediateField.mem_top (x := f)) using IntermediateField.adjoin_induction with
  | mem f hf => exact sub_eq_zero.1 (congrFun (h (sub_eq_zero.2 e)) ⟨f, hf⟩)
  | _ => simp only [map_add, map_mul, map_inv₀, AlgHom.commutes, *]

omit [Algebra k ℂ] in
variable (k E) in
theorem countable_of_essFiniteType [Countable k] [Algebra.EssFiniteType k E] : Countable E := by
  obtain ⟨u, hu⟩ := IntermediateField.fg_top k E
  have := (IntermediateField.cardinalMk_adjoin_le k (u : Set E)).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
  rw [hu, Cardinal.mk_le_aleph0_iff] at this
  exact (IntermediateField.topEquiv (F := k)).surjective.countable

theorem volume_image_le [CharZero k] [Countable k] [Algebra.EssFiniteType k E] {x y : ι → E}
    (hx : IsTranscendenceBasis k x) {A : Matrix ι ι E} (hA : D k E ∘ y = A • (D k E ∘ x)) {n : ℕ}
    (hn : ∀ w, {σ : E →ₐ[k] ℂ | σ ∘ x = w}.encard ≤ n) (R : ℝ) (η : ℝ≥0) :
    volume ((fun σ : E →ₐ[k] ℂ => σ ∘ y) '' {σ | ‖σ ∘ x‖ < R ∧ ‖σ A.det‖₊ < η}) ≤
      η ^ 2 * (n * volume (Metric.ball (0 : ι → ℂ) R)) := by
  have := countable_of_essFiniteType k E
  let : TopologicalSpace (E →ₐ[k] ℂ) := .induced (⇑) inferInstance
  have : PolishSpace (E →ₐ[k] ℂ) := by
    refine IsClosedEmbedding.polishSpace (f := fun σ : E →ₐ[k] ℂ => ⇑σ) ⟨⟨⟨rfl⟩, DFunLike.coe_injective⟩, ?_⟩
    have : range (fun σ : E →ₐ[k] ℂ => ⇑σ) = range (fun σ : E →ₗ[k] ℂ => ⇑σ) ∩ range fun σ : E →* ℂ => ⇑σ :=
      subset_antisymm (range_subset_iff.2 fun σ => ⟨⟨σ.toLinearMap, rfl⟩, σ, rfl⟩) <| by
        rintro _ ⟨⟨f, rfl⟩, g, e⟩
        exact ⟨.ofLinearMap f (by simp [← e]) (by simp [← e]), rfl⟩
    exact this ▸ (LinearMap.isClosed_range_coe _ _ _).inter (MonoidHom.isClosed_range_coe _ _)
  have hc f : Continuous fun σ : E →ₐ[k] ℂ => σ f := (continuous_apply f).comp continuous_induced_dom
  have cx : Continuous fun σ : E →ₐ[k] ℂ => σ ∘ x := continuous_pi fun _ => hc _
  refine (measure_image_le_of_locally volume cx ((isOpen_lt cx.norm continuous_const).and
    (isOpen_lt (hc _).nnnorm continuous_const)) (η := η ^ 2) hn fun σ hσ => ?_).trans ?_
  · obtain ⟨b, hb⟩ := exists_basis_D hx
    obtain ⟨h₁, h₂⟩ := isLittleO_of_D_eq (l := 𝓝 σ ×ˢ 𝓝 σ) (s := Prod.fst) (t := Prod.snd) (x := x)
      (fun f => ((hc f).tendsto σ).comp tendsto_fst) (fun f => ((hc f).tendsto σ).comp tendsto_snd)
      fun f => ⟨b.repr (D k E f), by simpa only [hb, Function.comp] using (b.sum_repr (D k E f)).symm⟩
    refine eventually_measure_image_le volume
      ((σ.mapMatrix A).toLin'.restrictScalars ℝ).toContinuousLinearMap (η := η ^ 2) ?_ h₁
      (isLittleO_pi.2 fun i => h₂ (y i) (A i) (congrFun hA i))
    rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_restrictScalars, LinearMap.det_toLin',
      ← AlgHom.map_det, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_sq]
    exact pow_lt_pow_left₀ (b := (η : ℝ)) hσ.2 (norm_nonneg _) two_ne_zero
  · gcongr
    exact image_subset_iff.2 fun σ hσ => mem_ball_zero_iff.2 hσ.1

end MainClauses.AnabelianReciprocity.Forms.Theta.Volume
