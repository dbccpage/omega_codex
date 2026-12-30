import Gln.AnabelianGeometry.TeichmullerForms.Theta.LagrangianHalf.Symmetries

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Half
open Matrix Siegel Series MeasureTheory Metric States Filter Topology
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

theorem stdChar_continuous : Continuous (stdChar p) :=
  IsLocallyConstant.continuous <| (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    (eventually_norm_sub_lt x one_pos).mono fun _ h => stdChar_isUnramified.eq_of_sub h.le

section Haar
variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X] (vol : Measure X)
  [vol.IsAddHaarMeasure]

theorem isAdditive_integral {χ : X → ℂ} (hχ : Continuous χ) : IsAdditive fun B => ∫ b in B, χ b ∂vol :=
  fun _ _ hB hC hd => setIntegral_union hd hC.2.measurableSet
    (hχ.continuousOn.integrableOn_compact hB.1) (hχ.continuousOn.integrableOn_compact hC.1)

theorem integral_closedBall (χ : X → ℂ) (a : X) (r : ℝ) :
    ∫ b in closedBall a r, χ b ∂vol = ∫ b in closedBall 0 r, χ (a + b) ∂vol := by
  rw [← (measurePreserving_add_left vol a).setIntegral_preimage_emb (measurableEmbedding_addLeft a),
    preimage_add_closedBall, sub_self]

def HasModule (g : X → X) (c : ℂ) : Prop :=
  ∀ (χ : X → ℂ) B, ∫ b in g ⁻¹' B, χ (g b) ∂vol = c * ∫ b in B, χ b ∂vol

variable [IsUltrametricDist X] [ProperSpace X] [NormedSpace ℚ_[p] X] [FiniteDimensional ℚ_[p] X]
  {g : X →ₗ[ℚ_[p]] X}

theorem hasModule_of_isTiling (hg : Function.Injective g) {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] {r : ℝ} {B : Set X} {a : I → X} {b : J → X} (ha : IsTiling r (g ⁻¹' B) a)
    (hb : IsTiling r B b) : HasModule vol g (Fintype.card I / Fintype.card J) := by
  let f := (LinearEquiv.ofInjectiveEndo g hg).toContinuousLinearEquiv
  obtain ⟨c, hc⟩ : ∃ c : NNReal, vol.map f = c • vol := ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have h : HasModule vol g (c : ℝ) := fun χ B => by
    have hf : MeasurableEmbedding f := f.toHomeomorph.measurableEmbedding
    refine (hf.setIntegral_map χ B).symm.trans ?_
    simp [hc, NNReal.smul_def]
  have h1 := h (fun _ => 1) B
  have hμ := isAdditive_integral vol (continuous_const (y := 1))
  rw [ha.mass_eq hμ, hb.mass_eq hμ] at h1
  simp only [integral_closedBall vol _ (a _), integral_closedBall vol _ (b _), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at h1
  have h0 : vol.real (closedBall 0 r) ≠ 0 :=
    (ENNReal.toReal_pos (measure_closedBall_pos vol 0 ha.pos).ne' measure_closedBall_lt_top.ne).ne'
  rwa [mul_right_cancel₀ (by simpa using h0) h1, mul_div_cancel_right₀ _ (NeZero.ne _)]

theorem exists_hasModule (hg : Function.Injective g) : ∃ c : ℚ, c ≠ 0 ∧ HasModule vol g c := by
  let f := (LinearEquiv.ofInjectiveEndo g hg).toContinuousLinearEquiv
  have hB := isCompactOpen_closedBall (0 : X) one_pos
  have hB' := hB.image f.symm
  rw [f.image_symm_eq_preimage] at hB'
  obtain ⟨r, ⟨s, hs⟩, t, ht⟩ := ((eventually_exists_isTiling hB').and (eventually_exists_isTiling hB)).exists
  have := ((hs.mem_iff 0).1 (by simp)).nonempty
  have := ((ht.mem_iff 0).1 (by simp)).nonempty
  exact ⟨Fintype.card s / Fintype.card t, div_ne_zero (NeZero.ne _) (NeZero.ne _),
    by simpa using hasModule_of_isTiling vol hg hs ht⟩

end Haar

variable {ι n : Type} [Fintype ι] [Fintype n] {δ : ℚ_[p]} {E : Matrix ι ι ℤ}

theorem stretch_two_preimage [DecidableEq ι] (h0 : δ ≠ 0) (y : ι → n → ℚ_[p]) (r : ℝ) :
    stretch δ ((2 : ℤ) • 1) ⁻¹' closedBall y (‖δ‖ * r) = closedBall (δ⁻¹ • y) r := by
  rw [funext stretch_two, Set.preimage_smul₀ h0, smul_closedBall' (inv_ne_zero h0)]
  simp [h0]

section Term
variable [MeasurableSpace (ι → n → ℚ_[p])] (vol : Measure (ι → n → ℚ_[p]))
  (x : ι → (n → ℚ_[p]) × (n → ℚ_[p]))

def termMass (B : Set (ι → n ⊕ n → ℚ_[p])) : ℂ :=
  ∫ b in (fun b i => Sum.elim (b i) (-(x i).2)) ⁻¹' B, stdChar p (∑ i, (x i).1 ⬝ᵥ b i) ∂vol

theorem termMass_preimage (hE : IsDoubleProjection E) (h0 : δ ≠ 0) {c : ℂ}
    (hc : HasModule vol (stretch δ E) c) (B) : termMass vol x (stretch δ E ⁻¹' B) =
      c * termMass vol (fun i => (stretch δ⁻¹ E (fun j => (x j).1) i, stretch δ E (fun j => (x j).2) i)) B := by
  rw [termMass, termMass, ← hc]
  simp only [hE.sum_dotProduct h0, Set.preimage_preimage]
  congr 3
  ext b i (l | l) <;> simp [stretch_apply, mix_apply]
  ring

variable [BorelSpace (ι → n → ℚ_[p])] [vol.IsAddHaarMeasure]

theorem isAdditive_termMass : IsAdditive (termMass vol x) := by
  have hc : Continuous fun (b : ι → n → ℚ_[p]) i => Sum.elim (b i) (-(x i).2) :=
    continuous_pi fun i => continuous_pi fun l => by cases l <;> dsimp <;> fun_prop
  have he := Function.LeftInverse.isClosedEmbedding (f := fun y i l => y i (.inl l)) (fun _ => rfl)
    (by fun_prop) hc
  exact fun B C hB hC hd => isAdditive_integral vol (stdChar_continuous.comp (by fun_prop)) _ _
    ⟨he.isCompact_preimage hB.1, hB.2.preimage hc⟩ ⟨he.isCompact_preimage hC.1, hC.2.preimage hc⟩
    (hd.preimage _)

theorem integral_stdChar (h1 : vol (closedBall 0 1) = 1) (ξ a : ι → n → ℚ_[p]) :
    ∫ b in closedBall a 1, stdChar p (∑ i, ξ i ⬝ᵥ b i) ∂vol =
      if ∀ i, ‖ξ i‖ ≤ 1 then stdChar p (∑ i, ξ i ⬝ᵥ a i) else 0 := by
  classical
  have key (a : ι → n → ℚ_[p]) := integral_closedBall vol (fun b => stdChar p (∑ i, ξ i ⬝ᵥ b i)) a 1
  simp only [Pi.add_apply, dotProduct_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul,
    integral_const_mul] at key
  rw [key]
  split_ifs with h
  · rw [setIntegral_congr_fun (g := fun _ => 1) measurableSet_closedBall fun b hb =>
      stdChar_eq_one_iff.2 (integral_sum fun i => (norm_dotProduct_le _ _).trans (mul_le_one₀ (h i)
        (norm_nonneg _) ((norm_le_pi_norm b i).trans (mem_closedBall_zero_iff.1 hb))))]
    simp [Measure.real, h1]
  · simp only [pi_norm_le_iff_of_nonneg zero_le_one, not_forall] at h
    obtain ⟨i, l, h⟩ := h
    have := key (Pi.single i (Pi.single l 1))
    rw [← IsUltrametricDist.closedBall_eq_of_mem (x := 0) (by simp [Pi.norm_single])] at this
    refine mul_eq_zero_of_right _ (eq_zero_of_mul_eq_self_left ?_ this.symm)
    rw [Fintype.sum_eq_single i fun j hj => by simp [hj]]
    simpa [stdChar_eq_one_iff] using h

theorem termMass_closedBall (h1 : vol (closedBall 0 1) = 1) (y : ι → n ⊕ n → ℚ_[p]) :
    termMass vol x (closedBall y 1) = ∏ i, halfTest (y i) (x i) := by
  have hB : (fun (b : ι → n → ℚ_[p]) i => Sum.elim (b i) (-(x i).2)) ⁻¹' closedBall y 1 =
      if ∀ i, ‖(x i).2 + y i ∘ Sum.inr‖ ≤ 1 then closedBall (fun i => y i ∘ Sum.inl) 1 else ∅ := by
    ext b
    simp only [Set.mem_preimage, Set.mem_ite_empty_right, mem_closedBall_iff_norm']
    simp [pi_norm_le_iff_of_nonneg, forall_and, and_comm, add_comm]
  simp only [termMass, hB, halfTest, Fintype.prod_ite_zero, forall_and, ← stdChar_isUnramified.map_sum]
  by_cases h : ∀ i, ‖(x i).2 + y i ∘ Sum.inr‖ ≤ 1
  · simp [h, integral_stdChar vol h1]
  · simp [h]

end Term

structure IsProductMass (δ : ℚ_[p]) (c : ℕ) (Θ : (n → ℚ_[p]) → ℂ) (μ : Set (ι → n → ℚ_[p]) → ℂ) : Prop where
  additive : IsAdditive μ
  ball : ∀ (j : ℕ) y, μ (closedBall y ‖δ ^ j‖) = ∏ i, ((c : ℂ) ^ j)⁻¹ * Θ ((δ ^ j)⁻¹ • y i)
  eigen : ∀ E, IsDoubleProjection E → ∃ r : ℚ, r ≠ 0 ∧ ∀ B, μ (stretch δ E ⁻¹' B) = r * μ B

variable (ι) in
theorem HasSymmetries.exists_isProductMass {Λ : Type*} {w : Λ → ℂ} {x : Λ → (n → ℚ_[p]) × (n → ℚ_[p])}
    {Θ : (n ⊕ n → ℚ_[p]) → ℂ} (hs : HasSymmetries δ w x) (h0 : δ ≠ 0) (h1 : ‖δ‖ < 1)
    (hΘ : ∀ y, HasSum (fun v => w v * halfTest y (x v)) (Θ y)) :
    ∃ μ, IsProductMass (ι := ι) δ (modulus δ ^ Fintype.card n) Θ μ := by
  classical
  borelize (ι → n → ℚ_[p])
  obtain ⟨vol, _, hvol⟩ : ∃ vol : Measure (ι → n → ℚ_[p]), vol.IsAddHaarMeasure ∧ vol (closedBall 0 1) = 1 :=
    ⟨Measure.addHaarMeasure ⟨⟨closedBall 0 1, isCompact_closedBall 0 1⟩,
      0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 one_pos)⟩, inferInstance,
      Measure.addHaarMeasure_self⟩
  set c := modulus δ ^ Fintype.card n with hc
  let F (B) (v : ι → Λ) : ℂ := (∏ i, w (v i)) * termMass vol (fun i => x (v i)) B
  have hF : IsAdditive F := fun B C hB hC hd => funext fun v => by
    simp only [F, isAdditive_termMass vol _ B C hB hC hd, mul_add, Pi.add_apply]
  have move {E : Matrix ι ι ℤ} (hE : IsDoubleProjection E) {r : ℂ} (hr : HasModule vol (stretch δ E) r) :
      ∃ σ : (ι → Λ) ≃ (ι → Λ), ∀ B v, F (stretch δ E ⁻¹' B) v = r * F B (σ v) :=
    (hs ι E hE).imp fun σ hσ B v => by simp only [F, termMass_preimage vol _ hE h0 hr, hσ v, mul_left_comm]
  have hδ : HasModule vol (stretch δ ((2 : ℤ) • 1)) ((c : ℂ) ^ Fintype.card ι) := by
    have hpos := norm_pos_iff.2 h0
    convert hasModule_of_isTiling vol (isDoubleProjection_two.leftInverse h0).injective
      (r := ‖δ‖) (B := closedBall 0 (‖δ‖ * 1)) (a := fun (a : ι → _) i => digits δ (a i))
      (b := fun _ : Unit => 0) ?_ ⟨hpos, by simp, by simp⟩ using 1
    · simp [hc]
    rw [stretch_two_preimage h0, smul_zero, closedBall_pi _ zero_le_one]
    exact .pi hpos fun _ => isTiling_digits h0 h1.le
  have ball (j : ℕ) (y) :
      HasSum (F (closedBall y ‖δ ^ j‖)) (∏ i, ((c : ℂ) ^ j)⁻¹ * Θ ((δ ^ j)⁻¹ • y i)) := by
    induction j generalizing y with
    | zero =>
      simpa [F, termMass_closedBall vol _ hvol, Finset.prod_mul_distrib] using
        hasSum_pi_prod fun i => hΘ (y i)
    | succ j ih =>
      obtain ⟨σ, hσ⟩ := move isDoubleProjection_two hδ
      have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_pos (modulus_pos δ) _).ne'
      have := ih (δ⁻¹ • y)
      rw [← stretch_two_preimage h0, funext (hσ _), ← norm_mul, ← pow_succ'] at this
      rw [← σ.hasSum_iff, ← hasSum_mul_left_iff (pow_ne_zero (Fintype.card ι) hc0)]
      refine Eq.subst (motive := fun z => HasSum _ z) ?_ this
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Fintype.prod_congr _ _ fun i => ?_
      rw [Pi.smul_apply, smul_smul, ← mul_inv, ← pow_succ]
      generalize Θ _ = z
      field_simp
      ring
  have hsum {B} (hB : IsCompactOpen B) : Summable (F B) := by
    obtain ⟨j, s, h⟩ := ((tendsto_norm_pow h0 h1).eventually (eventually_exists_isTiling hB)).exists
    rw [h.mass_eq hF, Finset.sum_fn]
    exact summable_sum fun i _ => (ball j _).summable
  refine ⟨fun B => ∑' v, F B v, fun B C hB hC hd => ?_, fun j y => (ball j y).tsum_eq, fun E hE => ?_⟩
  · simp only [hF B C hB hC hd]
    exact (hsum hB).tsum_add (hsum hC)
  · obtain ⟨r, hr0, hr⟩ := exists_hasModule vol (hE.leftInverse h0).injective
    obtain ⟨σ, hσ⟩ := move hE hr
    exact ⟨r, hr0, fun B => by rw [funext (hσ B), tsum_mul_left, σ.tsum_eq]⟩

namespace IsProductMass
variable {c : ℕ} {Θ : (n → ℚ_[p]) → ℂ} {μ : Set (ι → n → ℚ_[p]) → ℂ}

theorem comp (h : IsProductMass δ c Θ μ) (κ : ℂ) (g : (n → ℚ_[p]) ≃ₗᵢ[ℚ_[p]] n → ℚ_[p]) :
    ∃ μ', IsProductMass (ι := ι) δ c (fun y => κ * Θ (g y)) μ' := by
  let f := ContinuousLinearEquiv.piCongrRight fun _ : ι => g.symm.toContinuousLinearEquiv
  have hf (y i) : f y i = g.symm (y i) := rfl
  have hB {B} (hB : IsCompactOpen B) : IsCompactOpen (f ⁻¹' B) := f.image_symm_eq_preimage B ▸ hB.image _
  refine ⟨fun B => (∏ _i : ι, κ) * μ (f ⁻¹' B), fun B C h₁ h₂ hd => ?_, fun j y => ?_,
    fun E hE => (h.eigen E hE).imp fun r hr => ⟨hr.1, fun B => ?_⟩⟩
  · simp only [Set.preimage_union, h.additive _ _ (hB h₁) (hB h₂) (hd.preimage _), mul_add]
  · have : f ⁻¹' closedBall y ‖δ ^ j‖ = closedBall (fun i => g (y i)) ‖δ ^ j‖ := by
      ext z
      rw [Set.mem_preimage, mem_closedBall, mem_closedBall, dist_pi_le_iff (norm_nonneg _),
        dist_pi_le_iff (norm_nonneg _)]
      exact forall_congr' fun i => by rw [← g.dist_map, hf, g.apply_symm_apply]
    simp only [this, h.ball, ← Finset.prod_mul_distrib, g.map_smul, mul_left_comm]
  · rw [mul_left_comm, ← hr.2, Set.preimage_preimage, Set.preimage_preimage]
    congr 3
    exact funext₂ fun y i => (map_stretch g.symm.toLinearMap y i).symm

theorem unit_ball (h : IsProductMass δ c Θ μ) (y) : μ (closedBall y 1) = ∏ i, Θ (y i) := by
  simpa using h.ball 0 y

theorem box (h : IsProductMass δ c Θ μ) {I : Type*} [Fintype I] {j : ℕ} {B : Set (n → ℚ_[p])}
    {a : I → n → ℚ_[p]} (ha : IsTiling ‖δ ^ j‖ B a) (y : ι → n → ℚ_[p]) :
    μ (y +ᵥ Set.univ.pi fun _ : ι => B) = ∏ i, ((c : ℂ) ^ j)⁻¹ * ∑ k, Θ ((δ ^ j)⁻¹ • (y i + a k)) := by
  classical
  rw [((IsTiling.pi ha.pos fun _ : ι => ha).vadd y).mass_eq h.additive]
  simp only [h.ball, Finset.mul_sum, Fintype.prod_sum, Pi.add_apply]

theorem isHomogeneous [DecidableEq n] [Unique ι] (h : IsProductMass δ c Θ μ) (h0 : δ ≠ 0) (h1 : ‖δ‖ ≤ 1)
    (hc : 0 < c) : IsHomogeneous δ c Θ := by
  refine ⟨hc, fun a ha y => ?_, fun y => ?_⟩
  · simpa [h.unit_ball] using congrArg μ (IsUltrametricDist.closedBall_eq_of_mem
      (x := fun _ => y + a) (y := fun _ => y) (r := 1) (by simpa using ha))
  · have := h.box (j := 1) (a := digits δ) (by rw [pow_one]; exact isTiling_digits h0 h1) fun _ => δ • y
    rw [← closedBall_pi (fun _ => 0) zero_le_one, vadd_closedBall, h.unit_ball] at this
    simp only [Fintype.prod_unique, vadd_eq_add, Pi.add_apply, add_zero, pow_one, smul_add,
      inv_smul_smul₀ h0] at this
    rw [this, nsmul_eq_mul, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hc.ne')]
    simp only [div_eq_inv_mul]
    rfl

end IsProductMass

end MainClauses.AnabelianReciprocity.Forms.Theta.Half
