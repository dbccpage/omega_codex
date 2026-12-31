import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryZetaIntegral.DiagonalValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ElementaryZetaIntegral
variable {x : LF} {n : ℕ}

def additiveFourierTransform (D : Ms x) (f : x.K → ℂ) (y : x.K) : ℂ := ∫ t, f t * (D.ψ (-(t * y)) : ℂ) ∂D.dx

theorem continuous_fch (D : Ms x) {f : x.K → ℂ} (h1 : IsLocallyConstant f) (h2 : HasCompactSupport f) :
    Continuous (additiveFourierTransform D f) := by
  have := D.haar
  have hf : Continuous f := h1.continuous
  have hi : Integrable f D.dx := hf.integrable_of_hasCompactSupport h2
  refine continuous_of_dominated (bound := fun t => ‖f t‖) (fun y => ?_) (fun y => .of_forall fun t => ?_)
    hi.norm (.of_forall fun t => ?_)
  · exact (hf.mul (continuous_subtype_val.comp (D.cont.comp (continuous_id.mul continuous_const).neg))).aestronglyMeasurable
  · rw [norm_mul, Circle.norm_coe, mul_one]
  · exact continuous_const.mul (continuous_subtype_val.comp (D.cont.comp (continuous_const.mul continuous_id).neg))

theorem const_ball {f : x.K → ℂ} (h1 : IsLocallyConstant f) (h2 : HasCompactSupport f) :
    ∃ δ > 0, ∀ t a : x.K, ‖a‖ < δ → f (t + a) = f t := by
  obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric h2.isCompact (fun c : ℂ => h1.isOpen_fiber c)
    (fun l _ => Set.mem_iUnion.2 ⟨f l, rfl⟩)
  have k : ∀ l ∈ tsupport f, ∀ a : x.K, ‖a‖ < δ → f (l + a) = f l := by
    intro l hl a ha
    obtain ⟨c, hc⟩ := hδ l hl
    have e1 : f l = c := hc (Metric.mem_ball_self δ0)
    have e2 : f (l + a) = c := hc (by simpa [Metric.mem_ball, dist_eq_norm] using ha)
    rw [e1, e2]
  refine ⟨δ, δ0, fun l a ha => ?_⟩
  by_cases hl : l ∈ tsupport f
  · exact k l hl a ha
  by_cases hla : l + a ∈ tsupport f
  · simpa using (k (l + a) hla (-a) (by simpa using ha)).symm
  rw [image_eq_zero_of_notMem_tsupport hl, image_eq_zero_of_notMem_tsupport hla]

theorem exists_fch_eq_zero_of_lt_norm (D : Ms x) {f : x.K → ℂ} (h1 : IsLocallyConstant f) (h2 : HasCompactSupport f) :
    ∃ R : ℝ, ∀ y : x.K, R < ‖y‖ → additiveFourierTransform D f y = 0 := by
  have := D.haar
  obtain ⟨δ, δ0, hδ⟩ := const_ball h1 h2
  obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 D.ne
  refine ⟨‖c‖ / δ, fun y hy => ?_⟩
  have hy0 : y ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (by positivity) hy)
  set a : x.K := c / y with ha
  have han : ‖a‖ < δ := by
    rw [ha, norm_div, div_lt_iff₀ (norm_pos_iff.2 hy0), mul_comm]
    exact (div_lt_iff₀ δ0).1 hy
  have e : additiveFourierTransform D f y = (D.ψ (-c) : ℂ) * additiveFourierTransform D f y := by
    unfold additiveFourierTransform
    conv_lhs => rw [← integral_add_right_eq_self _ a]
    rw [← integral_const_mul]
    congr 1; funext t
    rw [hδ t a han]
    have : -((t + a) * y) = -c + -(t * y) := by rw [ha]; field_simp; ring
    rw [this, AddChar.map_add_eq_mul, Circle.coe_mul]; ring
  have hne : (D.ψ (-c) : ℂ) ≠ 1 := by
    intro h
    apply hc
    have h' : D.ψ (-c) = 1 := Circle.coe_injective (by simpa using h)
    have : D.ψ c * D.ψ (-c) = 1 := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [h', mul_one] at this
    exact this
  have : (1 - (D.ψ (-c) : ℂ)) * additiveFourierTransform D f y = 0 := by rw [sub_mul, one_mul, ← e, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne
  · exact h

def ElementaryMatrixOneTwo₂ (y : x.K) : Matrix (Fin n) (Fin n) x.K := of fun i j => if i.val = 0 ∧ j.val = 1 then y else 0

theorem elementaryMatrixOneTwo_split (y : x.K) : elementaryMatrixOneTwo (n := n) y = 1 + ElementaryMatrixOneTwo₂ y := by
  ext i j
  simp only [elementaryMatrixOneTwo, ElementaryMatrixOneTwo₂, of_apply, Matrix.add_apply, one_apply]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl, if_neg (fun h : i.val = 0 ∧ i.val = 1 => by omega), add_zero]
  · rw [if_neg h, if_neg h, zero_add]

theorem elementaryMatrixOneTwo_mul (y z : x.K) : ElementaryMatrixOneTwo₂ (n := n) y * ElementaryMatrixOneTwo₂ z = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  simp only [ElementaryMatrixOneTwo₂, of_apply]
  split_ifs with h1 h2 <;> first | (exfalso; omega) | simp

theorem elementaryMatrixOneTwo_add (y z : x.K) : elementaryMatrixOneTwo (n := n) (y + z) = elementaryMatrixOneTwo y * elementaryMatrixOneTwo z := by
  rw [elementaryMatrixOneTwo_split, elementaryMatrixOneTwo_split, elementaryMatrixOneTwo_split, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, elementaryMatrixOneTwo_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, add_zero]
  have : ElementaryMatrixOneTwo₂ (n := n) (y + z) = ElementaryMatrixOneTwo₂ y + ElementaryMatrixOneTwo₂ z := by
    refine Matrix.ext fun i j => ?_
    simp only [ElementaryMatrixOneTwo₂, of_apply, Matrix.add_apply]; split_ifs <;> simp
  rw [this]; abel

def ElementaryUnipotentOneTwo (y : x.K) : x.G n := unipotentGL₂ (v12 y)

theorem elementaryUnipotentOneTwo_val (y : x.K) : (ElementaryUnipotentOneTwo (n := n) y).val = elementaryMatrixOneTwo y := by rw [ElementaryUnipotentOneTwo, val_unipotentGL, elementaryMatrixOneTwo_eq]

theorem elementaryUnipotentOneTwo_add (y z : x.K) : ElementaryUnipotentOneTwo (n := n) (y + z) = ElementaryUnipotentOneTwo y * ElementaryUnipotentOneTwo z := by
  ext : 1; rw [Units.val_mul, elementaryUnipotentOneTwo_val, elementaryUnipotentOneTwo_val, elementaryUnipotentOneTwo_val, elementaryMatrixOneTwo_add]

theorem cong_elementaryMatrixOneTwo {m : ℕ} {y : x.K} (hy : ‖y‖ ≤ (SymplecticTransfer.qv x.v)⁻¹ ^ m) : SymplecticTransfer.Cong x.v m (elementaryMatrixOneTwo (n := n) y) := by
  intro i j
  rw [elementaryMatrixOneTwo_split, add_sub_cancel_left]
  simp only [ElementaryMatrixOneTwo₂, of_apply]
  split_ifs
  · exact hy
  · simpa using (pow_pos (SymplecticTransfer.inv_residueCard_pos₂ x.v) m).le

theorem b_lc (σ : Irr x n) (a : σ.V) : IsLocallyConstant (fun y : x.K => σ.π (ElementaryUnipotentOneTwo (n := n) y) a) := by
  have h1 : (1 : x.G n) ∈ {g | σ.π g a = a} := by simp
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL ((σ.smooth a).mem_nhds h1)
  have hε : 0 < (SymplecticTransfer.qv x.v)⁻¹ ^ (m + 1) := pow_pos (SymplecticTransfer.inv_residueCard_pos₂ x.v) _
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y0
  filter_upwards [Metric.ball_mem_nhds y0 hε] with y hy
  have hz : ElementaryUnipotentOneTwo (n := n) (y - y0) ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m := by
    refine SymplecticTransfer.principalCongruenceSubgroupGL_anti (Nat.le_succ m) ((SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos (Nat.succ_pos m)).2 ?_)
    rw [elementaryUnipotentOneTwo_val]
    exact cong_elementaryMatrixOneTwo (le_of_lt (by simpa [dist_eq_norm] using hy))
  have e : σ.π (ElementaryUnipotentOneTwo (n := n) (y - y0)) a = a := hm _ hz
  show σ.π (ElementaryUnipotentOneTwo y) a = σ.π (ElementaryUnipotentOneTwo y0) a
  rw [show y = y0 + (y - y0) by ring, elementaryUnipotentOneTwo_add, map_mul, Module.End.mul_apply]
  congr 1

theorem Vf_mem_whittakerModel {σ : Irr x n} {D : Ms x} {W : x.G n → ℂ} {f : x.K → ℂ} (h1 : IsLocallyConstant f)
    (h2 : HasCompactSupport f) (hW : W ∈ σ.Wh D.ψ) : FourierSmoothedWhittaker D f W ∈ σ.Wh D.ψ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  have := D.haar
  set b : x.K → σ.V := fun y => σ.π (ElementaryUnipotentOneTwo (n := n) y) a with hb
  have hblc : IsLocallyConstant b := b_lc σ a
  obtain ⟨R, hR⟩ := exists_fch_eq_zero_of_lt_norm D h1 h2
  set B := Metric.closedBall (0 : x.K) R with hB
  have hBc : IsCompact B := isCompact_closedBall 0 R
  haveI : CompactSpace B := isCompact_iff_compactSpace.1 hBc
  have hfin : (Set.range fun y : B => b y.1).Finite := (hblc.comp_continuous continuous_subtype_val).range_finite
  set T := hfin.toFinset with hT
  set s : σ.V → Set x.K := fun β => B ∩ b ⁻¹' {β} with hs_def
  have hs : ∀ β, MeasurableSet (s β) := fun β =>
    Metric.isClosed_closedBall.measurableSet.inter (hblc.isOpen_fiber β).measurableSet
  have hcont := continuous_fch D h1 h2
  have hint : ∀ β, Integrable ((s β).indicator (additiveFourierTransform D f)) D.dx := fun β =>
    ((ContinuousOn.integrableOn_compact hBc hcont.continuousOn).mono_set Set.inter_subset_left).integrable_indicator (hs β)
  set cβ : σ.V → ℂ := fun β => ∫ y, (s β).indicator (additiveFourierTransform D f) y ∂D.dx with hcβ
  refine ⟨Λ, ∑ β ∈ T, cβ β • β, hΛ, ?_⟩
  funext g
  have hpt : ∀ y, additiveFourierTransform D f y * ev (fun g => Λ (σ.π g a)) (g.val * elementaryMatrixOneTwo y) =
      ∑ β ∈ T, (s β).indicator (additiveFourierTransform D f) y * Λ (σ.π g β) := by
    intro y
    have ev_eq : ev (fun g => Λ (σ.π g a)) (g.val * elementaryMatrixOneTwo y) = Λ (σ.π g (b y)) := by
      rw [← elementaryUnipotentOneTwo_val, ← Units.val_mul, ArtinGaloisProofs.GodementJacquetCases.ev_val, map_mul, Module.End.mul_apply]
    rw [ev_eq]
    by_cases hy : y ∈ B
    · have hbT : b y ∈ T := hfin.mem_toFinset.2 ⟨⟨y, hy⟩, rfl⟩
      rw [Finset.sum_eq_single (b y)]
      · rw [Set.indicator_of_mem (show y ∈ s (b y) from ⟨hy, Set.mem_singleton _⟩)]
      · intro β _ hβ
        rw [Set.indicator_of_notMem (fun h => hβ (Set.mem_singleton_iff.1 h.2).symm), zero_mul]
      · intro h; exact absurd hbT h
    · have h0 : additiveFourierTransform D f y = 0 := hR y (by simpa [hB, Metric.mem_closedBall, dist_zero_right] using hy)
      rw [h0, zero_mul]
      symm
      refine Finset.sum_eq_zero fun β _ => ?_
      rw [Set.indicator_of_notMem (fun h => hy h.1), zero_mul]
  show FourierSmoothedWhittaker D f _ g = _
  unfold FourierSmoothedWhittaker
  change ∫ y, additiveFourierTransform D f y * ev (fun g => Λ (σ.π g a)) (g.val * elementaryMatrixOneTwo y) ∂D.dx = _
  simp only [hpt]
  rw [integral_finset_sum _ (fun β _ => (hint β).mul_const _)]
  simp only [map_sum, map_smul, smul_eq_mul, integral_mul_const, hcβ]

end ArtinGaloisProofs.ElementaryZetaIntegral
