import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.OrbitIntegration
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.InducedSpectrum

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArthurParameters.Spectrum.Induce
open MeasureTheory Filter Topology Arithmetic
open scoped ENNReal NNReal Pointwise
variable {A G H : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [SecondCountableTopology A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

structure IsFactor (π : A →* G) (χ : G →* A) (R : Subgroup A) (P : Subgroup G) : Prop where
  continuous : Continuous π
  continuous' : Continuous χ
  proj (a) : χ (π a) = a
  commute {g} : χ g = 1 → ∀ a, Commute g (π a)
  up (ρ : R) : π ρ ∈ P
  down (ρ : P) : χ ρ ∈ R

variable {π : A →* G} {χ : G →* A} {J R : Subgroup A} {P : Subgroup G}

theorem IsFactor.exists_away (h : IsFactor π χ R P) : ∃ aw : G →* G, ∀ g, aw g = (π (χ g))⁻¹ * g :=
  ⟨.mk' (fun g => (π (χ g))⁻¹ * g) fun a b => by
    rw [(h.commute (g := (π (χ a))⁻¹ * a) (by simp [h.proj]) (χ b)).inv_right.left_comm]
    simp [mul_assoc], fun _ => rfl⟩

variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem IsFactor.exists_density (h : IsFactor π χ R P) (closed : IsClosed (P : Set G)) (cJ : IsCompact (J : Set A)) (oJ : IsOpen (J : Set A))
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (ν : Measure P) [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν] :
    ∃ (d : G → ℝ≥0∞) (κ : _), κ ≠ 0 ∧ κ ≠ ⊤ ∧ Measurable d ∧ (∀ g, d g ≠ ⊤) ∧ (∀ a g, d (π a * g) = d g) ∧ (∀ g (ρ : P), d (g * ρ) = d g) ∧
      ∀ z, ∃ V, MeasurableSet V ∧ μ V = κ ∧ (∀ g ∈ V, χ g * z ∈ J) ∧ ∀ S : Finset (A ⧸ J), (fun k => ↑(k * z)) '' (R ⊓ J : Subgroup A) = (S : Set (A ⧸ J)) →
        (∀ ρ ∈ R, z⁻¹ * ρ * z ∈ J → ρ ∈ J) → ∀ g, cell J R z = cell J R (χ g⁻¹) → d g = S.card * ν {ρ | g * ρ.1⁻¹ ∈ V} := by
  have : LocallyCompactSpace P := closed.locallyCompactSpace
  have : SecondCountableTopology P := inferInstanceAs (SecondCountableTopology (P : Set G))
  obtain ⟨aw, e⟩ := h.exists_away
  have cπ := h.continuous
  have cχ := h.continuous'
  have ca : Continuous aw := by rw [funext e]; fun_prop
  have kill (a) : aw (π a) = 1 := by simp [e, h.proj]
  obtain ⟨Z, cZ, near⟩ := exists_compact_mem_nhds (1 : G)
  let Y := {g | aw g ∈ Z ∧ χ g ∈ J}
  have mY : MeasurableSet Y := (ca.measurable cZ.measurableSet).inter (oJ.preimage cχ).measurableSet
  have sub : Y ⊆ π '' J * Z := fun g p => ⟨_, ⟨_, p.2, rfl⟩, _, p.1, by simp [e]⟩
  have cY := (cJ.image cπ).mul cZ
  have idem (g) : aw (aw g) = aw g := (congrArg aw (e g)).trans (by simp [kill])
  have zero (g) : χ (aw g) = 1 := by simp [e, h.proj]
  have right (V : Set G) (g) (σ : P) : ν {ρ | g * σ * ρ.1⁻¹ ∈ V} = ν {ρ | g * ρ.1⁻¹ ∈ V} :=
    (measure_preimage_mul_right ν σ _).symm.trans (by simp [mul_assoc])
  refine ⟨fun g => ν {ρ | aw g * ρ.1⁻¹ ∈ Y}, μ Y, (μ.measure_pos_of_mem_nhds (inter_mem (ca.tendsto' 1 1 (map_one _) near)
    (cχ.tendsto' 1 1 (map_one _) (oJ.mem_nhds J.one_mem)))).ne', measure_ne_top_of_subset sub cY.measure_ne_top,
    measurable_measure_prodMk_left (mY.preimage (f := fun p : G × P => aw p.1 * p.2.1⁻¹) (by fun_prop)), fun g => ?_, by simp [kill], fun g σ => ?_,
    fun z => ⟨(· * π z) ⁻¹' Y, measurable_mul_const _ mY, measure_preimage_mul_right .., fun g p => by simpa [h.proj] using p.2, fun S eq le g c => ?_⟩⟩
  · exact measure_ne_top_of_subset (fun ρ p => by exact ⟨_, sub p, by simp⟩)
      (closed.isClosedEmbedding_subtypeVal.isCompact_preimage (cY.image (f := (·⁻¹ * aw g)) (by fun_prop))).measure_ne_top
  · simpa using right Y (aw g) ⟨aw σ, e σ ▸ mul_mem (inv_mem (h.up ⟨_, h.down σ⟩)) σ.2⟩
  let T (y : A ⧸ J) : Set P := {ρ | aw (g * ρ.1⁻¹) ∈ Z ∧ χ ρ • y = z}
  have Teq (y : A) : T y = {ρ | aw g * π y⁻¹ * ρ.1⁻¹ ∈ (· * π z) ⁻¹' Y} := by simp [T, Y, idem, kill, zero, h.proj, QuotientGroup.eq]
  have inv (σ : R) (y) : ν (T (σ.1 • y)) = ν (T y) := .trans (by simp [T, kill, h.proj, mul_smul]) (measure_preimage_mul_right ν ⟨_, h.up σ⟩ _)
  have union : {ρ : P | aw g * ρ.1⁻¹ ∈ Y} = ⋃ y ∈ S, T y := by
    ext ρ
    simp only [Y, T, Set.mem_ofPred_eq, map_mul, idem, zero, one_mul, map_inv χ, inv_mem_iff, Set.mem_iUnion, ← S.mem_coe, ← eq]
    refine ⟨fun p => ⟨_, ⟨_, inv_mem (x := χ ρ) ⟨h.down ρ, p.2⟩, rfl⟩, p.1, by simp⟩, ?_⟩
    rintro ⟨_, ⟨k, q, rfl⟩, p, f⟩
    exact ⟨p, (J.mul_mem_cancel_right q.2).1 (le _ (mul_mem (h.down ρ) q.1) (by simpa [mul_assoc] using QuotientGroup.eq.1 f.symm))⟩
  obtain ⟨σ, p, k, q, c⟩ := (DoubleCoset.eq ..).1 c
  beta_reduce
  rw [union, measure_biUnion_finset (fun a _ b _ ne => Set.disjoint_left.2 fun ρ p q => ne (smul_left_cancel _ (p.2.trans q.2.symm)))
    (QuotientGroup.forall_mk.2 fun y _ => Teq y ▸ (measurable_mul_const _ mY).preimage (by fun_prop)), ← nsmul_eq_mul]
  refine Finset.sum_eq_card_nsmul fun y m => ?_
  obtain ⟨j, r, rfl⟩ := eq.ge m
  refine (inv ⟨j, r.1⟩ z).trans ((inv ⟨σ, p⟩ z).symm.trans ?_)
  rw [show σ • (z : A ⧸ J) = χ g⁻¹ by rw [c, QuotientGroup.mk_mul_of_mem _ q]; rfl, Teq, (h.commute (zero g) _).eq, e]
  simp

variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup G} {Δ : Subgroup H} [DiscreteTopology Γ] [DiscreteTopology Δ] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
  [MeasurableSpace (H ⧸ Δ)] [BorelSpace (H ⧸ Δ)] {pr : P →* H} {τ : R →* H}
  (h : IsFactor π χ R P) (closed : IsClosed (P : Set G)) (S : IsSplit (Γ.subgroupOf P) Δ pr) (hτ : ∀ ρ, τ ρ = pr ⟨_, h.up ρ⟩)
  (sep : ∀ γ ∈ Γ, (π (χ γ))⁻¹ * γ ∈ P → γ ∈ P)
include closed S hτ sep

theorem IsFactor.exists_coordinates : ∃ (θ : G → G) (η : G → H), Measurable θ ∧ Measurable η ∧ (∀ a g, θ (π a * g) = θ g ∧ η (π a * g) = η g) ∧
    (∀ g, ∀ γ ∈ Γ, θ (g * γ) = θ g ↔ γ ∈ Γ ⊓ P) ∧ ∀ g (ρ : P), τ ⟨_, h.down ρ⟩ * η (g * ρ) = η g * pr ρ := by
  obtain ⟨aw, e⟩ := h.exists_away
  have ca : Continuous aw := funext e ▸ (h.continuous.comp h.continuous').inv.mul continuous_id
  have kill (a) : aw (π a) = 1 := by simp [e, h.proj]
  have idem (g) : aw (aw g) = aw g := (congrArg aw (e g)).trans (by simp [kill])
  have mem (ρ : P) : aw ρ ∈ P := e ρ ▸ mul_mem (inv_mem (h.up ⟨_, h.down ρ⟩)) ρ.2
  obtain ⟨r, mr, mul⟩ := exists_retraction closed
  replace mul (g) (ρ : P) := mul (aw g) ⟨_, mem ρ⟩
  refine ⟨fun g => aw g * (r (aw g)).1⁻¹, fun g => pr ⟨_, mem (r (aw g))⟩, by fun_prop, S.continuous.measurable.comp (by fun_prop), by simp [kill],
    fun g γ p => ⟨fun f => ⟨p, sep γ p ?_⟩, fun q => by simp [mul g ⟨γ, q.2⟩, mul_assoc]⟩, fun g ρ => ?_⟩
  · simp only [map_mul, mul_assoc, mul_right_inj] at f
    rw [← e, mul_inv_eq_iff_eq_mul.1 f]
    exact ((r _)⁻¹ * r _).2
  · rw [hτ, ← map_mul, ← map_mul]
    refine congrArg pr (Subtype.ext ?_)
    simp only [map_mul, mul, Subgroup.coe_mul, idem]
    rw [← (h.commute (by simp [e, h.proj]) _).left_comm, e ρ, mul_inv_cancel_left]

theorem IsFactor.exists_norm (cJ : IsCompact (J : Set A)) (oJ : IsOpen (J : Set A))
    (μ : Measure (G ⧸ Γ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G _ μ] [(lift μ).IsMulRightInvariant]
    (m : Measure (H ⧸ Δ)) [IsProbabilityMeasure m] [SMulInvariantMeasure H _ m] :
    ∃ 𝒩 : (A → H ⧸ Δ → ℂ) → ℝ≥0∞, (∀ F F', (∀ x η, ‖F x η‖ₑ ≤ ‖F' x η‖ₑ) → 𝒩 F ≤ 𝒩 F') ∧
      (∀ ℓ c, IsFinite ℓ → NormLe J π μ ℓ c → ∀ F, IsInduced J R τ F → 𝒩 (fun x η => conv ℓ (F · η) x) ≤ c ^ 2 * 𝒩 F) ∧
      ∀ z n, n ≠ 0 → ((fun k : A => (↑(k * z) : A ⧸ J)) '' (R ⊓ J : Subgroup A)).ncard = n → (∀ ρ ∈ R, z⁻¹ * ρ * z ∈ J → ρ ∈ J) →
        ∀ F, IsInduced J R τ F → (∀ x η, cell J R x ≠ cell J R z → F x η = 0) → 𝒩 F = n * ∫⁻ η, ‖F z η‖ₑ ^ 2 ∂m := by
  obtain ⟨w, hw⟩ := exists_weight (Λ := Γ ⊓ P) (Subgroup.isClosed_of_discreteTopology.inter closed)
  obtain ⟨ν, _, _, unfold⟩ := S.exists_unfolding m closed (lift μ) hw
  obtain ⟨d, κ, pos, fin, md, top, left, right, sets⟩ := h.exists_density closed cJ oJ (lift μ) ν
  obtain ⟨θ, η, mθ, mη, inv, apart, mul⟩ := h.exists_coordinates closed S hτ sep
  have meas {F : A → H ⧸ Δ → ℂ} (i : IsInduced J R τ F) : Measurable fun g => F (χ g⁻¹) (η g) := by
    have := QuotientGroup.discreteTopology oJ
    have : Countable (A ⧸ J) := countable_of_Lindelof_of_discrete
    borelize (A ⧸ J)
    convert (measurable_from_prod_countable_right (f := fun p : (A ⧸ J) × _ => F p.1.out p.2) fun x => i.1 x.out).comp
      ((QuotientGroup.continuous_mk.comp (h.continuous'.comp continuous_inv)).measurable.prodMk (QuotientGroup.continuous_mk.measurable.comp mη))
    exact (apply_out (f := (F · _)) (i.right _ _)).symm
  have move {F : A → H ⧸ Δ → ℂ} (i : IsInduced J R τ F) (g) (ρ : P) : F (χ (g * ρ)⁻¹) (η (g * ρ)) = F (χ g⁻¹) (η g • (pr ρ : H ⧸ Δ)) := by
    simpa [mul] using (i.left ⟨_, h.down ρ⟩ (χ (g * ρ)⁻¹) (η (g * ρ))).symm
  refine ⟨fun F => (∫⁻ g, w g * ‖F (χ g⁻¹) (η g)‖ₑ ^ 2 * d g ∂lift μ) / κ, fun F F' le => by beta_reduce; gcongr; exact le _ _,
    fun ℓ c ⟨I, _, z, y, e⟩ le F i => ?_, fun z n ne card le F i supp => ?_⟩
  · obtain ⟨s, ms, sq⟩ : ∃ s : ℝ≥0∞ → ℂ, Measurable s ∧ ∀ g, ‖s (d g)‖ₑ ^ 2 = d g := ⟨fun x => √x.toReal, by fun_prop, fun g => by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]; simp [top]⟩
    beta_reduce
    rw [← mul_div_assoc]
    gcongr ?_ / _
    have := lintegral_cover_le (J := J.map π) μ (cJ.image h.continuous) inf_le_left hw z (fun i => π (y i)⁻¹) (c := c ^ 2)
      (fun φ p q => by simpa only [act, e] using le φ ⟨p, fun k r => q _ ⟨k, r, rfl⟩⟩) mθ (Set.forall_mem_image.2 fun k _ g => (inv k g).1)
      (fun _ g => (inv _ g).1) apart (Φ := fun g => F (χ g⁻¹) (η g) * s (d g)) ((meas i).mul (ms.comp md))
      (Set.forall_mem_image.2 fun k p g => by simp [inv, left, h.proj, i.right _ _ _ (J.inv_mem p)]) fun g γ p => by
        rw [move i g ⟨γ, p.2⟩, right g ⟨γ, p.2⟩]
        simp [S.map_mem ⟨γ, p.2⟩ p.1]
    simp only [mul_inv_rev, inv, left, ← mul_assoc, ← Finset.sum_mul, enorm_mul, mul_pow, sq] at this
    simpa [conv, e, h.proj] using this
  obtain ⟨V, mV, vol, mem, count⟩ := sets z
  obtain ⟨T, e⟩ := (Set.finite_of_ncard_ne_zero (card ▸ ne)).exists_finset_coe
  rw [← e, Set.ncard_coe_finset] at card
  beta_reduce
  rw [eq_comm, ENNReal.eq_div_iff pos fin, mul_comm, mul_assoc, ← vol, ← unfold _ V _ ((meas i).enorm.pow_const 2) mV fun g p => ?_,
    ← lintegral_const_mul' _ _ (by simp)]
  · refine lintegral_congr fun g => ?_
    by_cases c : cell J R (χ g⁻¹) = cell J R z
    · rw [count T e.symm le g c.symm, card, mul_left_comm]
    · simp [-map_inv, supp _ _ c]
  · refine ⟨fun x => ‖F z (η g • x)‖ₑ ^ 2, ((i.1 z).comp (measurable_const_smul _)).enorm.pow_const 2,
      (measurePreserving_smul (η g) m).lintegral_comp ((i.1 z).enorm.pow_const 2), fun ρ => ?_⟩
    rw [move i]
    exact congrArg (‖·‖ₑ ^ 2) ((i.right _ _ _ (mem g p)).symm.trans (by simp))

end ArthurParameters.Spectrum.Induce
