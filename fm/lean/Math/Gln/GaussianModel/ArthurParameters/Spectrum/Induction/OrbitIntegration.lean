import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.BurgerLiSarnak
import Gln.GaussianModel.ArthurParameters.Spectrum.Reductive.FibreIntegral

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArthurParameters.Spectrum.Induce
open MeasureTheory Filter Topology
open scoped ENNReal NNReal Pointwise
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

structure IsSplit (Λ : Subgroup G) (Δ : Subgroup H) (pr : G →* H) : Prop where
  continuous : Continuous pr
  map_mem : ∀ γ ∈ Λ, pr γ ∈ Δ
  split : ∃ j : H →* G, Continuous j ∧ (∀ h, pr (j h) = h) ∧ ∀ γ ∈ Δ, j γ ∈ Λ
  cocompact : ∃ Z, IsCompact Z ∧ ∀ u, pr u = 1 → ∃ γ ∈ Λ, u * γ ∈ Z
  perfect (χ : H →* ℝ≥0) (h) : χ h = 1

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup G} {Δ : Subgroup H} [DiscreteTopology Γ] [DiscreteTopology Δ] [MeasurableSpace (H ⧸ Δ)] [BorelSpace (H ⧸ Δ)]
  (m : Measure (H ⧸ Δ)) [IsProbabilityMeasure m] [SMulInvariantMeasure H _ m]

theorem eq_smul_of_invariant (m' : Measure (H ⧸ Δ)) [SigmaFinite m'] [SMulInvariantMeasure H _ m'] : m' = m' .univ • m := by
  have key {F F'} := lintegral_le_of_fibres (Measure.haar (G := H)).inv (Measure.haar (G := H)).inv m m' (φ := .id H) (τ := 1) (j := id) (F := F) (F' := F')
    measurable_id measurable_const measurable_id (by simp) (by simp) (by simp)
  ext s ms
  have i : Measurable (s.indicator (1 : H ⧸ Δ → ℝ≥0∞)) := measurable_one.indicator ms
  simpa [ms, mul_comm] using le_antisymm (key i (measurable_const (a := m s)) (by simp [ms])) (key measurable_const i (by simp [ms]))

theorem IsSplit.exists_haar {pr : G →* H} (S : IsSplit Γ Δ pr) : ∃ ν : Measure G, ν.IsMulRightInvariant ∧ IsFiniteMeasureOnCompacts ν ∧
    ∀ w, IsWeight Γ w → ∀ ψ : H ⧸ Δ → ℝ≥0∞, Measurable ψ → ∫⁻ g, w g * ψ (pr g) ∂ν = ∫⁻ η, ψ η ∂m := by
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have : IsClosed (Δ : Set H) := Subgroup.isClosed_of_discreteTopology
  obtain ⟨j, cj, sec, mem⟩ := S.split
  obtain ⟨Z, cZ, cover⟩ := S.cocompact
  obtain ⟨w₀, h₀⟩ := exists_weight (Subgroup.isClosed_of_discreteTopology (U := Γ))
  let ν := (Measure.haar (G := G)).inv
  have left (h) (f : G → ℝ≥0∞) : ∫⁻ g, f (j h * g) ∂ν = ∫⁻ g, f g ∂ν := by
    have e := Measure.map_right_mul_eq_modularCharacterFun_smul .haar (j h⁻¹)
    rw [show Measure.modularCharacterFun (j h⁻¹) = 1 from S.perfect (Measure.modularCharacter.comp j) _, one_smul] at e
    refine (lintegral_map_equiv _ (.inv G)).trans (.trans ?_ (lintegral_map_equiv _ (.inv G)).symm)
    conv_rhs => rw [← e]
    exact .trans (by simp) (lintegral_map_equiv _ (.mulRight (j h⁻¹))).symm
  have mp : Measurable fun g => (pr g : H ⧸ Δ) := (QuotientGroup.continuous_mk.comp S.continuous).measurable
  obtain ⟨m', eq⟩ : ∃ m', ∀ w, IsWeight Γ w → ∀ ψ : H ⧸ Δ → ℝ≥0∞, Measurable ψ → ∫⁻ g, w g * ψ (pr g) ∂ν = ∫⁻ η, ψ η ∂m' := by
    refine ⟨(ν.withDensity w₀).map fun g => (pr g : H ⧸ Δ), fun w h ψ q => ?_⟩
    rw [lintegral_map q mp, lintegral_withDensity_eq_lintegral_mul _ h₀.1 (by exact q.comp mp), ← h₀.lintegral ν (by exact h.1.mul (q.comp mp))]
    simp [fun x (γ : Γ) => QuotientGroup.mk_mul_of_mem x (S.map_mem γ γ.2), ENNReal.tsum_mul_right, h.sum]
  have : SMulInvariantMeasure H _ m' := ⟨fun h s ms => by
    rw [← lintegral_indicator_one ms, ← eq _ h₀ _ (measurable_one.indicator ms), ← left h, ← lintegral_indicator_one (measurable_const_smul h ms),
      ← eq (fun g => w₀ (j h * g)) ⟨h₀.1.comp (measurable_const_mul _), by simp [← mul_assoc, h₀.sum]⟩ _ (measurable_one.indicator (measurable_const_smul h ms))]
    simp only [map_mul, sec]
    rfl⟩
  have : IsLocallyFiniteMeasure m' := ⟨Quotient.ind fun x => by
    obtain ⟨K, cK, near⟩ := exists_compact_mem_nhds x
    have c := (cK.image cj).mul cZ
    have ms := (cK.image (QuotientGroup.continuous_mk (N := Δ))).measurableSet
    refine ⟨_, QuotientGroup.isOpenMap_coe.image_mem_nhds near, lt_of_le_of_lt ?_ (c.measure_lt_top (μ := ν))⟩
    rw [← lintegral_indicator_one ms, ← eq _ h₀ _ (measurable_one.indicator ms), ← lintegral_indicator_one c.measurableSet,
      ← h₀.lintegral ν (measurable_one.indicator c.measurableSet)]
    refine lintegral_mono fun g => mul_le_mul' le_rfl (Set.indicator_apply_le' (fun ⟨k, p, e⟩ => ?_) (by simp))
    obtain ⟨γ, q, z⟩ := cover (j k⁻¹ * g * j ((pr g)⁻¹ * k)) (by simp [sec, mul_assoc])
    refine le_trans ?_ (ENNReal.le_tsum (⟨_, mul_mem (mem _ (QuotientGroup.eq.1 e.symm)) q⟩ : Γ))
    exact (Set.indicator_of_mem (by exact ⟨_, ⟨k, p, rfl⟩, _, z, by simp [mul_assoc]⟩) (1 : G → ℝ≥0∞)).ge⟩
  have e := eq_smul_of_invariant m m'
  generalize m' .univ = κ at e
  subst e
  have fin : κ ≠ ⊤ := by
    have := Arithmetic.isOpenPosMeasure m
    obtain ⟨s, near, lt⟩ := (κ • m).finiteAt_nhds (1 : H)
    exact (ENNReal.lt_top_of_mul_ne_top_left lt.ne (m.measure_pos_of_mem_nhds near).ne').ne
  have pos : κ ≠ 0 := fun z => by
    have zero : w₀ =ᵐ[ν] 0 := (lintegral_eq_zero_iff h₀.1).1 (by simpa [z] using eq _ h₀ 1 measurable_one)
    have := (h₀.lintegral ν measurable_one).symm.trans (lintegral_eq_zero_of_ae_eq_zero (zero.mono fun g e => mul_eq_zero_of_left e _))
    simp [NeZero.ne ν] at this
  refine ⟨κ⁻¹ • ν, inferInstance, .smul _ (by simpa), fun w h ψ q => ?_⟩
  simp [eq w h ψ q, ENNReal.inv_mul_cancel_left pos fin]

theorem IsSplit.exists_unfolding {P : Subgroup G} {pr : P →* H} (S : IsSplit (Γ.subgroupOf P) Δ pr) (closed : IsClosed (P : Set G))
    (μ : Measure G) [SFinite μ] [μ.IsMulRightInvariant] {w} (h : IsWeight (Γ ⊓ P) w) :
    ∃ ν : Measure P, ν.IsMulRightInvariant ∧ IsFiniteMeasureOnCompacts ν ∧ ∀ (F : G → ℝ≥0∞) (V : Set G) c, Measurable F → MeasurableSet V →
      (∀ g ∈ V, ∃ ψ, Measurable ψ ∧ ∫⁻ η, ψ η ∂m = c ∧ ∀ ρ : P, F (g * ρ) = ψ (pr ρ)) → ∫⁻ g, w g * F g * ν {ρ | g * ρ.1⁻¹ ∈ V} ∂μ = c * μ V := by
  have : LocallyCompactSpace P := closed.locallyCompactSpace
  have : SecondCountableTopology P := inferInstanceAs (SecondCountableTopology (P : Set G))
  let e : Γ.subgroupOf P ≃ (Γ ⊓ P :) := ⟨fun γ => ⟨γ, γ.2, γ.1.2⟩, fun γ => ⟨⟨γ, γ.2.2⟩, γ.2.1⟩, fun _ => rfl, fun _ => rfl⟩
  have : DiscreteTopology (Γ.subgroupOf P) := DiscreteTopology.preimage_of_continuous_injective (Γ : Set G) continuous_subtype_val Subtype.val_injective
  obtain ⟨ν, _, _, eq⟩ := S.exists_haar m
  refine ⟨ν, ‹_›, ‹_›, fun F V c mF mV fibre => ?_⟩
  have mw := h.1
  have mi : Measurable (V.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator mV
  calc _ = ∫⁻ g, ∫⁻ ρ, w g * F g * V.indicator 1 (g * ρ.1⁻¹) ∂ν ∂μ := lintegral_congr fun g => by
        rw [lintegral_const_mul _ (by fun_prop)]
        exact congrArg _ (lintegral_indicator_one (mV.preimage (f := fun ρ : P => g * ρ.1⁻¹) (by fun_prop))).symm
    _ = ∫⁻ g, ∫⁻ ρ, w (g * ρ.1) * F (g * ρ.1) * V.indicator 1 g ∂ν ∂μ := by
        rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop)), lintegral_lintegral_swap (μ := μ) (Measurable.aemeasurable (by fun_prop))]
        exact lintegral_congr fun ρ => (lintegral_mul_right_eq_self _ ρ.1).symm.trans (by simp)
    _ = _ := by
        rw [← lintegral_indicator_const mV]
        refine lintegral_congr fun g => ?_
        by_cases p : g ∈ V; swap; · simp [p]
        obtain ⟨ψ, q, rfl, f⟩ := fibre g p
        simpa [p, f] using eq (fun ρ => w (g * ρ)) ⟨by fun_prop, fun ρ => .trans (by simp [mul_assoc, e]) ((e.tsum_eq _).trans (h.sum (g * ρ)))⟩ ψ q

end ArthurParameters.Spectrum.Induce
