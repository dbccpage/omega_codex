import Gln.AutomorphicForms.GeneralLinear.FiniteTemperedness.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.CartanSizeBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_coef
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

theorem mean {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (J H : Subgroup Γ) (hJ : IsCompact (J : Set Γ)) (hH : IsOpen (H : Set Γ)) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (x : ι → Γ), (∀ i, x i ∈ J) ∧ ∀ (α : Type) [AddCommMonoid α] (Φ : Γ → α), (∀ z, ∀ h ∈ H, Φ (z * h) = Φ z) →
      ∀ κ ∈ J, ∑ i, Φ (κ * x i) = ∑ i, Φ (x i) ∧ ∑ i, Φ (x i * κ) = ∑ i, Φ (x i) := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  have o : IsOpen ((H.subgroupOf J : Subgroup J) : Set J) := hH.preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen _ o
  have := Subgroup.finiteIndex_of_finite_quotient (H := H.subgroupOf J)
  set N := (H.subgroupOf J).normalCore with hN
  have : Finite (J ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  refine ⟨J ⧸ N, Fintype.ofFinite _, ⟨1⟩, fun q => (q.out : J).1, fun q => (q.out : J).2, fun α _ Φ hΦ κ hκ => ?_⟩
  have key : ∀ a : J, Φ ((a : J ⧸ N).out : J).1 = Φ a.1 := fun a => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul N a
    rw [e]
    exact hΦ _ _ (Subgroup.normalCore_le (H.subgroupOf J) h.2)
  let := Fintype.ofFinite (J ⧸ N)
  constructor
  · rw [← Equiv.sum_comp (Equiv.mulLeft ((⟨κ, hκ⟩ : J) : J ⧸ N)) fun q => Φ (q.out : J).1]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := key (⟨κ, hκ⟩ * q.out)
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at this
    exact this.symm
  · rw [← Equiv.sum_comp (Equiv.mulRight ((⟨κ, hκ⟩ : J) : J ⧸ N)) fun q => Φ (q.out : J).1]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := key (q.out * ⟨κ, hκ⟩)
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at this
    exact this.symm

theorem mean_int {Γ ι : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ] [BorelSpace Γ] [Fintype ι] (ν : Measure Γ) [ν.IsMulLeftInvariant]
    (J H : Subgroup Γ) (hJ : MeasurableSet (J : Set Γ)) (hH : IsOpen (H : Set Γ)) (x : ι → Γ) (hx : ∀ i, x i ∈ J) (Φ : Γ → ℝ≥0∞) (hΦ : ∀ z, ∀ h ∈ H, Φ (z * h) = Φ z)
    (h : ∀ κ ∈ J, ∑ i, Φ (x i * κ) = ∑ i, Φ (x i)) : (∑ i, Φ (x i)) * ν J = Fintype.card ι * ∫⁻ z in J, Φ z ∂ν := by
  have hm : Measurable Φ := by
    refine ((IsLocallyConstant.iff_eventually_eq Φ).2 fun g => ?_).continuous.measurable
    filter_upwards [(hH.preimage (continuous_const_mul g⁻¹)).mem_nhds (show g⁻¹ * g ∈ H by simp)] with y hy
    rw [← hΦ g _ hy, mul_inv_cancel_left]
  have e : ∀ i, ∫⁻ z in J, Φ (x i * z) ∂ν = ∫⁻ z in J, Φ z ∂ν := fun i => by
    rw [(measurePreserving_mul_left ν (x i)).setLIntegral_comp_emb (measurableEmbedding_mulLeft _)]
    congr 2
    ext y
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact J.mul_mem (hx i) hz, fun hy => ⟨(x i)⁻¹ * y, J.mul_mem (J.inv_mem (hx i)) hy, by simp⟩⟩
  rw [← setLIntegral_const, ← setLIntegral_congr_fun hJ h, lintegral_finsetSum (f := fun i z => Φ (x i * z)) _ fun i _ => hm.comp (measurable_const_mul (x i))]
  simp [e]

theorem mean_bd {Γ ι : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ] [BorelSpace Γ] [Fintype ι] (ν : Measure Γ) [ν.IsMulLeftInvariant]
    (J H : Subgroup Γ) (hJ : MeasurableSet (J : Set Γ)) (hH : IsOpen (H : Set Γ)) (n0 : ν J ≠ 0) (n1 : ν J ≠ ⊤) (x : ι → Γ) (hx : ∀ i, x i ∈ J)
    (hm : ∀ (α : Type) [AddCommMonoid α] (Φ : Γ → α), (∀ z, ∀ h ∈ H, Φ (z * h) = Φ z) → ∀ κ ∈ J, ∑ i, Φ (κ * x i) = ∑ i, Φ (x i) ∧ ∑ i, Φ (x i * κ) = ∑ i, Φ (x i))
    (Φ W : Γ → ℂ) (hΦ : ∀ z, ∀ h ∈ H, Φ (z * h) = Φ z) (g : Γ) (q4 : ∀ z, W (g * z) = Φ z) (B r : ℝ) (r0 : 0 ≤ r)
    (q3 : ∫⁻ z in (g * ·) '' J, ‖W z‖ₑ ∂ν ≤ ENNReal.ofReal (B * r)) : ∑ i, ‖Φ (x i)‖ ≤ Fintype.card ι * (|B| / (ν J).toReal * r) := by
  have n2 : 0 < (ν J).toReal := ENNReal.toReal_pos n0 n1
  have q1 : ∀ z, ∀ s ∈ H, ‖Φ (z * s)‖ₑ = ‖Φ z‖ₑ := fun z s hs => by rw [hΦ z s hs]
  have q2 := mean_int ν J H hJ hH x hx (fun z => ‖Φ z‖ₑ) q1 fun κ hκ => (hm _ (fun z => ‖Φ z‖ₑ) q1 κ hκ).2
  rw [← (measurePreserving_mul_left ν g).setLIntegral_comp_emb (measurableEmbedding_mulLeft _)] at q3
  simp only [q4] at q3
  have q5 := q2.le.trans (mul_le_mul_right (q3.trans (ENNReal.ofReal_le_ofReal (q := |B| * r) (mul_le_mul_of_nonneg_right (le_abs_self _) r0))) _)
  simp only [← ofReal_norm_eq_enorm] at q5
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), ← ENNReal.ofReal_toReal n1, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), ← le_div_iff₀ n2] at q5
  refine q5.trans (le_of_eq ?_)
  ring

theorem fin_bd {X ι : Type} [Fintype ι] [Nonempty ι] (a : X →₀ ℂ) (c : ℂ) (F : X → ι → ℂ) (B : X → ℝ) (r : ℝ) (e : Fintype.card ι * c = ∑ y ∈ a.support, a y * ∑ i, F y i)
    (e4 : ∀ y, ∑ i, ‖F y i‖ ≤ Fintype.card ι * (B y * r)) : ‖c‖ ≤ (∑ y ∈ a.support, ‖a y‖ * B y) * r := by
  have N0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ N0
  have e5 : (Fintype.card ι : ℝ) * ‖c‖ = ‖(Fintype.card ι : ℂ) * c‖ := by simp
  rw [e5, e, Finset.sum_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (e4 y)) (norm_nonneg _)).trans (le_of_eq ?_)
  ring

theorem exists_linear_functional_of_relations {Γ X : Type} (R : Γ → X → ℂ) (c : Γ → ℂ) (h : ∀ μ : Γ →₀ ℂ, (μ.sum fun x a => a • R x) = 0 → μ.sum (fun x a => a * c x) = 0) :
    ∃ l : (X → ℂ) →ₗ[ℂ] ℂ, ∀ x, l (R x) = c x := by
  have : Finsupp.linearCombination ℂ c ∈ LinearMap.range (Finsupp.linearCombination ℂ R).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact h
  obtain ⟨l, hl⟩ := this
  exact ⟨l, fun x => by simpa using LinearMap.congr_fun hl (Finsupp.single x 1)⟩

theorem exists_finsupp_evaluation_sum {V X : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (W : V →ₗ[ℂ] X → ℂ) (hW : ∀ u, u ≠ 0 → W u ≠ 0) (l : V →ₗ[ℂ] ℂ) :
    ∃ a : X →₀ ℂ, ∀ u, l u = ∑ y ∈ a.support, a y * W u y := by
  have := Submodule.span_eq_top_of_ne_zero (s := Set.range fun y : X => (LinearMap.proj y).comp W) fun u hu => by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 (hW u hu)
    exact ⟨_, ⟨y, rfl⟩, hy⟩
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (this ▸ Submodule.mem_top (x := l))
  exact ⟨a, fun u => by rw [← ha]; simp [Finsupp.sum]⟩

theorem kl_small {K : Type} [NormedField K] [ProperSpace K] {n : ℕ} (nt : ∃ a : K, 1 < ‖a‖) (U : Set (GL (Fin n) K)) (hU : U ∈ 𝓝 1) :
    ∃ t : Kˣ, ∀ κ : GL (Fin n) K, (∀ a b, ‖(κ.val - 1) a b‖ ≤ ‖t.val‖) → κ ∈ U := by
  obtain ⟨ε, ε0, hε⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (MatrixIwasawaIntegration.emb.isOpenMap.image_mem_nhds hU)
  obtain ⟨a, ha⟩ := nt
  have a0 : a ≠ 0 := by rintro rfl; norm_num at ha
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one ε0 (inv_lt_one_of_one_lt₀ ha)
  refine ⟨Units.mk0 (a⁻¹ ^ j) (by simp [a0]), fun κ h => ?_⟩
  have : MatrixIwasawaIntegration.e κ ∈ Metric.closedBall (MatrixIwasawaIntegration.e 1) ε :=
    mem_closedBall_iff_norm.2 ((pi_norm_le_iff_of_nonneg ε0.le).2 fun i => (pi_norm_le_iff_of_nonneg ε0.le).2 fun j' =>
      (h i j').trans (by simpa using hj.le))
  obtain ⟨g, hg, e⟩ := hε this
  exact MatrixIwasawaIntegration.emb.injective e ▸ hg

end GeneralLinearForms.Proofs₂.FiniteTemperedness_coef
