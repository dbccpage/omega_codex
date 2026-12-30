import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.ShortVectorsInLattices
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient

open scoped Matrix Topology NNReal ENNReal
open MeasureTheory Module Set
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.AdelicTopologyLemmas

theorem minkowski_lattice_and_dual {V ι : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (v : Basis ι ℝ V) (β : LinearMap.BilinForm ℝ V) : ∃ K : Set V, IsCompact K ∧
    ∀ p q : ι → V, (∀ k l, β (p k) (q l) = if k = l then 1 else 0) → ∃ (m : ℤ) (z z' : ι → ℤ), z ≠ 0 ∧ z' ≠ 0 ∧
      (2 : ℝ) ^ m • ∑ k, z k • p k ∈ K ∧ (2 : ℝ) ^ (-m) • ∑ k, z' k • q k ∈ K := by
  have := Module.Finite.of_basis v
  set c := |(β.toMatrix v).det|⁻¹ with hc
  have c0 : 0 ≤ c := by positivity
  refine ⟨v.equivFunL ⁻¹' Metric.closedBall 0 (3 + c),
    v.equivFunL.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _), fun p q h => ?_⟩
  let P : Matrix ι ι ℝ := Matrix.of fun k j => v.repr (p k) j
  let Q : Matrix ι ι ℝ := Matrix.of fun k j => v.repr (q k) j
  have e : P * β.toMatrix v * Qᵀ = 1 := by
    ext k l
    rw [Matrix.one_apply, ← h, ← v.sum_repr (p k), ← v.sum_repr (q l)]
    simp only [Matrix.mul_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, P, Q,
      Matrix.of_apply, Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e' := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at e'
  have p0 : P.det ≠ 0 := fun a => by simp [a] at e'
  have q0 : Q.det ≠ 0 := fun a => by simp [a] at e'
  have g0 : (β.toMatrix v).det ≠ 0 := fun a => by simp [a] at e'
  have d0 : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  obtain ⟨m, h1, h2⟩ := exists_mem_Ico_zpow (abs_pos.2 p0) (one_lt_pow₀ (one_lt_two (α := ℝ)) d0)
  have pw : ∀ m : ℤ, ((2 : ℝ) ^ m) ^ Fintype.card ι = (2 ^ Fintype.card ι) ^ m := fun m => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  set t : ℝ := 2 ^ Fintype.card ι
  have t0 : 0 < t := by positivity
  have key : ∀ (p : ι → V) (s : ℝ), s ≠ 0 → (Matrix.of fun k j => v.repr (p k) j).det ≠ 0 →
      |s ^ Fintype.card ι * (Matrix.of fun k j => v.repr (p k) j).det| < (3 + c) ^ Fintype.card ι →
      ∃ z : ι → ℤ, z ≠ 0 ∧ s • ∑ k, z k • p k ∈ v.equivFunL ⁻¹' Metric.closedBall 0 (3 + c) := by
    intro p s s0 a b
    obtain ⟨z, z0, hz⟩ := DefiniteUnitaryGroup.minkowski_exists_ne_zero_lattice_point_mem_cube (s • Matrix.of fun k j => v.repr (p k) j)
      (by rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ s0) a) (r := 3 + c) (by linarith)
      (by rwa [Matrix.det_smul])
    refine ⟨z, z0, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => ?_)⟩
    refine le_of_eq_of_le (congrArg abs ?_) (hz j).le
    simp [Finset.mul_sum, mul_left_comm]
  obtain ⟨z, z0, hz⟩ := key p (2 ^ (-m)) (by positivity) p0 (by
    rw [pw, abs_mul, abs_of_pos (zpow_pos t0 _), zpow_neg, inv_mul_lt_iff₀ (zpow_pos t0 _)]
    refine h2.trans_le ?_
    rw [zpow_add_one₀ t0.ne']
    gcongr
    exact pow_le_pow_left₀ zero_le_two (by linarith) _)
  obtain ⟨z', z0', hz'⟩ := key q (2 ^ m) (by positivity) q0 (by
    rw [pw, abs_mul, abs_of_pos (zpow_pos t0 _)]
    have : |P.det| * |Q.det| = c := by
      rw [hc, ← abs_mul, ← abs_inv]; congr 1
      exact eq_inv_of_mul_eq_one_left (by rw [← e']; ring)
    calc _ ≤ |P.det| * |Q.det| := by gcongr
      _ < 3 + c := by linarith
      _ ≤ _ := le_self_pow₀ (by linarith) d0)
  exact ⟨-m, z, z', z0, z0', hz, by rwa [neg_neg]⟩

theorem dualB {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ V)
    (β : LinearMap.BilinForm ℚ V) (hβ : β.Nondegenerate) (L : Submodule ℤ V) (fg : L.FG)
    (hs : ∀ y, ∃ M : ℕ, 0 < M ∧ M • y ∈ L) : ∃ u' u : ι → V, (∀ k, u k ∈ L) ∧
    (∀ k l, β (u' k) (u l) = if k = l then 1 else 0) ∧ ∀ k, ∀ x ∈ L, ∃ a : ℤ, β (u' k) x = a := by
  have := Module.Finite.of_basis b
  have lat : Submodule.IsLattice ℚ L := ⟨fg, eq_top_iff.2 fun y _ => by
    obtain ⟨M, hM, h⟩ := hs y
    have := Submodule.smul_mem _ (M : ℚ)⁻¹ (Submodule.subset_span (R := ℚ) h)
    rwa [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)] at this⟩
  let v₀ := Module.Free.chooseBasis ℤ L
  let v := v₀.reindex ((v₀.extendOfIsLattice ℚ).indexEquiv b)
  let u := v.extendOfIsLattice ℚ
  have hu : ∀ i, u i = v i := v.extendOfIsLattice_apply ℚ
  have h : ∀ k l, β (β.dualBasis hβ u k) (u l) = if k = l then 1 else 0 := fun k l => by
    rw [LinearMap.BilinForm.apply_dualBasis_left]; simp [eq_comm]
  refine ⟨β.dualBasis hβ u, u, fun k => hu k ▸ (v k).2, h, fun k x hx => ⟨v.repr ⟨x, hx⟩ k, ?_⟩⟩
  have : x = ∑ k, ((v.repr ⟨x, hx⟩ k : ℤ) : ℚ) • u k := by
    have := congrArg Subtype.val (v.sum_repr ⟨x, hx⟩).symm
    simpa only [hu, Submodule.coe_sum, Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul] using this
  conv_lhs => rw [this]
  simp only [map_sum, map_smul, h]
  simp

variable {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [MeasurableSpace U]
  [BorelSpace U] [SecondCountableTopology U] [T2Space U] [LocallyCompactSpace U]
theorem exists_fd (Γ' : Subgroup U) [Countable Γ'] [DiscreteTopology Γ'] {Q : Set U} (hQ : MeasurableSet Q)
    (hc : ∀ u, ∃ γ ∈ Γ', γ * u ∈ Q) :
    ∃ E : Set U, MeasurableSet E ∧ E ⊆ Q ∧ ∀ μ : Measure U, IsFundamentalDomain Γ' E μ := by
  classical
  obtain ⟨O, hO, e⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set Γ'))
  have o1 : (1 : U) ∈ O := show (1 : Γ') ∈ Subtype.val ⁻¹' O from e ▸ rfl
  obtain ⟨V1, v1, v2⟩ := exists_nhds_split_inv (hO.mem_nhds o1)
  obtain ⟨W, hW, Wo, W1⟩ := mem_nhds_iff.1 v1
  obtain ⟨s, s2, s3⟩ := TopologicalSpace.countable_cover_nhds (f := fun x : U => (· * x⁻¹) ⁻¹' W)
    fun x => ((Wo.preimage (continuous_mul_const _)).mem_nhds (by simpa using W1))
  have sn : s.Nonempty := by
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (s3 ▸ mem_univ (1 : U))
    exact ⟨x, hx⟩
  obtain ⟨x, rfl⟩ := s2.exists_eq_range sn
  let V : ℕ → Set U := fun k => (· * (x k)⁻¹) ⁻¹' W ∩ Q
  let T : ℕ → Set U := fun k => ⋃ γ : Γ', (γ.1 * ·) ⁻¹' V k
  have Vo : ∀ k, MeasurableSet (V k) := fun k => (Wo.preimage (continuous_mul_const _)).measurableSet.inter hQ
  have To : ∀ k, MeasurableSet (T k) := fun k => .iUnion fun γ => (measurable_const_mul _) (Vo k)
  have Ti : ∀ k (γ : Γ') u, γ.1 * u ∈ T k ↔ u ∈ T k := fun k γ u => by
    simp only [T, mem_iUnion, mem_preimage]
    exact ⟨fun ⟨a, ha⟩ => ⟨a * γ, by simpa [mul_assoc] using ha⟩,
      fun ⟨a, ha⟩ => ⟨a * γ⁻¹, by simpa [mul_assoc] using ha⟩⟩
  let E : Set U := ⋃ k, V k \ ⋃ j, ⋃ _ : j < k, T j
  have Em : MeasurableSet E := MeasurableSet.iUnion fun k => (Vo k).diff
    (.iUnion fun j => .iUnion fun _ => To j)
  refine ⟨E, Em, iUnion_subset fun k y hy => hy.1.2,
    fun μ => IsFundamentalDomain.mk' Em.nullMeasurableSet fun u => ?_⟩
  have ex : ∃ k, u ∈ T k := by
    obtain ⟨γ, hγ, h⟩ := hc u
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := mem_iUnion₂.1 (s3 ▸ mem_univ (γ * u))
    exact ⟨k, mem_iUnion.2 ⟨⟨γ, hγ⟩, hk, h⟩⟩
  have key : ∀ γ : Γ', γ • u ∈ E → γ.1 * u ∈ V (Nat.find ex) := fun γ hγ => by
    obtain ⟨k, h1, h2⟩ := mem_iUnion.1 hγ
    have : Nat.find ex = k := (Nat.find_eq_iff ex).2 ⟨mem_iUnion.2 ⟨γ, h1⟩, fun j hj hh =>
      h2 (mem_iUnion₂.2 ⟨j, hj, (Ti j γ u).2 hh⟩)⟩
    rw [this]; exact h1
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 (Nat.find_spec ex)
  refine ⟨γ, mem_iUnion.2 ⟨_, hγ, fun hh => ?_⟩, fun γ' h' => ?_⟩
  · obtain ⟨j, hj, hh⟩ := mem_iUnion₂.1 hh
    exact Nat.find_min ex hj ((Ti j γ u).1 hh)
  · have := v2 _ (hW (key γ' h').1) _ (hW hγ.1)
    have : γ' / γ ∈ Subtype.val ⁻¹' O := by simpa [div_eq_mul_inv, mul_assoc] using this
    rw [e] at this
    exact div_eq_one.1 this

theorem map_anti (μ : Measure U) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {d : U → U} (hc : Continuous d)
    (hd : ∀ x, d (d x) = x) (hm : ∀ x y, d (x * y) = d y * d x) : μ.map d = μ := by
  let φ : U ≃ₜ U := ⟨⟨d, d, hd, hd⟩, hc, hc⟩
  have a : (μ.map d).IsMulLeftInvariant := ⟨fun g => by
    rw [Measure.map_map (measurable_const_mul g) hc.measurable,
      show (fun x => g * x) ∘ d = d ∘ fun x => x * d g from funext fun x => by simp [hm, hd],
      ← Measure.map_map hc.measurable (measurable_mul_const _), map_mul_right_eq_self]⟩
  have b : IsFiniteMeasureOnCompacts (μ.map d) := Measure.IsFiniteMeasureOnCompacts.map μ φ
  have c : (μ.map d).IsOpenPosMeasure := hc.isOpenPosMeasure_map φ.surjective
  have : (μ.map d).IsHaarMeasure := {}
  obtain ⟨c, c0, h⟩ := SymplecticTransfer.haar_eq_smul (μ.map d) μ
  have e : μ = (c * c) • μ := by
    have := congrArg (Measure.map d) h
    rwa [Measure.map_map hc.measurable hc.measurable, show d ∘ d = id from funext hd, Measure.map_id,
      Measure.map_smul, h, smul_smul] at this
    all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)
  obtain ⟨V, hV, h1⟩ := exists_compact_mem_nhds (1 : U)
  have p0 : μ V ≠ 0 := (Measure.measure_pos_of_mem_nhds μ h1).ne'
  have e' : μ V = ((c * c : ℝ≥0) : ℝ≥0∞) * μ V := congrArg (fun ν : Measure U => ν V) e
  have : ((c * c : ℝ≥0) : ℝ≥0∞) = 1 := (ENNReal.mul_left_inj p0 hV.measure_lt_top.ne).1 (by rw [← e', one_mul])
  have : c * c = 1 := by exact_mod_cast this
  have : c = 1 := by rwa [← sq, pow_eq_one_iff_of_nonneg zero_le two_ne_zero] at this
  rw [h, this, one_smul]
end UnitaryTraceComparison.AdelicTopologyLemmas
