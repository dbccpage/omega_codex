import Gln.ForMathlib.ValuedLattice.Basic

open Set Filter Topology MeasureTheory Metric MetricLattice CompleteMetricLattice

variable {L ι : Type*} [CompleteMetricLattice L] {e : ℝ → ℝ → L} {U V : Set ℝ}

namespace CompleteMetricLattice

variable {z : ι → L} {f g : Filter ι}

theorem val_iSup_le {C : ℝ} (le : ∀ F : Finset ι, ∑ i ∈ F, val (z i) ≤ C) :
    val (⨆ i, z i) ≤ C := by
  have finite (F : Finset ι) : val (⨆ i ∈ F, z i) ≤ ∑ i ∈ F, val (z i) := by
    simpa [relVal, val_bot, Finset.sup_eq_iSup] using relVal_finset_sup_le_sum F z ⊥
  rw [iSup_eq_iSup_finset]
  exact le_of_tendsto' ((continuous_val.tendsto _).comp
    (tendsto_atTop_iSup fun _ _ le => biSup_mono le)) fun F => (finite F).trans (le F)

theorem le_limsup_sup {y w : L} (le : ∀ b, (∀ᶠ i in f, z i ≤ b) → y ≤ b ⊔ w) :
    y ≤ limsup z f ⊔ w := by
  let S := {b | ∀ᶠ i in f, z i ≤ b}
  have closed : InfClosed S := fun _ left _ right => (left.out.and right).mono fun _ => le_inf_iff.2
  have : Nonempty S := ⟨⊤, by simp [S]⟩
  have := closed.codirectedOn.isCodirectedOrder
  have limit : Tendsto (fun b : S => b.1) atBot (𝓝 (limsup z f)) :=
    InfConvergenceClass.tendsto_coe_atBot_isGLB _ S (isGLB_sInf S)
  exact ge_of_tendsto' (limit.sup_nhds tendsto_const_nhds) fun b => le b b.2

theorem limsup_sup_filter : limsup z (f ⊔ g) = limsup z f ⊔ limsup z g := by
  have both (b c) (left : ∀ᶠ i in f, z i ≤ b) (right : ∀ᶠ i in g, z i ≤ c) :
      limsup z (f ⊔ g) ≤ c ⊔ b :=
    sInf_le ⟨left.mono fun _ => le_sup_of_le_right, right.mono fun _ => le_sup_of_le_left⟩
  exact le_antisymm
    (le_limsup_sup fun b left => (le_limsup_sup (both b · left)).trans_eq (sup_comm ..))
    (sup_le (limsup_le_limsup_of_le le_sup_left) (limsup_le_limsup_of_le le_sup_right))

end CompleteMetricLattice

variable (e U) in
def outerPart : L := limsup ↿e (⨆ x ∈ U ∩ Icc 0 1, 𝓝[<] x ×ˢ 𝓝[>] x)

theorem outerPart_union : outerPart e (U ∪ V) = outerPart e U ⊔ outerPart e V := by
  simp only [outerPart, union_inter_distrib_right, iSup_union,
    CompleteMetricLattice.limsup_sup_filter]

theorem outerPart_mono : Monotone (outerPart e) := .of_map_sup fun _ _ => outerPart_union

variable (e) in
structure IsEquidistributed : Prop where
  mono {u v u' v'} : u' ≤ u → v ≤ v' → e u v ≤ e u' v'
  val_le (k : ℕ) {u v} : v < u + 2⁻¹ ^ k → val (e u v) ≤ 2⁻¹ ^ k * mass L
  outerPart_univ : outerPart e univ = ⊤

namespace IsEquidistributed

variable (h : IsEquidistributed e)
include h

theorem outerPart_le_iSup {u v : ι → ℝ} (cover : ∀ x ∈ U ∩ Icc 0 1, ∃ i, x ∈ Ioo (u i) (v i)) :
    outerPart e U ≤ ⨆ i, e (u i) (v i) := by
  refine limsup_le_of_le (h := ?_)
  simp only [eventually_iSup]
  intro x mem
  obtain ⟨i, left, right⟩ := cover x mem
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsLT left) (Ioo_mem_nhdsGT right)] with I inside
  exact le_iSup_of_le i (h.mono (by grind) (by grind))

theorem exists_val_le_mul_volume {c δ : ℝ} (one_lt : 1 < c) (pos : 0 < δ) (x) : ∃ r ∈ Ioo 0 δ,
    ∃ r' > r, val (e (x - r') (x + r')) ≤ c * mass L * volume.real (closedBall x r) := by
  obtain ⟨k, small⟩ : ∃ k : ℕ, 2⁻¹ ^ k < δ := exists_pow_lt_of_lt_one pos (by norm_num)
  let r := 2⁻¹ ^ k / 2 / c
  obtain ⟨r', lt, short⟩ : ∃ r', r < r' ∧ r' < 2⁻¹ ^ k / 2 :=
    exists_between (div_lt_self (by positivity) one_lt)
  refine ⟨r, ⟨by positivity, by linarith⟩, r', lt, ?_⟩
  grw [h.val_le k (by linarith), Real.volume_real_closedBall (by positivity)]
  exact le_of_eq (by simp [r, field])

local notation "ℓ" => Measure.real (volume.restrict (Icc (0 : ℝ) 1))

theorem val_outerPart_le (U) : val (outerPart e U) ≤ mass L * ℓ U := by
  have limit : Tendsto (fun ε => (1 + ε) * mass L * (ℓ U + ε)) (𝓝[>] 0) (𝓝 (mass L * ℓ U)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto limit (eventually_nhdsWithin_of_forall fun ε (pos : 0 < ε) => ?_)
  let radii (x) := {r | ∃ r' > r,
    val (e (x - r') (x + r')) ≤ (1 + ε) * mass L * volume.real (closedBall x r)}
  obtain ⟨t, r, -, -, good : ∀ x ∈ t, r x ∈ radii x,
      cover : U ∩ Icc 0 1 ⊆ ⋃ x ∈ t, closedBall x (r x),
      total : ∑' x : t, volume (closedBall x.1 (r x)) ≤ volume (U ∩ Icc 0 1) + .ofReal ε⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le volume (ENNReal.ofReal_pos.2 pos).ne'
      radii (U ∩ Icc 0 1) fun x _ δ hδ =>
      (h.exists_val_le_mul_volume (by linarith) hδ x).imp fun _ => And.symm
  rw [← Measure.restrict_apply' measurableSet_Icc] at total
  choose! r' longer le using good
  have below : outerPart e U ≤ ⨆ x : t, e (x - r' x) (x + r' x) :=
    h.outerPart_le_iSup fun y mem => by
      obtain ⟨x, centre, near⟩ := mem_iUnion₂.1 (cover mem)
      exact ⟨⟨x, centre⟩, by grind [Real.closedBall_eq_Icc]⟩
  refine (val_mono below).trans (val_iSup_le fun F => ?_)
  calc ∑ x ∈ F, val (e (x - r' x) (x + r' x))
    _ ≤ (1 + ε) * mass L * (∑ x ∈ F, volume (closedBall x.1 (r x))).toReal := by
      rw [ENNReal.toReal_sum fun _ _ => measure_closedBall_lt_top.ne, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => le x x.2
    _ ≤ (1 + ε) * mass L * (ℓ U + ε) := by
      gcongr
      · positivity [mass_nonneg (L := L)]
      · grw [(ENNReal.sum_le_tsum F).trans total, ENNReal.toReal_add_le, ENNReal.toReal_ofReal pos.le,
          Measure.real]
        finiteness

theorem val_outerPart (hU : MeasurableSet U) : val (outerPart e U) = mass L * ℓ U := by
  have span : mass L ≤ val (outerPart e U) + val (outerPart e Uᶜ) := by
    grw [← val_sup_le, ← outerPart_union, union_compl_self, h.outerPart_univ, val_top]
  have rest : val (outerPart e Uᶜ) ≤ mass L * (1 - ℓ U) :=
    (h.val_outerPart_le _).trans_eq (by rw [measureReal_compl hU]; simp)
  linarith [h.val_outerPart_le U]

theorem outerPart_inter (hU : MeasurableSet U) (hV : MeasurableSet V) :
    outerPart e (U ∩ V) = outerPart e U ⊓ outerPart e V := by
  refine eq_of_le_of_val_le (outerPart_mono.map_inf_le U V) ?_
  rw [eq_sub_of_add_eq' (val_sup_add_val_inf ..), ← outerPart_union]
  simp only [h.val_outerPart, hU, hV, hU.union, hU.inter]
  rw [← mul_add, ← measureReal_union_add_inter hV, mul_add, add_sub_cancel_left]

def hom {X : Type*} [MeasurableSpace X] {φ : ℝ → X} (hφ : Measurable φ) :
    BoundedLatticeHom {U : Set X // MeasurableSet U} L where
  toFun U := outerPart e (φ ⁻¹' U)
  map_sup' _ _ := by simp [outerPart_union]
  map_inf' U V := by simpa using h.outerPart_inter (hφ U.2) (hφ V.2)
  map_top' := h.outerPart_univ
  map_bot' := by simp [outerPart]

end IsEquidistributed
