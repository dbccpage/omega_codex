import Gln.GaussianModel.ArthurParameters.Arithmetic.InvariantMeasure

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Spectrum.Induce
open Filter Topology Metric
open scoped Pointwise

section
variable {X Y : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X] [MeasurableSpace Y]

theorem exists_selector (F : Y → Set X) (closed : ∀ y, IsClosed (F y)) (ne : ∀ y, (F y).Nonempty)
    (meas : ∀ U, IsOpen U → MeasurableSet {y | (F y ∩ U).Nonempty}) : ∃ s : Y → X, Measurable s ∧ ∀ y, s y ∈ F y := by
  classical
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨u, dense⟩ := TopologicalSpace.exists_dense_seq X
  let P (k : ℕ) (f : Y → X) := Measurable f ∧ ∀ y, (F y ∩ ball (f y) (2⁻¹ ^ k)).Nonempty
  have key (k) (V : Y → Set X) (o : ∀ y, IsOpen (V y)) (m : ∀ x, MeasurableSet {y | x ∈ V y}) (h : ∀ y, (F y ∩ V y).Nonempty) :
      ∃ f, P k f ∧ ∀ y, f y ∈ V y := by
    have ex (y) : ∃ n, (F y ∩ ball (u n) (2⁻¹ ^ k)).Nonempty ∧ u n ∈ V y := by
      obtain ⟨x, p, q⟩ := h y
      obtain ⟨n, a, b⟩ := dense.exists_mem_open ((isOpen_ball (x := x) (ε := 2⁻¹ ^ k)).inter (o y)) ⟨x, by simp, q⟩
      exact ⟨n, ⟨x, p, mem_ball_comm.1 a⟩, b⟩
    exact ⟨fun y => u (Nat.find (ex y)), ⟨measurable_from_nat.comp (measurable_find ex fun n => (meas _ isOpen_ball).inter (m _)),
      fun y => (Nat.find_spec (ex y)).1⟩, fun y => (Nat.find_spec (ex y)).2⟩
  obtain ⟨f₀, start, -⟩ := key 0 (fun _ => .univ) (by simp) (by simp) (by simpa)
  choose! next good near using fun k f (h : P k f) => key (k + 1) (fun y => ball (f y) (2⁻¹ ^ k)) (fun _ => isOpen_ball)
    (fun x => measurableSet_lt (measurable_const.dist h.1) measurable_const) h.2
  let f (k : ℕ) : Y → X := Nat.rec f₀ next k
  have all (k) : P k (f k) := Nat.rec start (fun k => good k _) k
  choose s lim using fun y => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := (f · y)) 2⁻¹ 1 two_inv_lt_one fun k =>
    (mem_ball'.1 (near k _ (all k) y)).le.trans (one_mul _).ge)
  refine ⟨s, measurable_of_tendsto_metrizable (all · |>.1) (tendsto_pi_nhds.2 lim), fun y => ?_⟩
  choose x p q using fun k => (all k).2 y
  exact (closed y).mem_of_tendsto ((lim y).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun k => (mem_ball'.1 (q k)).le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) two_inv_lt_one))) (.of_forall p)

theorem exists_representatives (r : Setoid X) (closed : ∀ y, IsClosed {x | r x y}) (meas : ∀ U, IsOpen U → IsOpen {y | ∃ x ∈ U, r x y}) :
    ∃ s : X → X, Measurable s ∧ (∀ x, r (s x) x) ∧ ∀ x y, r x y → s x = s y := by
  obtain ⟨s, m, h⟩ := exists_selector (fun y : Quotient r => {x | ⟦x⟧ = y}) (Quotient.ind fun y => by simpa only [Quotient.eq] using closed y)
    Quotient.exists_rep fun U o => measurableSet_quotient.2 (by
      convert (meas U o).measurableSet
      exact Set.ext fun y => exists_congr fun x => and_comm.trans (and_congr_right' Quotient.eq))
  exact ⟨(s ⟦·⟧), m.comp measurable_quotient_mk'', fun x => Quotient.exact (h _), fun x y e => congrArg s (Quotient.sound e)⟩

end

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {J R : Subgroup G}

theorem exists_doubleCoset_section (c : IsCompact (J : Set G)) (closed : IsClosed (R : Set G)) :
    ∃ s : G → G, Measurable s ∧ (∀ g, ∃ k ∈ J, ∃ r ∈ R, s g = k * g * r) ∧ ∀ g, ∀ k ∈ J, ∀ r ∈ R, s (k * g * r) = s g := by
  have := Maass.Adelic.AdelicHaarMeasure.polish (G := G)
  obtain ⟨s, m, p, q⟩ := exists_representatives (DoubleCoset.setoid (J : Set G) R) (fun y => by
    convert (closed.smul y).mul_left_of_isCompact c
    ext x
    rw [Set.mem_ofPred_eq, Setoid.comm', DoubleCoset.rel_iff]
    simp [Set.mem_mul, Set.mem_smul_set, mul_assoc, eq_comm]) fun U o => by
    convert (o.mul_left (s := J)).mul_right (t := R)
    ext y
    simp only [DoubleCoset.rel_iff]
    exact ⟨fun ⟨x, m, k, p, r, q, e⟩ => ⟨_, ⟨k, p, x, m, rfl⟩, r, q, e.symm⟩, fun ⟨_, ⟨k, p, x, m, rfl⟩, r, q, e⟩ => ⟨x, m, k, p, r, q, e.symm⟩⟩
  exact ⟨s, m, fun g => DoubleCoset.rel_iff.1 (Setoid.symm' _ (p g)), fun g k a r b => (q _ _ (DoubleCoset.rel_iff.2 ⟨k, a, r, b, rfl⟩)).symm⟩

theorem exists_retraction (closed : IsClosed (R : Set G)) : ∃ r : G → R, Measurable r ∧ ∀ g (ρ : R), r (g * ρ) = r g * ρ := by
  obtain ⟨s, m, p, q⟩ := exists_doubleCoset_section (J := ⊥) isCompact_singleton closed
  have mem (g) : (s g)⁻¹ * g ∈ R := by
    obtain ⟨_, rfl, r, h, e⟩ := p g
    simpa [e]
  exact ⟨fun g => ⟨_, mem g⟩, by fun_prop, fun g ρ => Subtype.ext (by simpa [← mul_assoc] using q g 1 rfl ρ ρ.2)⟩

end ArthurParameters.Spectrum.Induce
