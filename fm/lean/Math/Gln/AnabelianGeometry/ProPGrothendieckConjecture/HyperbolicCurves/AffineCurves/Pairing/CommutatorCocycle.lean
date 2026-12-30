import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q}
theorem additive_cocycle_pow {l : Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) {a : Q} (m : a ∈ O) (k : ℕ) : l (a ^ k) = k * l a := by
  induction k with
  | zero => simpa using (h.2.2.2 1 O.one_mem 1 O.one_mem).2
  | succ k ih => rw [pow_succ, (h.2.2.2 _ (O.pow_mem m k) a m).2, ih]; simp [add_mul]
theorem cocycle_commutator_eq {ψ c : Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {a b : Q} (ha : a ∈ O) (hb : b ∈ O) :
    ψ (a * b * a⁻¹ * b⁻¹) = 1 ∧ c (a * b * a⁻¹ * b⁻¹) = (ψ a - 1) * c b - (ψ b - 1) * c a := by
  have m := O.mul_mem (O.mul_mem (O.mul_mem ha hb) (O.inv_mem ha)) (O.inv_mem hb)
  have e := h.2.2.2 _ m _ (O.mul_mem hb ha)
  have n := (h.2.2.2 _ (O.mul_mem hb ha) _ (O.inv_mem (O.mul_mem hb ha))).1
  rw [show a * b * a⁻¹ * b⁻¹ * (b * a) = a * b by group, (h.2.2.2 a ha b hb).1, (h.2.2.2 a ha b hb).2, (h.2.2.2 b hb a ha).1, (h.2.2.2 b hb a ha).2] at e
  rw [mul_inv_cancel, h.2.2.1, (h.2.2.2 b hb a ha).1] at n
  have o : ψ (a * b * a⁻¹ * b⁻¹) = 1 := by linear_combination (ψ (a * b * a⁻¹ * b⁻¹) - 1) * n - ψ (b * a)⁻¹ * e.1
  rw [o] at e
  exact ⟨o, by linear_combination -e.2⟩
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {n : ℕ} {x : Fin n → Q} (F : Fr p O x)
include F
theorem le_of_isClosed_of_basis_mem (H : Subgroup Q) (c : IsClosed (H : Set Q)) (h : ∀ i, x i ∈ H) : O ≤ H := fun u m => by
  by_contra k
  obtain ⟨-, ix, z, hz, f⟩ := F
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {v | u * v ∉ H})
    (c.isOpen_compl.preimage (continuous_const.mul continuous_id)) (by simpa using k)
  obtain ⟨e, he⟩ := ix U.toOpenSubgroup
  have : Finite (Q ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen'
  have : DiscreteTopology (Q ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen'
  have pg : IsPGroup p (Q ⧸ U.toSubgroup) := .of_card he
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := f (H.map (QuotientGroup.mk' U.toSubgroup)) (pg.to_subgroup _) fun i => ⟨_, x i, h i, rfl⟩
  have q := (f _ pg fun i => (x i : Q ⧸ U.toSubgroup)).unique (y₁ := (Subgroup.subtype _).comp t) (y₂ := (QuotientGroup.mk' _).comp O.subtype)
    ⟨t1.comp Subtype.val, funext fun i => congrArg Subtype.val (congrFun t2 i)⟩
    ⟨(IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp continuous_subtype_val), funext fun i => by simp [hz]⟩
  obtain ⟨v, v1, v2⟩ := (t ⟨u, m⟩).2
  have w : (t ⟨u, m⟩).1 = (u : Q ⧸ U.toSubgroup) := DFunLike.congr_fun q (⟨u, m⟩ : O)
  exact hU (QuotientGroup.eq.1 (show (u : Q ⧸ U.toSubgroup) = v from (v2.trans w).symm)) (by simpa using v1)
theorem norm_le_of_nearly_additive_of_basis_eq_zero {d : Q → ℂ_[p]} {η : ℝ} (c : ContinuousOn d O) (h : ∀ a ∈ O, ∀ b ∈ O, ‖d (a * b) - d a - d b‖ ≤ η) (h0 : ∀ i, d (x i) = 0) : ∀ u ∈ O, ‖d u‖ ≤ η := by
  have A : ∀ a b : ℂ_[p], ‖a‖ ≤ η → ‖b‖ ≤ η → ‖a + b‖ ≤ η := fun a b s t => (IsUltrametricDist.norm_add_le_max a b).trans (max_le s t)
  have o : ‖d 1‖ ≤ η := by simpa using h 1 O.one_mem 1 O.one_mem
  let H : Subgroup Q :=
    { carrier := O ∩ d ⁻¹' {y | ‖y‖ ≤ η}
      one_mem' := ⟨O.one_mem, o⟩
      mul_mem' := fun {a b} s t => ⟨O.mul_mem s.1 t.1, by simpa using A _ _ (A _ _ (h a s.1 b t.1) t.2) s.2⟩
      inv_mem' := fun {a} s => ⟨O.inv_mem s.1, by
        have := A _ _ (A _ _ (h _ (O.inv_mem s.1) a s.1) s.2) ((norm_neg _).trans_le o)
        rw [inv_mul_cancel, show d 1 - d a⁻¹ - d a + d a + -d 1 = -d a⁻¹ by ring, norm_neg] at this
        exact this⟩ }
  refine fun u m => (le_of_isClosed_of_basis_mem F H (c.preimage_isClosed_of_isClosed (O.isClosed_of_isOpen F.1) (isClosed_le continuous_norm continuous_const)) (fun i => ⟨?_, ?_⟩) m).2
  · obtain ⟨z, hz, -⟩ := F.2.2
    exact hz i ▸ (z i).2
  · simpa [h0] using (norm_nonneg _).trans o
end
theorem exists_cocycle_commutator_ne_zero (ec' : CharactersCocyclesFromValues) : AF' fun p _ Q _ _ O _ x => ∀ (l m : Q → ℂ_[p]), ∀ a ∈ O, ∀ b ∈ O, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → NodalCurveWithGroup.IsCharacterCocyclePair O 1 m → l a * m b ≠ l b * m a →
    ∃ (ψ : CharacterSpace₂ p O) (j : _), ec O x ψ.1 (Pi.single j 1) (a * b * a⁻¹ * b⁻¹) ≠ 0 := by
  intro p _ Q _ _ _ _ _ _ O r x hp hr F l m a ha b hb hl hm
  obtain ⟨e1, -, -, e4, -⟩ := ec' p Q O r x hp hr F
  contrapose!
  intro H
  have hu := O.mul_mem (O.mul_mem (O.mul_mem ha hb) (O.inv_mem ha)) (O.inv_mem hb)
  have Z : ∀ (ψ : CharacterSpace₂ p O) w, ec O x ψ.1 w (a * b * a⁻¹ * b⁻¹) = 0 := fun ψ w => by
    have s := fun j => e4 ψ.1 (Pi.single j 1) ψ.2.1
    rw [← ((e4 ψ.1 w ψ.2.1).2.2.2 ψ.1 (fun u => ∑ j, w j * ec O x ψ.1 (Pi.single j 1) u) ⟨ψ.2.1.1, continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (s j).1.2.1,
      ψ.2.1.2.2.1, fun u m v n => ⟨(ψ.2.1.2.2.2 u m v n).1, by
        simp only [fun j => ((s j).1.2.2.2 u m v n).2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]⟩⟩ rfl
      (funext fun i => by simp [show ∀ j, ec O x ψ.1 (Pi.single j 1) (x i) = _ from fun j => congrFun (s j).2.1 i, Pi.single_apply])).2 hu]
    simp [H]
  have C : IsClosed {y : (ℂ_[p] × ℂ_[p]) × ℂ_[p] × ℂ_[p] | y.1.1 * y.2.2 = y.1.2 * y.2.1} := isClosed_eq (by fun_prop) (by fun_prop)
  refine C.closure_subset (a := ((l a, l b), m a, m b)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨K, k1, k2, k3⟩ : ∃ K : ℝ, 1 ≤ K ∧ ‖l ∘ x‖ ≤ K ∧ ‖m ∘ x‖ ≤ K := ⟨max 1 (max _ _), le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
  obtain ⟨z, z0, z1⟩ := NormedField.exists_norm_lt ℂ_[p] (show 0 < min ε 1 / K / K by positivity)
  rw [lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity), lt_min_iff] at z1
  obtain ⟨ψ, hψ⟩ := (e1 fun i => 1 + z * l (x i)).1 fun i => by
    have := (norm_le_pi_norm (l ∘ x) i).trans k2
    rw [add_sub_cancel_left, norm_mul]
    exact (mul_le_mul_of_nonneg_left this z0.le).trans_lt ((le_mul_of_one_le_right (by positivity) k1).trans_lt z1.2)
  have n0 := norm_pos_iff.1 z0
  have s := fun w => e4 ψ.1 w ψ.2.1
  have t : ∀ u ∈ O, ψ.1 u - 1 = z * ec O x ψ.1 (l ∘ x) u := fun u h => by
    rw [← ((s (l ∘ x)).2.2.2 ψ.1 (fun u => (ψ.1 u - 1) / z) ⟨ψ.2.1.1, (ψ.2.1.1.sub continuousOn_const).div_const _, ψ.2.1.2.2.1, fun u m v n =>
      ⟨(ψ.2.1.2.2.2 u m v n).1, by beta_reduce; rw [(ψ.2.1.2.2.2 u m v n).1]; ring⟩⟩ rfl (funext fun i => by
        simp [show ψ.1 (x i) = _ from congrFun hψ i, n0])).2 h, mul_div_cancel₀ _ n0]
  have D : ∀ l', NodalCurveWithGroup.IsCharacterCocyclePair O 1 l' → ‖l' ∘ x‖ ≤ K → ∀ u ∈ O, dist (l' u) (ec O x ψ.1 (l' ∘ x) u) < ε := fun l' h k u m => by
    rw [dist_comm, dist_eq_norm]
    refine (norm_le_of_nearly_additive_of_basis_eq_zero F (d := fun u => ec O x ψ.1 (l' ∘ x) u - l' u) ((s _).1.2.1.sub h.2.1) (fun u m v n => ?_)
      (fun i => sub_eq_zero.2 (congrFun (s _).2.1 i)) u m).trans_lt z1.1
    rw [((s _).1.2.2.2 u m v n).2, (h.2.2.2 u m v n).2, show ∀ a b c d e : ℂ_[p], a + e * b - (c + (1 : Q → ℂ_[p]) u * d) - (a - c) - (b - d) = (e - 1) * b from
      fun _ _ _ _ _ => by simp only [Pi.one_apply]; ring, t u m, norm_mul, norm_mul]
    have := ((s _).2.2.1 u m).trans k2
    have := ((s _).2.2.1 v n).trans k
    gcongr
  refine ⟨((ec O x ψ.1 (l ∘ x) a, ec O x ψ.1 (l ∘ x) b), ec O x ψ.1 (m ∘ x) a, ec O x ψ.1 (m ∘ x) b), ?_, max_lt (max_lt (D l hl k2 a ha) (D l hl k2 b hb)) (max_lt (D m hm k3 a ha) (D m hm k3 b hb))⟩
  have := (cocycle_commutator_eq (s (m ∘ x)).1 ha hb).2
  rw [Z, t a ha, t b hb] at this
  exact mul_left_cancel₀ n0 (by linear_combination -this)
theorem pairing_commutator_cocycle_of_lemmas (hP : CharactersCocyclesFromValues ∧ RingLawsAndGerms ∧ FX ∧ SmallGrowthVanishing ∧ FreeLineConnected ∧ TT ∧ SL ∧ RestrictionCompositionFormRules ∧ InfiniteZerosVanishing ∧ OrderOfZeroOfForms ∧ F1 ∧ F3 ∧ FZ ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) (ri : RowsStatement) (em : RetractOfSurfaceGroup) (gr : ElementsSeenByOpenHoms) : NZ' := by
  rintro p _ X hp Q _ _ _ _ _ _ A P _ _ _ _ A₀ A₁ φ ⟨M, C, k, G, -⟩ - ⟨-, -, -, e⟩ - ⟨s, -, s', -, na⟩
  rw [e] at na
  obtain ⟨Y, -, ι, ρ, c, -, hρ⟩ := em p X hp M C Q k G ⟨_, _, na⟩
  obtain ⟨U, l, m, ha, hb, hl, hm, d⟩ := (gr p Y (ι (φ (A₀.π s))) (ι (φ (A₀.π s')))).2 fun h => na (by simpa [hρ] using congrArg ρ h)
  refine ⟨U.comap ι c, fun O le r x F => ?_⟩
  have R : ∀ l : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair U.toSubgroup 1 l → NodalCurveWithGroup.IsCharacterCocyclePair O 1 (l ∘ ι) := fun l h => ⟨continuousOn_const, h.2.1.comp c.continuousOn fun u m => le m, rfl,
    fun u m v n => ⟨by simp, by simpa using (h.2.2.2 _ (le m) _ (le n)).2⟩⟩
  have ix : O.index ≠ 0 := by
    obtain ⟨e, he⟩ := F.2.1 ⟨O, F.1⟩
    exact he.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨i, i0, -, hi⟩ := O.exists_pow_mem_of_index_ne_zero ix (φ (A₀.π s))
  obtain ⟨j, j0, -, hj⟩ := O.exists_pow_mem_of_index_ne_zero ix (φ (A₀.π s'))
  have d' : (l ∘ ι) (φ (A₀.π s) ^ i) * (m ∘ ι) (φ (A₀.π s') ^ j) ≠ (l ∘ ι) (φ (A₀.π s') ^ j) * (m ∘ ι) (φ (A₀.π s) ^ i) := fun h => d (by
    simp only [Function.comp_apply, map_pow, additive_cocycle_pow hl ha, additive_cocycle_pow hl hb, additive_cocycle_pow hm ha, additive_cocycle_pow hm hb] at h
    exact mul_left_cancel₀ (a := (i : ℂ_[p]) * j) (by simp [i0.ne', j0.ne']) (by linear_combination h))
  replace hl := R l hl
  replace hm := R m hm
  generalize l ∘ ι = l, m ∘ ι = m at hl hm d'
  have hr : 1 ≤ r := Nat.pos_of_ne_zero fun r0 => by
    subst r0
    have K : ∀ α β : ℂ_[p], α * l (x 0) + β * m (x 0) = 0 → ∀ u ∈ O, α * l u + β * m u = 0 := fun α β h u n => norm_le_zero_iff.1
      (norm_le_of_nearly_additive_of_basis_eq_zero F (d := fun u => α * l u + β * m u) ((continuousOn_const.mul hl.2.1).add (continuousOn_const.mul hm.2.1)) (fun u a v b => by
        rw [(hl.2.2.2 u a v b).2, (hm.2.2.2 u a v b).2, norm_le_zero_iff, Pi.one_apply]; ring) (fun i => Fin.fin_one_eq_zero i ▸ h) u n)
    by_cases z : l (x 0) = 0
    · exact d' (by linear_combination m (φ (A₀.π s') ^ j) * K 1 0 (by simp [z]) _ hi - m (φ (A₀.π s) ^ i) * K 1 0 (by simp [z]) _ hj)
    · have k := K (m (x 0)) (-l (x 0)) (by ring)
      exact d' (mul_left_cancel₀ z (by linear_combination l (φ (A₀.π s') ^ j) * k _ hi - l (φ (A₀.π s) ^ i) * k _ hj))
  obtain ⟨ψ, t, h⟩ := exists_cocycle_commutator_ne_zero hP.1 p Q O r x hp hr F l m _ hi _ hj hl hm d'
  have hu := O.mul_mem (O.mul_mem (O.mul_mem hi hj) (O.inv_mem hi)) (O.inv_mem hj)
  refine ⟨_, (ri p X hp Q A O r x hr F).1 t _ hu, fun z => h (congrFun z ψ), fun ζ _ n => ⟨_, A₀.π s ^ i * A₀.π s' ^ j * (A₀.π s ^ i)⁻¹ * (A₀.π s' ^ j)⁻¹,
    ((hP.1 p Q O r x hp hr F).2.2.2.1 ζ.1 (Pi.single t 1) ζ.2.1).1, ?_⟩⟩
  simp only [map_mul, map_inv, map_pow]
  exact ⟨hu, (cocycle_commutator_eq ζ.2.1 hi hj).1, n⟩
end ProPGrothendieck.HyperbolicCurves
