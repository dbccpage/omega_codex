import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GeneralisedLimit
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.RiemannSums
noncomputable section
namespace ArtinAllFields.Kron.KroneckerKatzMeasure
open Matrix NumberField Filter Topology ArtinSoluble.Z.K.Ad
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt psi schwartz coset gauss herm Induces)
open scoped Nat
open ArtinSoluble.Z.K.Katz (bx eventually_forall_mem_box_of_isOpen box_dvd)

section
variable {X Y M I : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup M] {O O' U V : Set X} {m : Set X → M}

theorem test_empty : IsTest O ∅ := ⟨isCompact_empty, isOpen_empty, Set.empty_subset _⟩
theorem test_mono (t : IsTest O U) (h : O ⊆ O') : IsTest O' U := ⟨t.1, t.2, t.3.trans h⟩
theorem test_self (t : IsTest O U) : IsTest U U := ⟨t.1, t.2, le_rfl⟩
theorem test_image (t : IsTest O U) (h : X ≃ₜ Y) {O'} (s : Set.MapsTo h O O') : IsTest O' (h '' U) :=
  ⟨t.1.image h.continuous, h.isOpenMap _ t.2, (s.mono_left t.3).image_subset⟩
theorem dist_mono (d : IsDist O' m) (h : O ⊆ O') : IsDist O m := fun _ _ a b => d _ _ (test_mono a h) (test_mono b h)
theorem dist_empty (d : IsDist O m) : m ∅ = 0 := by simpa using d ∅ ∅ test_empty test_empty (by simp)
theorem dist_image (d : IsDist O m) (h : Y ≃ₜ X) {O'} (s : Set.MapsTo h O' O) : IsDist O' fun U => m (h '' U) := fun _ _ a b e =>
  (congrArg m (Set.image_union ..)).trans (d _ _ (test_image a h s) (test_image b h s) ((Set.disjoint_image_iff h.injective).2 e))

theorem dist_biUnion (h : IsDist O m) (s : Finset I) (A : I → Set X) (t : ∀ i ∈ s, IsTest O (A i)) (d : (s : Set I).PairwiseDisjoint A) :
    m (⋃ i ∈ s, A i) = ∑ i ∈ s, m (A i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using dist_empty h
  | insert a s n ih =>
    rw [Finset.forall_mem_insert] at t
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem n] at d
    rw [Finset.set_biUnion_insert, Finset.sum_insert n, ← ih t.2 d.1]
    exact h _ _ t.1 ⟨s.isCompact_biUnion fun i m => (t.2 i m).1, isOpen_biUnion fun i m => (t.2 i m).2,
      Set.iUnion₂_subset fun i m => (t.2 i m).3⟩ (Set.disjoint_iUnion₂_right.2 d.2)
end

variable {E K J J' M : Type} [Field E] [NumberField E] [Fintype J] [Field K] [NumberField K] [Fintype J'] [AddCommGroup M]
  {O U : Set (J → Af E)} {x y : J → Af E} {j : ℕ}

theorem test_box {N : ℕ} (h : N ≠ 0) (s : box .univ x (N : E) ⊆ O) : IsTest O (box .univ x (N : E)) :=
  ⟨isCompact_box _ _, (isClopen_box _ _ (Nat.cast_ne_zero.2 h)).2, s⟩

theorem isTest_box₂ (s : bx j x ⊆ O) : IsTest O (bx j x) := test_box j.factorial_ne_zero s

theorem mem_box_iff₃ : y ∈ bx j x ↔ (y : _ ⧸ boxGrp J .univ (j ! : E)) = x := (QuotientAddGroup.eq_iff_sub_mem.trans sub_mem_box).symm

variable (E J) in
theorem exists_centres (j : ℕ) : ∃ F : Finset (J → Af E), (F : Set (J → Af E)).PairwiseDisjoint (bx j) ∧
    ∀ y ∈ box .univ 0 (j ! : E)⁻¹, ∃ x ∈ F, y ∈ bx j x := by
  obtain ⟨F, e⟩ := ((ArtinSoluble.Z.K.Katz.finite_classes (H := boxGrp J .univ (j ! : E)) (isTest_box₂ le_rfl).2
    (isCompact_box 0 (j ! : E)⁻¹)).image Quotient.out).exists_finset_coe
  refine ⟨F, e ▸ ?_, fun y h => ⟨_, e.superset ⟨_, ⟨y, h, rfl⟩, rfl⟩, mem_box_iff₃.2 (Quotient.out_eq _).symm⟩⟩
  rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ ne
  exact Set.disjoint_left.2 fun y h k => ne (congrArg _ (((mem_box_iff₃.1 h).trans a.out_eq).symm.trans ((mem_box_iff₃.1 k).trans b.out_eq)))

open Classical in
def cells (j : ℕ) (U : Set (J → Af E)) : Finset (J → Af E) := {x ∈ (exists_centres E J j).choose | x ∈ U}

theorem mem_cells : x ∈ cells j U ↔ x ∈ cells j .univ ∧ x ∈ U := by simp [cells]

theorem disjoint_cells (j) (U : Set (J → Af E)) : (cells j U : Set (J → Af E)).PairwiseDisjoint (bx j) := by
  classical exact (exists_centres E J j).choose_spec.1.subset (Finset.filter_subset _ _)

theorem eventually_cells (t : IsTest O U) : ∀ᶠ j in atTop, ⋃ x ∈ cells j U, bx j x = U := by
  obtain ⟨m, m0, s⟩ := exists_subset_box t.1
  filter_upwards [eventually_forall_mem_box_of_isOpen t.1 (P := fun _ y => y ∈ U) (t.2.preimage continuous_snd) fun _ => id, eventually_ge_atTop m] with j h le
  refine (Set.iUnion₂_subset fun x m => h x (mem_cells.1 m).2).antisymm fun y hy => ?_
  obtain ⟨x, a, b⟩ := (exists_centres E J j).choose_spec.2 y fun i w hw => (s hy i w hw).trans <| by
    rw [map_inv₀, map_inv₀]
    exact inv_anti₀ (by simp [zero_lt_iff, j.factorial_ne_zero]) (v_dvd (Nat.cast_dvd_cast (α := 𝓞 E) (Nat.dvd_factorial (by omega) le)))
  classical exact Set.mem_iUnion₂.2 ⟨x, Finset.mem_filter.2 ⟨a, h y hy x (mem_box_iff₃.2 (mem_box_iff₃.1 b).symm)⟩, b⟩

theorem eventually_sum {m : _ → M} (d : IsDist O m) (t : IsTest O U) : ∀ᶠ j in atTop, ∑ x ∈ cells j U, m (bx j x) = m U :=
  (eventually_cells t).mono fun j e => by
    rw [← dist_biUnion d _ _ (fun x h => isTest_box₂ (Set.iUnion₂_subset_iff.1 (e.trans_subset t.3) x h)) (disjoint_cells j U), e]

theorem eventually_sub (h : U ∈ 𝓝 y) : ∀ᶠ z in atTop ×ˢ 𝓝 y, bx z.1 z.2 ⊆ U := by
  obtain ⟨N, N0, s⟩ := (hasBasis_box y).mem_iff.1 h
  have t := test_box N0 s
  exact ((eventually_forall_mem_box_of_isOpen t.1 (P := fun _ z => z ∈ box .univ y (N : E)) (t.2.preimage continuous_snd) fun _ => id).prod_mk
    (t.2.eventually_mem (mem_box_self _ _))).mono fun z h a m => s (h.1 _ h.2 a m)

theorem of_boxes {m : _ → M} (d : IsDist O m) (t : IsTest O U) (Q : M → Prop) (zero : Q 0) (add : ∀ a b, Q a → Q b → Q (a + b))
    (h : ∀ y ∈ U, ∀ᶠ z in atTop ×ˢ 𝓝 y, Q (m (bx z.1 z.2))) : Q (m U) := by
  obtain ⟨j, e, k⟩ := ((eventually_sum d t).and (Eventually.curry (t.1.mem_prod_nhdsSet_of_forall h))).exists
  exact e ▸ Finset.sum_induction _ Q add zero fun x m => k.self_of_nhdsSet x (mem_cells.1 m).2

variable {p : ℕ} [Fact p.Prime] {μ μ' : Set (J → Af E) → Witt p} {g : (J → Af E) → ℂ_[p]}

variable (p) in
def generalisedLimit : ArtinSoluble.Z.K.Join.Limit p (atTop : Filter ℕ) := ArtinSoluble.Z.K.Join.nonempty_limit.some

def integ : (Set (J → Af E) → Witt p) →+ ArtinSoluble.Z.K.AdelicDistribution E p J :=
  .mk' (fun μ => (generalisedLimit p).dist fun j => ∑ x ∈ cells j .univ, (μ (bx j x)).1 • LinearMap.proj x) fun a b => LinearMap.ext fun f => by
    simp only [LinearMap.add_apply, ArtinSoluble.Z.K.Join.Limit.dist_apply, ← _root_.map_add]
    exact congrArg _ (funext fun j => by simp [add_mul, Finset.sum_add_distrib])

variable (μ) in
theorem isDist_integ : ArtinSoluble.Z.K.IsDist (integ μ) := (generalisedLimit p).isDist fun j => by
  refine ⟨fun f _ _ r h => ?_, fun f _ _ h => ?_⟩ <;> rw [LinearMap.sum_apply]
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (h 0)) fun x _ =>
      (norm_mul_le_of_le (ArtinSoluble.Z.K.Witt.norm_le _) (h x)).trans (one_mul r).le
  · exact sum_mem fun x _ => mul_mem (μ _).2 (h x)

theorem integ_one (d : IsDist O μ) (t : IsTest O U) : integ μ (U.indicator 1) = μ U :=
  (generalisedLimit p).const <| (eventually_sum d t).mono fun j e => by
    classical
    rw [← e]; simp [cells, Finset.sum_filter, Set.indicator_apply, apply_ite Subtype.val]

theorem continuous_ind (t : IsTest O U) (c : ContinuousOn g U) : Continuous (U.indicator g) :=
  continuous_indicator (by simp [IsClopen.frontier_eq ⟨t.1.isClosed, t.2⟩]) (by rwa [t.1.isClosed.closure_eq])

theorem meas_le {m : ArtinSoluble.Z.K.AdelicDistribution E p J} (h : ArtinSoluble.Z.K.IsDist m) (t : IsTest O U) {g'} (c : ContinuousOn g U) (c' : ContinuousOn g' U) {ε : ℝ}
    (pos : 0 ≤ ε) (le : ∀ y ∈ U, ‖g y - g' y‖ ≤ ε) : ‖m (U.indicator g) - m (U.indicator g')‖ ≤ ε := by
  rw [← _root_.map_sub, ← Set.indicator_sub']
  exact h.bound _ (continuous_ind t (c.sub c')) (.intro t.1 fun _ n => Set.indicator_of_notMem n _) _ fun y => by
    by_cases n : y ∈ U <;> simp [n, pos, le y]

theorem meas_mul (m : ArtinSoluble.Z.K.AdelicDistribution E p J) (a : ℂ_[p]) : m (U.indicator fun y => a * g y) = a * m (U.indicator g) :=
  (congrArg m (Set.indicator_const_smul U a g)).trans (m.map_smul a _)

theorem meas_near {m : ArtinSoluble.Z.K.AdelicDistribution E p J} (h : ArtinSoluble.Z.K.IsDist m) (t : IsTest O U) (c : ContinuousOn g U) {ε : ℝ} {a}
    (pos : 0 ≤ ε) (le : ∀ y ∈ U, ‖g y - a‖ ≤ ε) : ‖m (U.indicator g) - a * m (U.indicator 1)‖ ≤ ε := by
  rw [← meas_mul]; exact meas_le h t c (continuousOn_const (c := a * 1)) pos (by simpa using le)

theorem meas_dist (m : ArtinSoluble.Z.K.AdelicDistribution E p J) (g) : IsDist O fun U => m (U.indicator g) := fun _ _ _ _ d =>
  (congrArg m (Set.indicator_union_of_disjoint d g)).trans (m.map_add _ _)

def Dens (ν m : Set (J → Af E) → ℂ_[p]) (a : ℂ_[p]) (y : J → Af E) : Prop :=
  Tendsto (fun z => ν (bx z.1 z.2) - a * m (bx z.1 z.2)) (atTop ×ˢ 𝓝 y) (𝓝 0)

theorem dens_of {ν m : Set (J → Af E) → ℂ_[p]} (n : U ∈ 𝓝 y) (c : ContinuousOn g U)
    (h : ∀ V, IsTest U V → ∀ ε ≥ 0, (∀ z ∈ V, ‖g z - g y‖ ≤ ε) → ‖ν V - g y * m V‖ ≤ ε) : Dens ν m (g y) y :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => by
    filter_upwards [eventually_sub n, eventually_sub ((c.continuousAt n).preimage_mem_nhds (Metric.closedBall_mem_nhds _ pos))] with z a b
    exact mem_closedBall_zero_iff.2 (h _ (isTest_box₂ a) ε pos.le fun z m => mem_closedBall_iff_norm.1 (b m))

theorem meas_dens {m : ArtinSoluble.Z.K.AdelicDistribution E p J} (h : ArtinSoluble.Z.K.IsDist m) (n : U ∈ 𝓝 y) (c : ContinuousOn g U) :
    Dens (fun V => m (V.indicator g)) (fun V => m (V.indicator 1)) (g y) y :=
  dens_of n c fun _ t _ => meas_near h t (c.mono t.3)

theorem integ_eq {ν : Set (J → Af E) → ℂ_[p]} (d : IsDist O μ) (d' : IsDist O ν) (t : IsTest O U) (c : ContinuousOn g U)
    (h : ∀ y ∈ U, Dens ν (μ ·) (g y) y) : integ μ (U.indicator g) = ν U := by
  refine eq_of_forall_dist_le fun ε pos => (dist_eq_norm _ _).trans_le ?_
  refine of_boxes (m := fun V => integ μ (V.indicator g) - ν V) (fun V W a b e =>
    (congrArg₂ _ (meas_dist _ g V W a b e) (d' V W a b e)).trans (add_sub_add_comm ..)) t (‖·‖ ≤ ε) (by simp [pos.le])
    (fun a b h k => (IsUltrametricDist.norm_add_le_max a b).trans (max_le h k)) fun y hy => ?_
  have n := t.2.mem_nhds hy
  filter_upwards [eventually_sub n, (Tendsto.sub (meas_dens (isDist_integ μ) n c) (h y hy)).norm.eventually_le_const (u := ε) (by simpa)] with z s e
  rwa [integ_one d (isTest_box₂ (s.trans t.3)), sub_sub_sub_cancel_right] at e

theorem integ_map (h : (J → Af E) ≃ₜ (J' → Af K)) {μ' : Set (J' → Af K) → Witt p} {g : (J' → Af K) → ℂ_[p]} (a : Witt p) {O'}
    (d : IsDist O' μ') (s : Set.MapsTo h O O') (t : IsTest O U) (c : ContinuousOn g O') (e : ∀ V, IsTest O V → μ V = a * μ' (h '' V)) :
    integ μ (U.indicator (g ∘ h)) = a * integ μ' ((h '' U).indicator g) := by
  have c' := c.comp h.continuous.continuousOn (s.mono_left t.3)
  refine integ_eq (ν := fun V => a.1 * integ μ' ((h '' V).indicator g)) (fun V W v w k => ?_) (fun V W v w k =>
    (congrArg _ (dist_image (meas_dist _ g) h s V W v w k)).trans (mul_add ..)) t c' fun y hy => dens_of (t.2.mem_nhds hy) c' fun V v ε pos le => ?_
  · rw [e _ v, e _ w, e _ ⟨v.1.union w.1, v.2.union w.2, Set.union_subset v.3 w.3⟩, ← mul_add]
    exact congrArg _ (dist_image d h s V W v w k)
  have v' := test_image (test_mono v t.3) h s
  rw [e _ (test_mono v t.3), Subring.coe_mul, mul_left_comm, ← mul_sub, ← integ_one d v']
  exact (norm_mul_le_of_le (ArtinSoluble.Z.K.Witt.norm_le a) (meas_near (isDist_integ μ') v' (c.mono v'.3) pos (Set.forall_mem_image.2 le))).trans (one_mul _).le

theorem integ_zero (t : IsTest O U) (c : ContinuousOn g U) (e : ∀ V, IsTest U V → μ V = 0) : integ μ (U.indicator g) = 0 :=
  (integ_map (.refl _) (μ' := 0) 0 (fun _ _ _ _ _ => by simp) (Set.mapsTo_id U) (test_self t) c (by simpa using e)).trans (zero_mul _)

end ArtinAllFields.Kron.KroneckerKatzMeasure
