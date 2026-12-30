import Gln.ForMathlib.Compatibility02.Lemmas

open Filter Topology Set
open scoped Pointwise ENNReal

theorem uniformContinuous_uncurry_of_dist_le {α β γ : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {f : α → β → γ}
    (h : ∀ a a' b b', dist (f a b) (f a' b') ≤
      dist a a' + dist b b') : UniformContinuous f.uncurry :=
  (LipschitzWith.uncurry (fun b => .mk_one fun a a' => by simpa using h a a' b b)
    fun a => .mk_one fun b b' => by simpa using h a a b b').uniformContinuous

theorem DenseRange.exists_lipschitzWith_extension {ι α β : Type*} [PseudoMetricSpace α]
    [MetricSpace β] [CompleteSpace β] {a : ι → α} {b : ι → β} (dense : DenseRange a) {C : NNReal}
    (dist_le : ∀ i j, dist (b i) (b j) ≤ C * dist (a i) (a j)) :
    ∃ f : α → β, LipschitzWith C f ∧ ∀ i, f (a i) = b i := by
  have lipschitz : LipschitzWith C (b ∘ rangeSplitting a) := .of_dist_le_mul fun x y => by
    simpa only [apply_rangeSplitting] using! dist_le (rangeSplitting a x) (rangeSplitting a y)
  refine ⟨_, Dense.lipschitzWith_extend dense lipschitz, fun i => ?_⟩
  rw [Dense.extend_eq dense lipschitz.continuous ⟨_, i, rfl⟩]
  simpa [apply_rangeSplitting] using dist_le (rangeSplitting a ⟨_, i, rfl⟩) i

theorem TopologicalLattice.of_dist_le {L : Type*} [Lattice L] [PseudoMetricSpace L]
    (sup : ∀ a b a' b' : L, dist (a ⊔ a') (b ⊔ b') ≤ dist a b + dist a' b')
    (inf : ∀ a b a' b' : L, dist (a ⊓ a') (b ⊓ b') ≤ dist a b + dist a' b') :
    TopologicalLattice L where
  continuous_inf := (uniformContinuous_uncurry_of_dist_le inf).continuous
  continuous_sup := (uniformContinuous_uncurry_of_dist_le sup).continuous

theorem completeSpace_of_monotone_or_antitone {L : Type*} [SemilatticeSup L] [PseudoMetricSpace L]
    [OrderClosedTopology L] (dist_sup_le : ∀ a b c : L, dist (a ⊔ b) (a ⊔ c) ≤ dist b c)
    (converges : ∀ {u : ℕ → L}, Monotone u ∨ Antitone u → CauchySeq u →
      ∃ z, Tendsto u atTop (𝓝 z)) : CompleteSpace L := by
  refine Metric.complete_of_convergent_controlled_sequences (1 / 2 / 2 ^ ·) (fun _ => by positivity)
    fun u fast => ?_
  replace fast (n) : dist (u n) (u (n + 1)) < 1 / 2 / 2 ^ n := fast n _ _ le_rfl n.le_succ
  let j (n : ℕ) := partialSups fun k => u (n + k)
  have slow (n k : ℕ) : dist (j n k) (j n (k + 1)) ≤ 1 / 2 ^ n / 2 / 2 ^ k :=
    calc _ = dist (j n k ⊔ u (n + k)) (j n k ⊔ u (n + k + 1)) := by
          rw [sup_of_le_left (le_partialSups (fun k => u (n + k)) k), partialSups_add_one,
            add_assoc]
      _ ≤ 1 / 2 / 2 ^ (n + k) := by grw [dist_sup_le, fast]
      _ = _ := by ring
  choose J limit using fun n =>
    converges (.inl (j n).monotone) (cauchySeq_of_le_geometric_two (slow n))
  have near (n : ℕ) : dist (J n) (u n) ≤ 1 / 2 ^ n := by
    simpa [j, dist_comm] using dist_le_of_le_geometric_two_of_tendsto₀ (slow n) (limit n)
  have cauchy : CauchySeq J := cauchySeq_of_le_geometric_two (C := 4) fun n => by
    grw [dist_triangle4_right _ _ (u n), near, near, fast]
    exact le_of_eq (by ring)
  have anti : Antitone J := antitone_nat_of_succ_le fun n => le_of_tendsto' (limit _) fun k =>
    partialSups_le _ _ _ fun i _ => by
      grw [← (j n).monotone.ge_of_tendsto (limit n) (1 + i), ← le_partialSups _ (1 + i), add_assoc]
  obtain ⟨z, hz⟩ := converges (.inr anti) cauchy
  exact ⟨z, hz.congr_dist <| squeeze_zero (fun _ => dist_nonneg) near <|
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)⟩

def submodularGap {α : Type*} [Lattice α] (f : α → ℝ) (x y : α) : ℝ :=
  f x + f y - f (x ⊔ y) - f (x ⊓ y)

class ValuedLattice (L : Type*) [Lattice L] where
  val : L → ℝ
  val_sup_add_val_inf : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  val_strictMono : StrictMono val

export ValuedLattice (val)

class MetricLattice (L : Type*) [Lattice L] extends ValuedLattice L, MetricSpace L where
  dist_eq : ∀ a b, dist a b = val (a ⊔ b) - val (a ⊓ b)
  val_strictMono := fun a b lt => by simpa [lt.le] using (dist_pos.2 lt.ne).trans_eq (dist_eq a b)

class CompleteMetricLattice (L : Type*) extends CompleteLattice L, MetricLattice L where
  val_bot : val (⊥ : L) = 0
  complete : CompleteSpace L

attribute [instance] CompleteMetricLattice.complete

namespace MetricLattice

export ValuedLattice (val val_sup_add_val_inf val_strictMono)

variable {L L' : Type*} [Lattice L] [Lattice L'] {a b c : L}

section Valued

variable [ValuedLattice L] [ValuedLattice L']

theorem val_mono : Monotone (val : L → ℝ) := val_strictMono.monotone

theorem eq_of_le_of_val_le (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_of_not_lt fun hab => (val_strictMono hab).not_ge h'

instance (priority := 100) instIsModularLattice : IsModularLattice L where
  sup_inf_le_assoc_of_le {x} y z hxz := by
    refine (eq_of_le_of_val_le (a := x ⊔ y ⊓ z) (by order) ?_).ge
    have val_left : val (y ⊔ z) + val ((x ⊔ y) ⊓ z) = val (x ⊔ y) + val z := by
      rw [← val_sup_add_val_inf (x ⊔ y) z, sup_assoc, sup_of_le_right (hxz.trans le_sup_right)]
    have val_right : val (x ⊔ y ⊓ z) + val (x ⊓ y) = val x + val (y ⊓ z) := by
      rw [← val_sup_add_val_inf x (y ⊓ z), ← inf_assoc, inf_of_le_left (inf_le_left.trans hxz)]
    linarith [val_sup_add_val_inf x y, val_sup_add_val_inf y z]

theorem val_inf_supermodular (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  rw [← val_sup_add_val_inf (u ⊓ a), ← inf_inf_distrib_left]
  exact add_le_add_left (val_mono le_inf_sup) _

def relVal (a b : L) : ℝ := val a - val (a ⊓ b)

theorem relVal_nonneg (a b : L) : 0 ≤ relVal a b :=
  sub_nonneg.mpr (val_mono inf_le_left)

theorem relVal_eq_val_sup_sub (a b : L) : relVal a b = val (a ⊔ b) - val b := by
  rw [relVal]
  linarith [val_sup_add_val_inf a b]

theorem relVal_eq_zero_iff : relVal a b = 0 ↔ a ≤ b := by
  rw [relVal, sub_eq_zero, ← inf_eq_left]
  exact ⟨fun h => eq_of_le_of_val_le inf_le_left h.le, fun h => by rw [h]⟩

theorem relVal_nonpos_iff : relVal a b ≤ 0 ↔ a ≤ b :=
  (relVal_nonneg a b).ge_iff_eq'.trans relVal_eq_zero_iff

theorem relVal_of_ge (h : b ≤ a) : relVal a b = val a - val b := by
  rw [relVal, inf_eq_right.mpr h]

theorem val_sub_val (a b : L) : val a - val b = relVal a b - relVal b a := by
  rw [relVal, relVal, inf_comm b a]
  ring

theorem relVal_triangle (a b c : L) : relVal a c ≤ relVal a b + relVal b c := by
  simp only [relVal, inf_comm a b]
  linarith [val_inf_supermodular b a c, val_mono (inf_le_left : b ⊓ (a ⊔ c) ≤ b),
    val_mono (inf_le_right : b ⊓ (a ⊓ c) ≤ a ⊓ c)]

theorem relVal_mono {a a' b b' : L} (ha : a ≤ a') (hb : b' ≤ b) : relVal a b ≤ relVal a' b' := by
  linarith [relVal_triangle a a' b, relVal_triangle a' b' b, relVal_eq_zero_iff.2 ha,
    relVal_eq_zero_iff.2 hb]

theorem relVal_inf_le (a b b' : L) : relVal a (b ⊓ b') ≤ relVal a b + relVal a b' := by
  simp only [relVal]
  linarith [val_inf_supermodular a b b', val_mono (inf_le_left : a ⊓ (b ⊔ b') ≤ a)]

theorem relVal_sup_eq_of_le (h : b ≤ c) (a : L) : relVal (a ⊔ b) c = relVal a c := by
  rw [relVal_eq_val_sup_sub, relVal_eq_val_sup_sub, sup_assoc, sup_eq_right.2 h]

theorem relVal_inf_eq_of_le (h : a ≤ c) (b : L) : relVal a (b ⊓ c) = relVal a b := by
  rw [relVal, relVal, ← inf_assoc, inf_of_le_left (inf_le_left.trans h)]

theorem relVal_sup_sup_le (a b c : L) : relVal (a ⊔ c) (b ⊔ c) ≤ relVal a b :=
  (relVal_sup_eq_of_le le_sup_right a).trans_le (relVal_mono le_rfl le_sup_left)

theorem relVal_inf_add_relVal_sup_le (a b a' b' : L) :
    relVal (a ⊓ a') (b ⊓ b') + relVal (a ⊔ a') (b ⊔ b') ≤ relVal a b + relVal a' b' := by
  have le : a ⊓ b ⊔ a' ⊓ b' ≤ (a ⊔ a') ⊓ (b ⊔ b') := by order
  simp only [relVal, inf_inf_inf_comm a a']
  linarith [val_mono le, val_sup_add_val_inf a a', val_sup_add_val_inf (a ⊓ b) (a' ⊓ b')]

theorem relVal_finset_inf_le_sum [OrderTop L] {ι : Type*} (s : Finset ι) (a : L) (b : ι → L) :
    relVal a (s.inf b) ≤ ∑ i ∈ s, relVal a (b i) :=
  s.apply_sup_le_sum (α := Lᵒᵈ) (f := relVal (L := L) a) (relVal_eq_zero_iff.2 le_top)
    (relVal_inf_le ..)

theorem relVal_finset_sup_le_sum [OrderBot L] {ι : Type*} (s : Finset ι) (a : ι → L) (b : L) :
    relVal (s.sup a) b ≤ ∑ i ∈ s, relVal (a i) b := by
  refine s.apply_sup_le_sum (f := (relVal · b)) (relVal_eq_zero_iff.2 bot_le) fun {x y} => ?_
  have pair : relVal (x ⊓ y) b + relVal (x ⊔ y) b ≤ relVal x b + relVal y b := by
    simpa using relVal_inf_add_relVal_sup_le x b y b
  linarith [relVal_nonneg (x ⊓ y) b]

theorem relVal_map_le_mul {f : L → L'} (hf : Monotone f) {C : ℝ}
    (gap : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (a b : L) :
    relVal (f a) (f b) ≤ C * relVal a b :=
  calc relVal (f a) (f b) ≤ relVal (f a) (f (a ⊓ b)) := relVal_mono le_rfl (hf inf_le_right)
    _ = val (f a) - val (f (a ⊓ b)) := relVal_of_ge (hf inf_le_left)
    _ ≤ C * relVal a b := gap a (a ⊓ b) inf_le_left

theorem relVal_map_le {f : L → L'} (hf : Monotone f) (hval : ∀ a, val (f a) = val a) (a b : L) :
    relVal (f a) (f b) ≤ relVal a b := by
  simpa using relVal_map_le_mul hf (C := 1) (by simp [hval]) a b

end Valued

variable [MetricLattice L] [MetricLattice L']

theorem dist_of_le (h : a ≤ b) : dist a b = val b - val a := by
  rw [dist_eq, sup_of_le_right h, inf_of_le_left h]

theorem dist_eq_dist_val (h : a ≤ b ∨ b ≤ a) : dist a b = dist (val a) (val b) := by
  wlog le : a ≤ b generalizing a b
  · rw [dist_comm, this h.symm (h.resolve_left le), dist_comm]
  rw [dist_of_le le, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (val_mono le))]

theorem dist_eq_val_add_sub (a b : L) : dist a b = val a + val b - 2 * val (a ⊓ b) := by
  linarith [dist_eq a b, val_sup_add_val_inf a b]

theorem relVal_eq_dist (a b : L) : relVal a b = dist (a ⊓ b) a := (dist_of_le inf_le_left).symm

theorem dist_eq_relVal_add_relVal (a b : L) : dist a b = relVal a b + relVal b a := by
  rw [dist_eq, relVal, relVal, inf_comm b a]
  linarith [val_sup_add_val_inf a b]

theorem abs_val_sub_val_le (a b : L) : |val a - val b| ≤ dist a b := by
  rw [val_sub_val, dist_eq_relVal_add_relVal, abs_le]
  constructor <;> linarith [relVal_nonneg a b, relVal_nonneg b a]

theorem dist_sup_add_dist_inf_le (a b a' b' : L) :
    dist (a ⊔ a') (b ⊔ b') + dist (a ⊓ a') (b ⊓ b') ≤ dist a b + dist a' b' := by
  simp only [dist_eq_relVal_add_relVal]
  linarith [relVal_inf_add_relVal_sup_le a b a' b', relVal_inf_add_relVal_sup_le b a b' a']

theorem dist_sup_sup_le_add (a b a' b' : L) : dist (a ⊔ a') (b ⊔ b') ≤ dist a b + dist a' b' :=
  le_of_add_le_of_nonneg_left (dist_sup_add_dist_inf_le ..) dist_nonneg

theorem dist_inf_inf_le_add (a b a' b' : L) : dist (a ⊓ a') (b ⊓ b') ≤ dist a b + dist a' b' :=
  le_of_add_le_of_nonneg_right (dist_sup_add_dist_inf_le ..) dist_nonneg

theorem lipschitzWith_val : LipschitzWith 1 (val : L → ℝ) :=
  .mk_one abs_val_sub_val_le

theorem lipschitzWith_val_inf (u : L) : LipschitzWith 1 fun a => val (u ⊓ a) :=
  .mk_one fun a b => (abs_val_sub_val_le ..).trans (by simpa using dist_inf_inf_le_add u u a b)

@[fun_prop] theorem continuous_val : Continuous (val : L → ℝ) := lipschitzWith_val.continuous

instance (priority := 100) : TopologicalLattice L :=
  .of_dist_le dist_sup_sup_le_add dist_inf_inf_le_add

theorem continuous_relVal : Continuous fun p : L × L => relVal p.1 p.2 := by
  unfold relVal
  fun_prop

theorem _root_.Filter.Tendsto.relVal {ι : Type*} {l : Filter ι} {u v : ι → L}
    (hu : Tendsto u l (𝓝 a))
    (hv : Tendsto v l (𝓝 b)) : Tendsto (fun i => relVal (u i) (v i)) l (𝓝 (relVal a b)) :=
  (continuous_relVal.tendsto (a, b)).comp (hu.prodMk_nhds hv)

instance (priority := 100) : OrderClosedTopology L where
  isClosed_le' := by
    simp only [← relVal_eq_zero_iff]
    exact isClosed_eq continuous_relVal continuous_const

theorem lipschitzWith_of_val_sub_le {f : L → L'} (hf : Monotone f) {C : ℝ}
    (gap : ∀ a b, b ≤ a → val (f a) - val (f b) ≤
      C * (val a - val b)) : LipschitzWith C.toNNReal f := by
  refine .of_dist_le' fun a b => ?_
  grw [dist_eq_relVal_add_relVal, dist_eq_relVal_add_relVal, mul_add, relVal_map_le_mul hf gap,
    relVal_map_le_mul hf gap]

instance : MetricLattice Lᵒᵈ where
  toMetricSpace := inferInstance
  val (a : L) := -val a
  val_sup_add_val_inf (a b : L) := by
    change -val (a ⊓ b) + -val (a ⊔ b) = -val a + -val b
    linarith [val_sup_add_val_inf a b]
  dist_eq (a b : L) := (dist_eq a b).trans (neg_sub_neg _ _).symm

variable [CompleteSpace L] {s : Set L}

instance : CompleteSpace Lᵒᵈ := ‹CompleteSpace L›

section Net

variable {ι : Type*} [Nonempty ι] {u : ι → L} {C : ℝ}

variable [Preorder ι] [IsDirectedOrder ι]

theorem exists_tendsto_of_antitone (anti : Antitone u) (le : ∀ i, C ≤ val (u i)) :
    ∃ b, Tendsto u atTop (𝓝 b) := by
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun η pos => ?_⟩)
  obtain ⟨n, almost_inf⟩ : ∃ n, val (u n) < (⨅ i, val (u i)) + η / 2 :=
    exists_lt_of_ciInf_lt (by linarith)
  have near : ∀ᶠ j in atTop, dist (u j) (u n) < η / 2 := (eventually_ge_atTop n).mono fun j ge => by
    linarith [dist_of_le (anti ge), ciInf_le ⟨C, forall_mem_range.2 le⟩ j]
  exact ⟨Metric.ball (u n) (η / 2), near, fun _ h _ h' =>
    Metric.ball_half_subset _ (Metric.mem_ball_comm.1 h') h⟩

theorem exists_tendsto_of_monotone (mono : Monotone u) (le : ∀ i, val (u i) ≤ C) :
    ∃ b, Tendsto u atTop (𝓝 b) :=
  exists_tendsto_of_antitone (L := Lᵒᵈ) mono fun i => neg_le_neg (le i)

end Net

instance (priority := 100) : SupConvergenceClass L where
  tendsto_coe_atTop_isLUB a s ha := by
    obtain trivial | directed := eq_or_neBot (atTop : Filter s)
    · simp [trivial]
    obtain ⟨_, _⟩ := atTop_neBot_iff.1 directed
    obtain ⟨b, hb⟩ := exists_tendsto_of_monotone (Subtype.mono_coe (· ∈ s))
      fun x => val_mono (ha.1 x.2)
    rwa [ha.unique (by simpa using isLUB_of_tendsto_atTop (Subtype.mono_coe (· ∈ s)) hb)]

instance (priority := 100) : InfConvergenceClass L :=
  ⟨SupConvergenceClass.tendsto_coe_atTop_isLUB (α := Lᵒᵈ)⟩

theorem exists_isLUB [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  obtain rfl | ne := s.eq_empty_or_nonempty
  · exact ⟨⊥, isLUB_empty⟩
  have := (ne.mono subset_supClosure).to_subtype
  have := (supClosed_supClosure (s := s)).directedOn.isDirectedOrder
  have mono := Subtype.mono_coe (· ∈ supClosure s)
  obtain ⟨b, hb⟩ := exists_tendsto_of_monotone mono fun _ => val_mono le_top
  exact ⟨b, isLUB_supClosure.1 (by simpa using isLUB_of_tendsto_atTop mono hb)⟩

end MetricLattice

namespace CompleteMetricLattice

open MetricLattice

@[reducible] noncomputable def ofBounded (L : Type*) [i : Lattice L] [j : BoundedOrder L]
    [v : MetricLattice L] [c : CompleteSpace L] (val_bot : val (⊥ : L) = 0) :
    CompleteMetricLattice L where
  __ := i
  __ := j
  sSup s := (exists_isLUB s).choose
  sInf s := (exists_isLUB (lowerBounds s)).choose
  isLUB_sSup s := (exists_isLUB s).choose_spec
  isGLB_sInf s := isLUB_lowerBounds.1 (exists_isLUB (lowerBounds s)).choose_spec
  toMetricLattice := v
  val_bot := val_bot
  complete := c

def mass (L : Type*) [CompleteMetricLattice L] : ℝ := val (⊤ : L)

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']

theorem val_top : val (⊤ : L) = mass L := rfl

theorem val_nonneg (a : L) : 0 ≤ val a :=
  val_bot.symm.trans_le (val_mono bot_le)

theorem val_le_mass (a : L) : val a ≤ mass L :=
  val_mono le_top

theorem mass_nonneg : 0 ≤ mass L := val_nonneg _

theorem eq_bot_of_val_nonpos {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (eq_of_le_of_val_le bot_le (by rwa [val_bot])).symm

theorem eq_top_of_mass_le {a : L} (h : mass L ≤ val a) : a = ⊤ := eq_of_le_of_val_le le_top h

theorem val_sup_le (a b : L) : val (a ⊔ b) ≤ val a + val b := by
  linarith [val_sup_add_val_inf a b, val_nonneg (a ⊓ b)]

end CompleteMetricLattice

section Hom

open MetricLattice CompleteMetricLattice

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']

variable (L L') in
structure MetricLatticeHom extends L →o L' where
  val_map : ∀ a, val (toFun a) = val a
  map_top : toFun ⊤ = ⊤

instance : CoeFun (MetricLatticeHom L L') fun _ => L → L' := ⟨fun f => f.toFun⟩

theorem MetricLatticeHom.map_bot (f : MetricLatticeHom L L') : f ⊥ = ⊥ :=
  eq_bot_of_val_nonpos ((f.val_map ⊥).trans val_bot).le

theorem MetricLatticeHom.continuous (f : MetricLatticeHom L L') : Continuous (f : L → L') :=
  (lipschitzWith_of_val_sub_le f.monotone' (C := 1) fun a b _ => by
    rw [one_mul, f.val_map, f.val_map]).continuous

end Hom

open MetricLattice in
class IsValuedAction (G L : Type*) [SMul G L] [Lattice L] [OrderTop L] [MetricLattice L] :
    Prop where
  smul_inf (g : G) (a b : L) : g • (a ⊓ b) = g • a ⊓ g • b
  smul_top (g : G) : g • (⊤ : L) = ⊤
  val_smul (g : G) (a : L) : val (g • a) = val a

namespace IsValuedAction

open MetricLattice

variable {G L : Type*} [Lattice L] [OrderTop L] [MetricLattice L]

section Group

variable [Group G] [MulAction G L] [IsValuedAction G L] (g : G)

def orderIso : L ≃o L :=
  (MulAction.toPerm g).toOrderIso (.of_map_inf (smul_inf g)) (.of_map_inf (smul_inf g⁻¹))

theorem smul_sup (a b : L) : g • (a ⊔ b) = g • a ⊔ g • b := (orderIso g).map_sup a b

end Group

variable [SMul G L] [IsValuedAction G L]

theorem relVal_smul (g : G) (a b : L) : relVal (g • a) (g • b) = relVal a b := by
  rw [relVal, relVal, ← smul_inf, val_smul, val_smul]

instance (priority := 100) : IsIsometricSMul G L :=
  ⟨fun g => Isometry.of_dist_eq fun a b => by
    rw [dist_eq_relVal_add_relVal, dist_eq_relVal_add_relVal, relVal_smul, relVal_smul]⟩

end IsValuedAction
