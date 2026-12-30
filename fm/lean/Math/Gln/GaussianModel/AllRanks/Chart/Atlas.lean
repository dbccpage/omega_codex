import Gln.GaussianModel.AllRanks.Chart.CoordinateBoxes
import Gln.GaussianModel.AllRanks.Chart.ReductionTheory.Temperate

noncomputable section

namespace Grand.Tube

open Matrix Limit

variable {n : ℕ} {R : ℝ} {x c : Coord n} {ι : Type*} {S T : ι → ℝ}

def Coord.sum (x : Coord n) (F : Coord n → ℝ) : ℝ := ∑ᶠ γ, F (x.act γ)

theorem Coord.sum_act (x : Coord n) (γ F) : (x.act γ).sum F = x.sum F :=
  finsum_eq_of_bijective (γ * ·) (Group.mulLeft_bijective γ) fun δ => by rw [Coord.act_act]

structure Atlas (n : ℕ) where
  Index : Type
  box : Index → Box n
  upTo : ℝ → Finset Index
  mem_upTo : ∀ {i R}, i ∈ upTo R ↔ (box i).height ≤ R
  card_le : Bounded id fun R => ((upTo R).card : ℝ)
  temperate : Temperate (fun i => (box i).height) fun i => (box i).ω
  sum_le_one : ∀ {x : Coord n}, x.Valid → ∀ s, ∑ i ∈ s, x.sum (box i).ω ≤ 1
  sum_eq_one : ∀ {x : Coord n} {R}, x.HeightLE R → ∑ i ∈ upTo (2 * R), x.sum (box i).ω = 1
  height_lt : ∀ {x : Coord n} {R i γ}, (box i).ω x ≠ 0 → (x.act γ).HeightLE R → (box i).height < 2 * R

def grid (A : Type) [Fintype A] [DecidableEq A] (R : ℝ) : Finset (A → ℤ) := Fintype.piFinset fun _ => .Icc (-⌈R⌉₊) ⌈R⌉₊

theorem mem_grid {A : Type} [Fintype A] [DecidableEq A] {a : A → ℤ} (h : ∀ i, |(a i : ℝ)| ≤ R) : a ∈ grid A R :=
  Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast (h i).trans (Nat.le_ceil R)))

theorem bounded_grid (A : Type) [Fintype A] [DecidableEq A] (h : Bounded S T) : Bounded S fun i => ((grid A (T i)).card : ℝ) := by
  have e (m : ℕ) : (Finset.Icc (-m : ℤ) m).card = 2 * m + 1 := by rw [Int.card_Icc]; omega
  have := h.ceil
  simp only [grid, Fintype.card_piFinset, e, Finset.prod_const]; push_cast
  exact (((Bounded.const 2).mul this).add (.const 1)).pow _

variable (n) in
def turns (R : ℝ) : Finset (GL (Fin n) ℤ) :=
  (grid (Fin n × Fin n) R).preimage (fun γ p => γ.1 p.1 p.2) fun _ _ _ _ h => Units.ext (Matrix.ext fun i j => congrFun h (i, j))

theorem mem_turns {R'} {γ} (h : x.ShapeLE R) (h' : (x.act γ).ShapeLE R') : γ ∈ turns n (R * R') :=
  Finset.mem_preimage.2 (mem_grid fun _ => h.abs_le h' _ _)

theorem bounded_turns (h : Bounded S T) : Bounded S fun i => ((turns n (T i)).card : ℝ) := by
  classical
  exact (bounded_grid (Fin n × Fin n) h).of_nonneg (fun _ => by positivity) fun i =>
    Nat.cast_le.2 ((Finset.card_preimage ..).trans_le (Finset.card_filter_le ..))

theorem temperate_entries (p) : Temperate S fun _ (x : Coord n) => Coord.entries x p :=
  (Temperate.self.map Coord.entries.toContinuousLinearEquiv.toContinuousLinearMap).map (.proj p)

theorem temperate_g (a b) : Temperate S fun _ (x : Coord n) => x.g a b := temperate_entries _
theorem temperate_q (a b) : Temperate S fun _ (x : Coord n) => x.q a b := temperate_entries _
theorem temperate_q' (a b) : Temperate S fun _ (x : Coord n) => x.q' a b := temperate_entries _

theorem Temperate.coord {f : ι → Coord n → Coord n} (g : ∀ a b, Temperate S fun i x => (f i x).g a b)
    (q : ∀ a b, Temperate S fun i x => (f i x).q a b) (q' : ∀ a b, Temperate S fun i x => (f i x).q' a b) : Temperate S f := by
  refine (Temperate.pi (f := fun i x => Coord.entries (f i x)) fun ⟨k, a, b⟩ => ?_).map
    (Coord.entries (n := n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  fin_cases k
  exacts [g a b, q a b, q' a b]

theorem temperate_act {γ : ι → GL (Fin n) ℤ} (b : Bounded S T) (h : ∀ i, γ i ∈ turns n (T i)) : Temperate S fun i (x : Coord n) => x.act (γ i) := by
  have k (u v) : Temperate S fun i (_ : Coord n) => ((γ i).1 u v : ℝ) := .const <| b.ceil.of_abs_le fun i => by
    exact_mod_cast abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_preimage.1 (h i)) (u, v)))
  refine .coord (fun a b => ?_) (fun a b => ?_) temperate_q' <;> simp only [Coord.g_act, Coord.q_act, Matrix.mul_apply]
  · exact .sum_fixed fun _ => (temperate_g _ _).mul (k _ _)
  · exact .sum_fixed fun _ => (Temperate.sum_fixed fun _ => (k _ _).mul (temperate_q _ _)).mul (k _ _)

theorem temperate_flow (b : Bounded S T) (b' : Bounded S fun i => (T i)⁻¹) : Temperate S fun i (x : Coord n) => x.flow (T i) :=
  .coord temperate_g (fun u v => (Temperate.const b').mul (temperate_q u v)) fun u v => (Temperate.const b).mul (temperate_q' u v)

namespace Atlas

variable (n) in
theorem exists_net (R : ℝ) : ∃ s : Finset (Coord n), (∀ c ∈ s, c.HeightLE R) ∧
    s.card ≤ (grid (Fin 3 × Fin n × Fin n) (4 * R * (radius n R)⁻¹ + 1)).card ∧
    ∀ x : Coord n, x.HeightLE R → ∃ c ∈ s, ‖x - c‖ ≤ radius n R / 2 := by
  let key (x : Coord n) (p) : ℤ := ⌊Coord.entries x p / (radius n R / 2)⌋
  obtain ⟨s, l, h⟩ := Set.exists_subset_bijOn {x : Coord n | x.HeightLE R} key
  have m : Set.MapsTo key s (grid (Fin 3 × Fin n × Fin n) (4 * R * (radius n R)⁻¹ + 1)) := fun x m => mem_grid fun p => by
    have r := half_pos (radius_pos (n := n) (l m).pos)
    have : |Coord.entries x p / (radius n R / 2)| ≤ 4 * R * (radius n R)⁻¹ := by
      rw [abs_div, abs_of_pos r]
      exact (div_le_div_of_nonneg_right ((x.abs_entries_le p).trans (l m).norm_le) r.le).trans_eq (by ring)
    rw [abs_le] at this ⊢
    exact ⟨le_trans (by linarith) (Int.sub_one_lt_floor _).le, (Int.floor_le _).trans (by linarith)⟩
  lift s to Finset (Coord n) using .of_injOn m h.injOn (Finset.finite_toSet _)
  refine ⟨s, l, Finset.card_le_card_of_injOn key m h.injOn, fun x k => ?_⟩
  obtain ⟨c, m, e⟩ := h.surjOn ⟨x, k, rfl⟩
  have r := half_pos (radius_pos (n := n) k.pos)
  refine ⟨c, m, ?_⟩
  rw [← Coord.entries.norm_map, pi_norm_le_iff_of_nonneg r.le]
  intro p
  have := (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun e p).symm).le
  rwa [← sub_div, abs_div, abs_of_pos r, div_le_one r] at this

variable (n) in
def net (R : ℝ) : Finset (Coord n) := (exists_net n R).choose

theorem of_mem_net (h : c ∈ net n R) : c.HeightLE R := (exists_net n R).choose_spec.1 c h

theorem bounded_radius (h : Bounded S T) : Bounded S fun i => (radius n (T i))⁻¹ := by simp only [radius, inv_inv]; fun_prop

theorem bounded_net (h : Bounded S T) : Bounded S fun i => ((net n (T i)).card : ℝ) :=
  (bounded_grid (Fin 3 × Fin n × Fin n) ((((Bounded.const 4).mul h).mul (bounded_radius (n := n) h)).add (.const 1))).of_nonneg
    (fun _ => by positivity) fun i => Nat.cast_le.2 (exists_net n (T i)).choose_spec.2.1

def bump : ContDiffBump (0 : Coord n) := ⟨2⁻¹, 1, by norm_num, by norm_num⟩

def partitionBump (R : ℝ) (c x : Coord n) : ℝ := bump ((radius n R)⁻¹ • (x - c))

theorem partitionBump_nonneg : 0 ≤ partitionBump R c x := bump.nonneg

theorem temperate_partitionBump {c : ι → Coord n} (b : Bounded S T) (h : ∀ i, c i ∈ net n (T i)) : Temperate S fun i => partitionBump (T i) (c i) :=
  (Temperate.fixed (bump.hasCompactSupport.hasTemperateGrowth bump.contDiff)).comp <| .const_smul (bounded_radius b) <|
    Temperate.self.sub (.const (((Bounded.const 2).mul b).of_le fun i => (of_mem_net (h i)).norm_le))

def partitionBox (h : c ∈ net n R) : Box n where
  height := R
  center := c
  ω := partitionBump R c
  center_le := of_mem_net h
  smooth := bump.contDiff.comp (by fun_prop)
  nonneg _ := partitionBump_nonneg
  support {x} z := by
    have r := radius_pos (n := n) (of_mem_net h).pos
    have : ‖(radius n R)⁻¹ • (x - c)‖ ≤ 1 := (mem_ball_zero_iff.1 (bump.support_eq.le z)).le
    rwa [norm_smul_of_nonneg (by positivity), inv_mul_le_one₀ r] at this

theorem partitionBump_height (h : c ∈ net n R) (v : x.Valid) (z : partitionBump R c x ≠ 0) : x.HeightLE (2 * R) := Box.heightLE ((partitionBox h).mem_of_ne v z)

def cover (R : ℝ) (x : Coord n) : ℝ := ∑ c ∈ net n R, x.sum (partitionBump R c)

def part (R : ℝ) (x : Coord n) : ℝ := ∑ c ∈ net n R, ∑ γ ∈ turns n (4 * R * (2 * R)), partitionBump R c (x.act γ)

theorem part_nonneg : 0 ≤ part R x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => partitionBump_nonneg

theorem temperate_part (b : Bounded S T) : Temperate S fun i => part (n := n) (T i) := by
  have k : Bounded S fun i => 4 * T i * (2 * T i) := by fun_prop
  refine .sum (bounded_net b) (.sum (bounded_turns (k.comp _)) ?_)
  let I := Σ p : Σ i, net n (T i), turns n (4 * T p.1 * (2 * T p.1))
  exact (temperate_partitionBump (b.comp fun p : I => p.1.1) fun p => p.1.2.2).comp (temperate_act (k.comp fun p : I => p.1.1) fun p => p.2.2)

theorem cover_eq (h : x.ShapeLE (4 * R)) : cover R x = part R x := Finset.sum_congr rfl fun _ m =>
  finsum_eq_sum_of_support_subset _ fun γ z => mem_turns h (partitionBump_height m (h.1.act γ) z).1

@[simp] theorem cover_act (γ) : cover R (x.act γ) = cover R x := by simp [cover, Coord.sum_act]

def sat (R : ℝ) (x : Coord n) : ℝ := cover R x * recip (cover R x)

theorem sat_eq_one {γ} (h : (x.act γ).HeightLE R) : sat R x = 1 := by
  obtain ⟨c, m, l⟩ := (exists_net n R).choose_spec.2.2 _ h
  have r := radius_pos (n := n) h.pos
  have s := h.1.mono (R' := 4 * R) (by linarith [h.pos])
  have e : partitionBump R c ((x.act γ).act 1) = 1 := bump.one_of_mem_closedBall <| by
    rwa [Coord.act_one, mem_closedBall_zero_iff, norm_smul_of_nonneg (by positivity), inv_mul_le_iff₀ r]
  have : 1 ≤ cover R x := by
    rw [← cover_act γ, cover_eq s]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => partitionBump_nonneg) m)
    exact e.ge.trans (Finset.single_le_sum (f := fun δ => partitionBump R c ((x.act γ).act δ)) (fun _ _ => partitionBump_nonneg)
      (mem_turns s (partitionBump_height m (h.1.1.act 1) (e ▸ one_ne_zero)).1))
  rw [sat, recip_eq this, mul_inv_cancel₀ (by positivity)]

def layer (R : ℝ) (c x : Coord n) : ℝ := partitionBump R c x * (recip (part R x) * (1 - part (R / 2) x * recip (part (R / 2) x)))

theorem layer_nonneg : 0 ≤ layer R c x := mul_nonneg partitionBump_nonneg (mul_nonneg (recip_nonneg part_nonneg) (sub_nonneg.2 (mul_recip_le _)))

theorem temperate_layer {c : ι → Coord n} (h : ∀ i, c i ∈ net n (S i)) : Temperate S fun i => layer (S i) (c i) :=
  have r := Temperate.fixed (R := S) hasTemperateGrowth_recip
  have p := temperate_part (n := n) ((Bounded.self (R := S)).div_const 2)
  (temperate_partitionBump .self h).mul ((r.comp (temperate_part .self)).mul ((Temperate.const (.const 1)).sub (p.mul (r.comp p))))

theorem layer_eq (h : c ∈ net n R) (v : x.Valid) : layer R c x = partitionBump R c x * (recip (cover R x) * (1 - sat (R / 2) x)) := by
  rcases eq_or_ne (partitionBump R c x) 0 with z | z
  · simp [layer, z]
  have l := (partitionBump_height h v z).1
  rw [layer, sat, cover_eq (R := R) (l.mono (by linarith [l.pos])), cover_eq (l.mono (by linarith))]

theorem sum_layer (v : x.Valid) : ∑ c ∈ net n R, x.sum (layer R c) = sat R x - sat (R / 2) x := by
  have : ∑ c ∈ net n R, x.sum (layer R c) = sat R x * (1 - sat (R / 2) x) := by
    rw [sat, mul_assoc]; nth_rw 1 [cover]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c m => by simp [Coord.sum, finsum_mul, layer_eq m (v.act _), sat]
  rw [this]
  rcases eq_or_ne (cover (R / 2) x) 0 with z | z
  · simp [sat, z]
  obtain ⟨c, m, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  obtain ⟨γ, z⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero z)
  rw [sat_eq_one ((partitionBump_height m (v.act γ) z).mono (by linarith)), one_mul]

variable (n) in
theorem nonempty : Nonempty (Atlas n) := by
  classical
  let I := Σ k : ℕ, net n (2 ^ k)
  have t := temperate_layer (S := fun i : I => 2 ^ i.1) fun i => i.2.2
  let box (i : I) : Box n := ⟨2 ^ i.1, i.2, layer (2 ^ i.1) i.2, of_mem_net i.2.2, t.smooth i, fun _ => layer_nonneg,
    fun z => (partitionBox i.2.2).support (left_ne_zero_of_mul z)⟩
  let K (R : ℝ) := (Finset.range ⌈R⌉₊).filter (2 ^ · ≤ R)
  have mem {k R} : k ∈ K R ↔ 2 ^ k ≤ R := Finset.mem_filter.trans <| and_iff_right_of_imp fun h =>
    Finset.mem_range.2 (Nat.lt_ceil.2 (lt_of_lt_of_le (by exact_mod_cast k.lt_two_pow_self) h))
  have mono (x : Coord n) {s s' : Finset I} (h : s ⊆ s') : ∑ i ∈ s, x.sum (box i).ω ≤ ∑ i ∈ s', x.sum (box i).ω :=
    Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => finsum_nonneg fun _ => layer_nonneg
  have tele {x : Coord n} (v : x.Valid) (k) : ∑ i ∈ (Finset.range (k + 1)).sigma fun _ => .univ, x.sum (box i).ω = sat (2 ^ k) x := by
    have z : net n 2⁻¹ = ∅ := Finset.eq_empty_of_forall_notMem fun c m => by linarith [(of_mem_net m).one_le]
    rw [Finset.sum_sigma]
    convert Finset.sum_range_sub (fun k => sat (2 ^ k / 2) x) (k + 1) using 1
    · exact Finset.sum_congr rfl fun k _ => (Finset.sum_coe_sort _ fun c => x.sum (layer (2 ^ k) c)).trans (by simp [sum_layer v, pow_succ])
    · simp [pow_succ, sat, cover, z]
  have le {x : Coord n} (v : x.Valid) (s : Finset I) : ∑ i ∈ s, x.sum (box i).ω ≤ 1 :=
    (mono x fun i m => by simpa [I] using Finset.le_sup (f := Sigma.fst) m).trans ((tele v (s.sup Sigma.fst)).trans_le (mul_recip_le _))
  refine ⟨I, box, fun R => (K R).sigma fun _ => .univ, by simp [I, mem, box], ?_, t, le, fun {x R} h => (le h.1.1 _).antisymm ?_,
    fun {x R i γ} z h => lt_of_not_ge fun l => z ?_⟩
  · obtain ⟨C, hC⟩ := (bounded_net (n := n) (S := fun p : Σ R, K R => p.1) (T := fun p => 2 ^ p.2.1)
      (Bounded.self.of_nonneg (fun _ => by positivity) fun p => mem.1 p.2.2)).exists_le
    refine ((Bounded.self (R := id)).ceil.mul (Bounded.self.big.pow C)).of_nonneg (fun _ => by positivity) fun R => ?_
    rw [Finset.card_sigma, Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ (big R ^ C) fun k m => by simpa using hC ⟨R, k, m⟩).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_filter_le ..).trans (by simp))) (pow_pos (big_pos _) _).le
  · obtain ⟨k, a, b⟩ := exists_nat_pow_near h.one_le one_lt_two
    rw [← sat_eq_one (x.act_one.symm ▸ h.mono b.le), ← tele h.1.1]
    refine mono x (Finset.sigma_mono (fun l m => mem.2 ?_) fun _ => le_rfl)
    exact (pow_le_pow_two le_rfl (Finset.mem_range_succ_iff.1 m)).trans (by rw [pow_succ]; linarith)
  · have v : x.Valid := by simpa [Coord.act_act] using h.1.1.act γ⁻¹
    exact (layer_eq i.2.2 v).trans (by simp [sat_eq_one (h.mono ((le_div_iff₀' two_pos).2 l)), box])

end Atlas

variable (n) in
def atlas : Atlas n := (Atlas.nonempty n).some

instance (A : Atlas n) : Countable A.Index :=
  Function.Surjective.countable (f := fun p : Σ k : ℕ, A.upTo k => p.2.1) fun i => ⟨⟨_, i, A.mem_upTo.2 (Nat.le_ceil _)⟩, rfl⟩

end Grand.Tube
