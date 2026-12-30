import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.WideRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.ModuleExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Lengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.TermwiseAgreement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.RoundingRelations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.WideRounding

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open RamanujanBound Filter Finset Transport Diagonal PartialClassEmbedding
open Grand.Limit (Divisors IsConvex)
open Tests.Filtration (value_mem of_mem value_of)
open scoped ENNReal NNReal

variable {P R V : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {h : (convex P).Convex} [Ring R] [BigLength R] [AddCommGroup V] [Module R V]
  {u : X.self.Fn → Module.End R V} {T T' : Submodule R V} {D D' : P → ℝ} {a b g : Deg h}
local notation "𝔤" => Grand.ParametrisedFamilies.gauge R
local notation "𝐡" => Tests.Space.polar h
local notation "𝐀" => X.self.all.rich h

theorem exists_skoda (am : IsAmple 𝐀 g) : ∃ x : Fin (d + 1) → X.self.Fn, (∀ i, x i ∈ secs X g) ∧ (∀ i s, Commute (x i) s) ∧ ∀ ⦃a : Deg h⦄, a - d • g ∈ (𝐀).nef → ∀ s ∈ secs X (a + g).1,
    ∃ w : _ → X.self.Fn, (∀ i, w i ∈ secs X a ∧ Commute (w i) (x i)) ∧ ∑ i, w i * x i = s := by
  let φ : Grand.AxesMap (X.self.all.axes h) (X.self.wide.axes h) := FormsAsCovers.Summit.Far.Line.termAxes ..
  have same : Same (X.self.all.axes h) am.axes := inferInstance
  have mem i : am.axes.x i ∈ X.self.all.deg h g := (congrArg (_ ∈ X.self.all.deg h ·) am.axes_h).mp (am.axes.mem i)
  have strong (a : Deg h) i : ∃ n : ℕ, φ.ring (am.axes.x i) ^ n ∈ Ideal.span (⋃ m : ℤ, (X.self.wide.deg h (a + m • g) : Set _)) := (am.axes.strong a i).imp fun n m => by
    rw [← map_pow, ← Ideal.mem_comap]; rw [am.axes_h] at m
    exact Ideal.span_le.2 (Set.iUnion_subset fun k x o => Ideal.mem_comap.2 (Ideal.subset_span (Set.mem_iUnion_of_mem k (φ.mem _ _ o)))) m
  let 𝔹 : Axes (X.self.wide.deg h) d := { h := g, x i := φ.ring (am.axes.x i), mem i := φ.mem _ _ (mem i), central i := Line.term_commute (mem i) (am.axes.central i), strong }
  have wide : IsAmple (X.self.wide.rich h) g := am
  have : Same (X.self.wide.axes h) 𝔹 := ⟨FormsAsCovers.Summit.Far.Line.noZero_image φ same.1 (Set.forall_mem_range.2 fun i => Ideal.subset_span ⟨i, rfl⟩),
    have self : (X.self.wide.axes h).NoZero (.range (X.self.wide.axes h).x) := fun j => ⟨1, by simpa using Ideal.subset_span (Set.mem_range_self j)⟩
    have : Same _ _ := ⟨self, self⟩
    fun i => wide.pow_mem (𝔸' := X.self.wide.axes h) (X.self.wide.rich h).mem (𝔹.mem i)⟩
  have central i s : Commute (X.self.fn (X.self.all.value (am.axes.x i))) s := (FormsAsCovers.Summit.Diagonal.PartialClassEmbedding.fn_central ⟨_, Transport.Frame.value_central (am.axes.central i)⟩).comm s
  refine ⟨fun i => X.self.fn (X.self.all.value (am.axes.x i)), fun i => fn_mem (value_mem (mem i)),
    central, fun a l s m => ?_⟩
  have deg : X.self.wide.of (a + g) (termwise X s) ∈ X.self.wide.deg h (a + g) := of_mem ..
  obtain ⟨w, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Transport.mem_span (A := X.self.wide.rich h) (𝔸' := 𝔹) wide.nef
    (Set.mem_of_eq_of_mem (s := (𝐀).nef) (show a + g - (d + 1) • g = _ by module) l) deg)
  let c i := X.self.wide.value (DirectSum.decompose (X.self.wide.deg h) (w i) a).1
  have value i : X.self.wide.value (𝔹.x i) = termwise X (X.self.fn (X.self.all.value (am.axes.x i))) :=
    (congrArg (X.self.wide.value <| φ.ring ·) (Tests.Filtration.of_value (mem i))).symm.trans
      ((congrArg _ ((PartialClassEmbedding.termMap X h).alg_of (value_mem (mem i)))).trans (value_of (F := X.self.wide) (fn_mem (value_mem (mem i)))))
  have sum : ∑ i, c i * X.self.wide.value (𝔹.x i) = termwise X s := by
    rw [← value_of (F := X.self.wide) (g := a + g) (mem_sections_iff_termwise.1 m), ← DirectSum.decompose_of_mem_same _ deg, ← e, DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
      AddSubmonoidClass.coe_finsetSum, map_sum]
    exact sum_congr rfl fun i _ => by rw [DirectSum.coe_decompose_mul_add_of_right_mem _ (𝔹.mem i), RingHom.map_mul]
  obtain ⟨U, r⟩ := Line.exists_retraction X
  have adds (t : Finset (Fin (d + 1))) (f : _ → _) : ∀ᶠ r : _ → _ in U.toFilter, r (∑ i ∈ t, f i) = ∑ i ∈ t, r (f i) := by
    induction t using cons_induction with
    | empty => simpa using r.back 0
    | cons i t _ ih => filter_upwards [ih, r.add (f i) (∑ i ∈ t, f i)] with _ x y; rw [sum_cons, sum_cons, y, x]
  obtain ⟨r, total, back, each⟩ := ((adds univ fun i => c i * X.self.wide.value (𝔹.x i)).and ((r.back s).and (eventually_all.2 fun i =>
    (r.mem (a := c i) (value_mem (DirectSum.decompose _ (w i) a).2)).and ((r.back (X.self.fn (X.self.all.value (am.axes.x i)))).and
      ((r.mul (c i) (X.self.wide.value (𝔹.x i))).and (r.mul (X.self.wide.value (𝔹.x i)) (c i))))))).exists
  simp only [← value] at each
  refine ⟨(r <| c ·), fun i => ⟨(each i).1, ?_⟩, ?_⟩
  · rw [commute_iff_eq]; dsimp only
    rw [← (each i).2.1, ← (each i).2.2.1, ← (each i).2.2.2, ((𝔹.central i _).map X.self.wide.value).eq]
  rw [← back, ← sum, total]; exact sum_congr rfl fun i _ => by rw [(each i).2.2.1, (each i).2.1]

theorem exists_above (large : IsLarge h.1) (a : Deg h) : ∃ c ≥ (0 : ℝ), a.1 ≤ c • h.1 := by
  obtain ⟨c, x, -⟩ := a.2
  obtain ⟨t, l, le⟩ := ((eventually_ge_atTop c).and (large.eventually_le x)).exists
  exact ⟨t - c, sub_nonneg.2 l, by rw [sub_smul]; exact le_sub_iff_add_le'.2 le⟩

variable (u T) in
def sat (a : Deg h) : Submodule R V := ⨅ s : secs X a, T.comap (u s)

theorem mem_sat {v} : v ∈ sat u T a ↔ ∀ s ∈ secs X a, u s v ∈ T := by simp [sat]

theorem sat_mono (l : T ≤ T') : sat u T a ≤ sat u T' a := iInf_mono fun _ => Submodule.comap_mono l

variable (k : IsAction (secs X) u)
include k

theorem act_sum {ι : Type} (t : Finset ι) {f : ι → X.self.Fn} (m : ∀ i, f i ∈ secs X D) : u (∑ i ∈ t, f i) = ∑ i ∈ t, u (f i) := by
  induction t using cons_induction with
  | empty => simpa using k.add (zero_mem (secs X D)) (zero_mem _)
  | cons i t _ ih => rw [sum_cons, sum_cons, k.add (m i) (sum_mem fun i _ => m i), ih]

theorem sat_keeps {s} (m : s ∈ secs X (a - b).1) : sat u T a ≤ (sat u T b).comap (u s) := fun v x => mem_sat.2 fun t n => by
  rw [← Module.End.mul_apply, ← k.mul n m]; exact mem_sat.1 x _ (by simpa using mul_mem_sections₂ n m)

theorem sat_anti (l : b.1 ≤ a.1) : sat u T a ≤ sat u T b := fun v x => by simpa [k.one] using sat_keeps k (b := b) (one_mem_secs_of_nonneg (sub_nonneg.2 l)) x

theorem sat_zero : sat u T (0 : Deg h) ≤ T := fun v x => by simpa [k.one] using mem_sat.1 x 1 (one_mem_secs_of_nonneg le_rfl)

theorem exists_joint (am : IsAmple 𝐀 g) (large : IsLarge h.1) : ∃ x : Fin (d + 1) → secs X g, 𝔤 (⨅ i, T.comap (u (x i))) ⊥ ≤ (d + 1) * 𝔤 T ⊥ := by
  obtain ⟨x, mem, -, skoda⟩ := exists_skoda am
  use fun i => ⟨x i, mem i⟩
  obtain ⟨c, c0, le⟩ := exists_above large (-(d • g + g))
  obtain ⟨w, each, e⟩ := skoda (a := c • 𝐡 + d • g) (by simpa using! (𝐀).nef.smul_mem c0 (𝐀).mem) 1 (one_mem_secs_of_nonneg (by
    rw [add_assoc, ← sub_neg_eq_add]; exact sub_nonneg.2 le))
  refine (QuaternionForms.Gauge.anti_right _ (Y' := ⨅ i, .comap (u (x i)) ⊥) fun v z => ?_).trans ((QuaternionForms.Gauge.iInf_le_sum ..).trans ((sum_le_sum (g := fun _ => 𝔤 T ⊥) fun i _ =>
    (QuaternionForms.Gauge.mono_left _ (iInf_le _ i)).trans (QuaternionForms.Gauge.comap_le ..)).trans (by simp)))
  simp only [Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_bot] at z
  simpa [e, k.one, k.mul (each _).1 (mem _), z] using congr($(act_sum k univ fun i => mul_mem_sections₂ (each i).1 (mem i)) v)

theorem len_sat (am : IsAmple 𝐀 g) (large : IsLarge h.1) : 𝔤 (sat u T g) ⊥ ≤ (d + 1) * 𝔤 T ⊥ :=
  (exists_joint (T := T) k am large).elim fun x l => l.trans' (QuaternionForms.Gauge.mono_left _ (le_iInf fun i _ m => mem_sat.1 m _ (x i).2))

theorem gap_step (am : IsAmple 𝐀 g) (l : b - d • g ∈ (𝐀).nef) : 𝔤 (sat u T (a + g)) (sat u T (b + g)) ≤ (d + 1) * 𝔤 (sat u T a) (sat u T b) := by
  obtain ⟨x, mem, -, skoda⟩ := exists_skoda am
  refine (QuaternionForms.Gauge.anti_right _ (Y' := ⨅ i, (sat u T b).comap (u (x i))) fun v z => mem_sat.2 fun s m => ?_).trans ((QuaternionForms.Gauge.iInf_le_sum ..).trans ((sum_le_sum fun i _ =>
    (QuaternionForms.Gauge.mono_left _ (sat_keeps k (b := a) (by simpa using mem i))).trans (QuaternionForms.Gauge.comap_le ..)).trans (by simp)))
  obtain ⟨w, each, rfl⟩ := skoda l s m
  rw [act_sum k univ fun i => mul_mem_sections₂ (each i).1 (mem i), LinearMap.sum_apply]
  exact sum_mem fun i _ => by rw [k.mul (each i).1 (mem i)]; exact mem_sat.1 ((Submodule.mem_iInf _).1 z i) _ (each i).1

theorem gap_sat (large : IsLarge h.1) (l : a - (d + 2 : ℝ) • 𝐡 ∈ (𝐀).nef) {θ : ℝ≥0} : 𝔤 (sat u T a) (sat u T (a + (θ : ℝ) • 𝐡)) ≤ (d + 1) ^ 2 * θ * 𝔤 T ⊥ := by
  obtain rfl | pos := eq_zero_or_pos θ
  · simp
  have d0 := d.cast_nonneg (α := ℝ); have θ0 := NNReal.coe_pos.2 pos
  have nef {x : ℝ} (p : x ≤ d + 2) : a - x • 𝐡 ∈ (𝐀).nef := by convert add_mem l ((𝐀).nef.smul_mem (sub_nonneg.2 p) (show 𝐡 ∈ _ from (𝐀).mem)) using 1; module
  let n := ⌊θ⁻¹⌋₊; have low : (n * θ : ℝ) ≤ 1 := mod_cast (NNReal.le_inv_iff_mul_le pos.ne').1 (Nat.floor_le zero_le)
  let M (j : ℕ) := sat u T (a + (θ : ℝ) • 𝐡 - (j * θ : ℝ) • 𝐡)
  have chain := QuaternionForms.Gauge.sum_chain' 𝔤 (X := M) (fun i j le => sat_anti k (sub_le_sub_left (smul_le_smul_of_nonneg_right (by gcongr) large.nonneg) _)) (n + 1)
  have each j (m : j ∈ range (n + 1)) : 𝔤 (sat u T a) (sat u T (a + (θ : ℝ) • 𝐡)) ≤ (d + 1) * 𝔤 (M (j + 1)) (M j) := by
    obtain rfl | p := j.eq_zero_or_pos
    · simpa [M] using le_mul_of_one_le_left' le_add_self
    have small : (j * θ : ℝ) ≤ 1 := by grw [mem_range_succ_iff.1 m, low]
    convert gap_step k (T := T) (g := (j * θ : ℝ) • 𝐡) (a := a + (θ : ℝ) • 𝐡 - ((j + 1 : ℕ) * θ : ℝ) • 𝐡) (b := a + (θ : ℝ) • 𝐡 - (j * θ : ℝ) • 𝐡)
      ⟨j * θ, by positivity, Set.mem_of_eq_of_mem (sub_self _) (zero_mem _)⟩ (by convert nef (x := (d + 1) * (j * θ) - θ) (by nlinarith) using 1; module) using 3 <;> module
  have sum := card_nsmul_le_sum _ _ _ each
  grw [← mul_sum, chain, QuaternionForms.Gauge.anti_right _ (Y := M 0) bot_le, card_range, nsmul_eq_mul,
    len_sat k ⟨1, one_pos, Set.mem_of_eq_of_mem (show _ - (1 : ℝ) • 𝐡 = _ by module) (nef (x := n * θ + 1) (by linarith))⟩ large] at sum
  have one : (1 : ℝ≥0∞) ≤ θ * (n + 1 : ℕ) := mod_cast (inv_le_iff_one_le_mul₀' pos).1 (Nat.lt_succ_floor θ⁻¹).le
  refine (le_mul_of_one_le_left' one).trans ((mul_assoc ..).trans_le ((mul_le_mul' le_rfl sum).trans_eq (by ring)))

variable (h u T) in
def beyondRow : ℕ → Submodule R V
  | 0 => (𝔤).closure T
  | n + 1 => (𝔤).closure (⨆ i, (beyondRow n).map (u ((exists_skoda (X := X) (g := 𝐡) .polar).choose i)))

variable (u T) in
def early (a : Deg h) : Submodule R V := ⨅ n, sat u (beyondRow h u T n) (a + n • 𝐡)

theorem sat_le_early (l : a - d • 𝐡 ∈ (𝐀).nef) : sat u T a ≤ early u T a := le_iInf fun n => by
  induction n with
  | zero => rw [zero_smul, add_zero]; exact sat_mono (QuaternionForms.Gauge.le_closure ..)
  | succ n ih =>
  obtain ⟨mem, -, skoda⟩ := (exists_skoda (X := X) (g := 𝐡) .polar).choose_spec
  refine fun v x => mem_sat.2 fun s m => QuaternionForms.Gauge.le_closure _ _ ?_
  obtain ⟨w, each, rfl⟩ := skoda (a := a + n • 𝐡) (by convert add_mem l (nsmul_mem (show 𝐡 ∈ _ from (𝐀).mem) n) using 1; module) s (by rwa [add_assoc, ← succ_nsmul])
  rw [act_sum k univ fun i => mul_mem_sections₂ (each i).1 (mem i), LinearMap.sum_apply]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨_, mem_sat.1 (ih x) _ (each i).1, by rw [(each i).2.eq, k.mul (mem i) (each i).1]; rfl⟩

theorem early_keeps {s} (m : s ∈ secs X (a - b).1) : early u T a ≤ (early u T b).comap (u s) := fun _ x =>
  (Submodule.mem_iInf _).2 fun n => sat_keeps k (by rwa [add_sub_add_right_eq_sub]) ((Submodule.mem_iInf _).1 x n)

omit k in
theorem finite_beyond (fin : 𝔤 T ⊥ ≠ ∞) : ∀ n, 𝔤 (beyondRow h u T n) ⊥ ≠ ∞
  | 0 => (QuaternionForms.Gauge.closure_left ..).trans_ne fin
  | n + 1 => (QuaternionForms.Gauge.closure_left ..).trans_ne <| ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => finite_beyond fin n)
    ((QuaternionForms.Gauge.iSup_le_sum ..).trans (sum_le_sum fun _ _ => (QuaternionForms.Gauge.map_bot ..).trans_le (QuaternionForms.Gauge.anti_right _ bot_le)))

omit k in
theorem exists_ample (X : Summit.Model P d) (a : Deg h) : ∃ n : ℕ, IsAmple (X.self.all.rich h) (a + n • 𝐡) := by
  obtain ⟨c, x, -⟩ := a.2
  obtain ⟨n, l⟩ := exists_nat_gt c
  exact ⟨n, n - c, sub_pos.2 l, Set.mem_of_eq_of_mem (s := (X.self.all.rich h).nef) (show _ - (n - c) • 𝐡 = c • 𝐡 + a by module) x⟩

theorem finite_early (large : IsLarge h.1) (fin : 𝔤 T ⊥ ≠ ∞) (a : Deg h) : 𝔤 (early u T a) ⊥ ≠ ∞ := let ⟨n, am⟩ := exists_ample X a
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (finite_beyond fin n)) ((QuaternionForms.Gauge.mono_left _ (iInf_le _ n)).trans (len_sat k am large))

end FormsAsCovers.Summit.Far.Subquotient₃
