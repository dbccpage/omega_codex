import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.ProperOnRays
noncomputable section
namespace ArtinSoluble.X.SimplicialFan
open ArtinGalois.TFan
variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Group G] {act : G →* (E ≃L[ℝ] E)} {Ω S : Set E}

variable (Ω S) in
structure IsNet : Prop where
  sub : S ⊆ Ω
  ex : ∃ ℓ : E →L[ℝ] ℝ, ∀ s ∈ S, 1 ≤ ℓ s
  fin : ∀ C : ℝ, {s ∈ S | ‖s‖ ≤ C}.Finite
  coercive₂ : ∀ C : ℝ, ∃ c > 0, ∀ ℓ : E →L[ℝ] ℝ, (∀ s ∈ S, 1 ≤ ℓ s) → ‖ℓ‖ ≤ C → ∀ x ∈ Ω, ‖x‖ ≤ c * ℓ x

namespace Net
open MeasureTheory Filter Topology Set Metric
open scoped Pointwise
variable {x y : E}

variable (Ω) in
def under (x : E) : Set E := {y ∈ Ω | x - y ∈ Ω}

variable (Ω) in
def Close (x y : E) : Prop := x + x - y ∈ Ω ∧ y + y - x ∈ Ω

theorem act_mul (γ δ : G) : act (γ * δ) x = act γ (act δ x) := by rw [map_mul]; rfl

theorem act_one : act 1 x = x := by rw [map_one]; rfl

theorem act_inv (γ : G) : act γ⁻¹ (act γ x) = x := by rw [← act_mul, inv_mul_cancel, act_one]

theorem exists_close (op : IsOpen Ω) (pr : ProperOn act Ω) {V : Set E} (cl : closure V ⊆ Ω) (inv : ∀ γ, ∀ x ∈ V, act γ x ∈ V) :
    ∃ S ⊆ V, (∀ γ, ∀ s ∈ S, act γ s ∈ S) ∧ (∀ x ∈ V, ∃ s ∈ S, Close Ω s x) ∧ ∀ C : ℝ, {s ∈ S | ‖s‖ ≤ C}.Finite := by
  have mv {γ x y} (h : Close Ω x (act γ y)) : Close Ω (act γ⁻¹ x) y := by
    simpa only [Close, map_sub, map_add, act_inv] using And.imp (pr.1 γ⁻¹ _) (pr.1 γ⁻¹ _) h
  obtain ⟨T, hT⟩ := zorn_subset {T | T ⊆ V ∧ T.Pairwise fun x y => ∀ γ, ¬ Close Ω (act γ x) y} fun c h ch =>
    ⟨⋃₀ c, ⟨sUnion_subset fun _ m => (h m).1, (pairwise_sUnion ch.directedOn).2 fun _ m => (h m).2⟩, fun _ => subset_sUnion_of_mem⟩
  let S := {s | ∃ γ, ∃ t ∈ T, act γ t = s}
  have sub : S ⊆ V := fun _ ⟨γ, t, m, e⟩ => e ▸ inv γ t (hT.1.1 m)
  refine ⟨S, sub, fun γ s ⟨δ, t, m, e⟩ => ⟨γ * δ, t, m, by rw [act_mul, e]⟩, fun x m => ?_, fun C => ?_⟩
  · by_contra n
    exact n ⟨x, ⟨1, x, hT.mem_of_prop_insert ⟨insert_subset m hT.1.1, hT.1.2.insert fun t m _ =>
      ⟨fun γ c => n ⟨_, ⟨_, t, m, rfl⟩, mv (And.symm c)⟩, fun γ c => n ⟨_, ⟨_, t, m, rfl⟩, c⟩⟩⟩, act_one⟩, by simpa [Close] using cl (subset_closure m)⟩
  refine (((isCompact_closedBall (0 : E) C).inter_right (isClosed_closure (s := V))).induction_on (p := fun K => (S ∩ K).Finite) (by simp)
    (fun _ _ le h => h.subset (inter_subset_inter_right _ le)) (fun _ _ a b => inter_union_distrib_left S _ _ ▸ a.union b) fun z m => ?_).subset
    fun s h => ⟨h.1, mem_closedBall_zero_iff.2 h.2, subset_closure (sub h.1)⟩
  have nz := op.mem_nhds (cl m.2)
  have ev := Continuous.tendsto' (f := fun p : E × E => p.1 + p.1 - p.2) (by fun_prop) (z, z) z (by simp) nz
  rw [nhds_prod_eq] at ev
  obtain ⟨K, ⟨n, c⟩, h⟩ := (compact_basis_nhds z).prod_self.mem_iff.1 (mem_map.1 ev)
  replace h {x y} (a : x ∈ K) (b : y ∈ K) : x + x - y ∈ Ω := h (mk_mem_prod a b)
  refine ⟨K, mem_nhdsWithin_of_mem_nhds n, ?_⟩
  obtain e | ⟨_, ⟨γ, t, m, rfl⟩, k⟩ := (S ∩ K).eq_empty_or_nonempty
  · exact e ▸ finite_empty
  refine ((pr.2 K (fun x m => by simpa using h m m) c).image (act · (act γ t))).subset ?_
  rintro _ ⟨⟨δ, u, m', rfl⟩, k'⟩
  obtain rfl : t = u := hT.1.2.eq m m' fun n => n (δ⁻¹ * γ) (by rw [act_mul]; exact mv ⟨h k k', h k' k⟩)
  have e : act (δ * γ⁻¹) (act γ t) = act δ t := by rw [act_mul, act_inv]
  exact ⟨_, ⟨_, ⟨_, k, e⟩, k'⟩, e⟩

variable (o : OpenCone Ω)
include o

theorem smul_mem {t : ℝ} (p : 0 < t) (h : x ∈ Ω) : t • x ∈ Ω := o.2.2.2.2.1 x h t p

theorem smul_iff {t : ℝ} (p : 0 < t) : t • x ∈ Ω ↔ x ∈ Ω := ⟨fun h => by simpa [p.ne'] using smul_mem o (inv_pos.2 p) h, smul_mem o p⟩

theorem add_mem (h : x ∈ Ω) (h' : y ∈ closure Ω) : x + y ∈ Ω := by
  rw [← smul_iff o one_half_pos, smul_add]
  exact interior_subset (o.2.1.combo_interior_closure_mem_interior (o.1.interior_eq.ge h) h' one_half_pos one_half_pos.le (add_halves 1))

theorem exists_form : ∃ ℓ : E →L[ℝ] ℝ, ∀ x ∈ Ω, ‖x‖ ≤ ℓ x := by
  have : Nonempty {ℓ : E →L[ℝ] ℝ // ∀ x ∈ closure Ω, 0 ≤ ℓ x} := ⟨0, by simp⟩
  obtain ⟨ℓ, h⟩ := (isCompact_sphere (0 : E) 1).elim_directed_cover (fun ℓ : {ℓ : E →L[ℝ] ℝ // ∀ x ∈ closure Ω, 0 ≤ ℓ x} => {x | x ∈ closure Ω → 1 < ℓ.1 x})
    (fun ℓ => by simp only [imp_iff_not_or]; exact isClosed_closure.isOpen_compl.union (isOpen_lt continuous_const ℓ.1.continuous))
    (fun x s => mem_iUnion.2 <| by
      obtain n | m := em' (x ∈ closure Ω)
      · exact ⟨this.some, fun m => (n m).elim⟩
      obtain ⟨f, u, a, b⟩ := geometric_hahn_banach_point_closed (x := -x) o.2.1.closure isClosed_closure fun n => by simp [o.2.2.2.2.2 x m n] at s
      have ray {y} (h : y ∈ Ω) {t} (p : 0 ≤ t) : u ≤ t * f y := le_on_closure (f := fun _ => u) (g := (· * f y)) (s := Ioi 0)
        (fun t p => by simpa using (b _ (subset_closure (smul_mem o p h))).le) (by fun_prop) (by fun_prop) (by simpa)
      have u0 : u ≤ 0 := by simpa using ray o.2.2.1.some_mem le_rfl
      have p : 0 < f x := by simpa using a.trans_le u0
      refine ⟨⟨(2 / f x) • f, fun y h => mul_nonneg (by positivity) (le_on_closure (f := 0) (g := f) (fun y h => not_lt.1 fun (n : f y < 0) => ?_)
        continuousOn_const f.continuous.continuousOn h)⟩, by simp [p.ne']⟩
      have := ray h (div_nonneg_of_nonpos (show u - 1 ≤ 0 by linarith) n.le)
      rw [div_mul_cancel₀ _ n.ne] at this
      linarith)
    fun a b => ⟨⟨a.1 + b.1, fun x m => add_nonneg (a.2 x m) (b.2 x m)⟩, fun x h m => lt_add_of_lt_of_nonneg (h m) (b.2 x m),
      fun x h m => lt_add_of_nonneg_of_lt (a.2 x m) (h m)⟩
  refine ⟨ℓ, fun x m => ?_⟩
  have p := norm_pos_iff.2 (ne_of_mem_of_not_mem m o.2.2.2.1)
  have := (@h (‖x‖⁻¹ • x) (by simp [norm_smul, p.ne']) (subset_closure (smul_mem o (inv_pos.2 p) m))).le
  rwa [map_smul, smul_eq_mul, one_le_inv_mul₀ p] at this

theorem nonneg (ℓ : E →L[ℝ] ℝ) (h : ∀ x ∈ Ω, ∃ t > (0 : ℝ), ∃ s, 0 ≤ ℓ s ∧ Close Ω s (t • x)) (m : x ∈ Ω) : 0 ≤ ℓ x := by
  obtain ⟨f, hf⟩ := exists_form o
  have key (n : ℕ) : -ℓ x ≤ (3 / 4) ^ n * ‖ℓ‖ * f x := by
    induction n generalizing x with
    | zero => simpa using (neg_le_abs _).trans (ℓ.le_opNorm_of_le (hf x m))
    | succ n ih =>
      obtain ⟨t, p, s, a, b, c⟩ := h x m
      replace b := mul_nonneg (show 0 ≤ (3 / 4) ^ n * ‖ℓ‖ by positivity) ((norm_nonneg _).trans (hf _ b))
      replace c := ih c
      simp only [map_sub, map_add, map_smul, smul_eq_mul] at b c
      exact le_of_mul_le_mul_left (by rw [pow_succ]; linarith) p
  simpa using ge_of_tendsto' (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_const _).mul_const _) key

theorem under_mono (h : y - x ∈ Ω) : under Ω x ⊆ under Ω y := fun z m => ⟨m.1, by simpa using add_mem o h (subset_closure m.2)⟩

theorem under_open : IsOpen (under Ω x) := o.1.inter (o.1.preimage (continuous_sub_left x))

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem ne_top : μ (under Ω x) ≠ ⊤ := by
  obtain ⟨f, h⟩ := exists_form o
  exact (isBounded_iff_forall_norm_le.2 ⟨f x, fun y (m : y ∈ under Ω x) => by
    linarith [h y m.1, h _ m.2, norm_nonneg (x - y), f.map_sub x y]⟩).measure_lt_top.ne

theorem exists_scale (m : x ∈ Ω) : ∃ t > (0 : ℝ), μ (under Ω (t • x)) = 1 ∧ (1 ≤ μ (under Ω x) → t ≤ 1) := by
  have := nontrivial_of_ne _ _ (ne_of_mem_of_not_mem m o.2.2.2.1)
  have half := smul_mem o one_half_pos m
  have p := ENNReal.toReal_pos ((under_open o (x := x)).measure_ne_zero μ ⟨_, half, by convert half using 1; module⟩) (ne_top o μ)
  have e {t : ℝ} (p : 0 < t) : under Ω (t • x) = t • under Ω x := Set.ext fun y => by
    rw [← smul_inv_smul₀ p.ne' y, smul_mem_smul_set_iff₀ p.ne']
    simp only [under, mem_setOf, ← smul_sub, smul_iff o p]
  have q := Real.rpow_pos_of_pos (inv_pos.2 p) (Module.finrank ℝ E)⁻¹
  refine ⟨_, q, ?_, fun h => Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ (ENNReal.toReal_mono (ne_top o μ) h)) (by positivity)⟩
  rw [e q, μ.addHaar_smul_of_nonneg q.le, Real.rpow_inv_natCast_pow (by positivity) Module.finrank_pos.ne', ← ENNReal.toReal_eq_one_iff,
    ENNReal.toReal_ofReal_mul _ _ (by positivity), inv_mul_cancel₀ p.ne']

theorem closure_sub : closure {x | μ (under Ω x) = 1} ⊆ Ω := fun z h => by
  obtain ⟨x, m⟩ := o.2.2.1
  obtain ⟨t, anti, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have : 1 ≤ μ (⋂ n, under Ω (z + t n • x)) := by
    rw [Antitone.measure_iInter (s := fun n => under Ω (z + t n • x))
      (antitone_nat_of_succ_le fun n => under_mono o (by simpa [sub_smul] using smul_mem o (sub_pos.2 (anti n.lt_add_one)) m))
      (fun _ => (under_open o).nullMeasurableSet) ⟨0, ne_top o μ⟩]
    refine le_iInf fun n => ?_
    obtain ⟨y, a, b⟩ := _root_.mem_closure_iff.1 h _ (o.1.preimage (continuous_sub_left (z + t n • x))) (by simpa using smul_mem o (pos n) m)
    exact (Eq.ge b).trans (measure_mono (under_mono o a))
  obtain ⟨y, hy⟩ := nonempty_iInter.1 (nonempty_of_measure_ne_zero (one_pos.trans_le this).ne')
  simpa using add_mem o (hy 0).1 (mem_closure_of_tendsto (((lim.smul_const x).const_add z).sub_const y) (.of_forall fun n => (hy n).2))

theorem growth (m : x ∈ Ω) : ∃ R > (0 : ℝ), ∀ u ∈ Ω, ‖u‖ = 1 → 1 ≤ μ (under Ω (x + x + R • u)) := by
  obtain ⟨r, p, h⟩ := Metric.isOpen_iff.1 o.1 x m
  obtain ⟨n, lt⟩ := ENNReal.exists_nat_mul_gt (measure_ball_pos μ 0 p).ne' ENNReal.one_ne_top
  refine ⟨(n + 1) * (r + r), by positivity, fun u hu e => lt.le.trans (le_trans ?_
    (measure_mono (s := ⋃ k ∈ Finset.range n, ball (x + ((k + 1) * (r + r)) • u) r) (iUnion₂_subset fun k hk y hy => ?_)))⟩
  · rw [measure_biUnion_finset (fun i _ j _ ne => ball_disjoint_ball ?_) fun _ _ => measurableSet_ball]
    · simp [μ.addHaar_ball_center (x + _)]
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, e, mul_one, ← sub_mul, add_sub_add_right_eq_sub, norm_mul]
    exact (Real.le_norm_self _).trans (le_mul_of_one_le_left (norm_nonneg _) (Nat.pairwise_one_le_dist ne))
  have mem {v} (a : ‖v‖ < r) {t : ℝ} (q : 0 < t) : x + v + (t * (r + r)) • u ∈ Ω :=
    add_mem o (h (by simpa)) (subset_closure (smul_mem o (by positivity) hu))
  constructor
  · convert mem (mem_ball_iff_norm.1 hy) k.cast_add_one_pos using 1; module
  · convert mem (mem_ball_iff_norm'.1 hy) (t := n - k) (by simpa using hk) using 1; module

end Net

open Net MeasureTheory in
theorem exists_net (o : OpenCone Ω) (pr : ProperOn act Ω) (det : ∀ γ, |LinearMap.det (act γ).toLinearEquiv.toLinearMap| = 1) :
    ∃ S, IsNet Ω S ∧ ∀ γ, ∀ s ∈ S, act γ s ∈ S := by
  borelize E
  have cl := closure_sub o volume
  obtain ⟨S, sub, inv, near, fin⟩ := exists_close o.1 pr cl fun γ x h => by
    have m {y} : act γ⁻¹ y ∈ Ω ↔ y ∈ Ω := ⟨fun h => by simpa only [act_inv] using pr.1 γ⁻¹⁻¹ _ h, pr.1 _ y⟩
    have : under Ω (act γ x) = (act γ⁻¹).toLinearEquiv.toLinearMap ⁻¹' under Ω x :=
      Set.ext fun y => m.symm.and (m.symm.trans (by rw [map_sub, act_inv]; rfl))
    rwa [Set.mem_setOf, this, Measure.addHaar_preimage_linearMap _ (abs_ne_zero.1 ((det _).trans_ne one_ne_zero)), abs_inv, det, inv_one,
      ENNReal.ofReal_one, one_mul]
  have le : S ⊆ Ω := sub.trans (subset_closure.trans cl)
  refine ⟨S, ⟨le, ?_, fin, fun C => ?_⟩, inv⟩
  · obtain ⟨f, hf⟩ := exists_form o
    obtain ⟨ε, p, h⟩ : ∃ ε > 0, ∀ s ∈ S, ε ≤ ‖s‖ := by
      simpa [Metric.mem_closure_iff] using show 0 ∉ closure S from fun h => o.2.2.2.1 (cl (closure_mono sub h))
    exact ⟨ε⁻¹ • f, fun s m => (one_le_inv_mul₀ p).2 ((h s m).trans (hf s (le m)))⟩
  obtain ⟨z, m⟩ := o.2.2.1
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt (a := (1 / 8 : ℝ)) (by norm_num) (C * ‖z‖)
  replace m := Net.smul_mem o ε0 m
  obtain ⟨R, R0, big⟩ := growth o volume m
  refine ⟨4 * R, by positivity, fun ℓ h n x hx => ?_⟩
  have p := norm_pos_iff.2 (ne_of_mem_of_not_mem hx o.2.2.2.1)
  have hu := Net.smul_mem o (inv_pos.2 p) hx
  have pos {y} : y ∈ Ω → 0 ≤ ℓ y := nonneg o ℓ fun y m => (exists_scale o volume m).imp fun t a =>
    ⟨a.1, (near _ a.2.1).imp fun s b => ⟨zero_le_one.trans (h s b.1), b.2⟩⟩
  have half {y} (m : y ∈ Ω) (b : 1 ≤ volume (under Ω y)) : 1 / 2 ≤ ℓ y := by
    obtain ⟨t, -, e, le⟩ := exists_scale o volume m
    obtain ⟨s, hs, -, c⟩ := near _ e
    have := pos c
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at this
    linarith [h s hs, mul_le_of_le_one_left (pos m) (le b)]
  have := half (Net.add_mem o (Net.add_mem o m (subset_closure m)) (subset_closure (Net.smul_mem o R0 hu))) (big _ hu (by simp [norm_smul, p.ne']))
  simp only [map_add, map_smul, smul_eq_mul] at this
  rw [← one_le_inv_mul₀ p]
  linarith [mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans (ℓ.le_of_opNorm_le n z)) ε0.le]

end ArtinSoluble.X.SimplicialFan
