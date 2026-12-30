import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.FinitePartDivisorBound
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.TubeCoordinates
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.LeafPoint
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.LevelAddresses

namespace FormsAsCovers.Infinity.Deep

open Grand Grand.𝔸 Grand.Chain Grand.Limit Grand.Entry Tests.Flat FormsAsCovers.Tube Set Filter Topology Metric WithLp
open Patch (InPatch HasCells rho toBlurred)
open scoped Matrix

variable {n N : ℕ} [NeZero N] {ε w τ : ℝ}

section

variable {c : Chain n} {g : Label n} {b : BlurredBall n n}

theorem entry_level {a w : ℝ} (hw : 0 < w) (small : 2 * w ≤ 2⁻¹) (s : Stays (seen c g)) (d : n * dist g std ≤ 8⁻¹) (l : c.zp N < duration (seen c g))
    (e : ∀ t ≠ 0, arrive c (comb g (int t)) = a - age (seen c g) t) :
    (Accurate (seen c g) N → ∀ i, entry c _ 1 w (mark N (Pi.single i 1) (g i)) ≤ a) ∧
    Patch.AtomicNoShortPointBefore c N (a + duration (seen c g) - c.zp N) := by
  have eq : Chain.join (frame g) 1 • seen c g = c := smul_inv_smul ..
  obtain ⟨a', S, e'⟩ := exists_spans s d
  obtain ⟨k, z⟩ : ∃ k : Fin n → ℤ, k ≠ 0 := ⟨Pi.single ⟨0, Nat.pos_of_ne_zero c.dim_ne_zero⟩ 1, by simp⟩
  obtain rfl : a = a' := by linarith [e k z, e' k z]
  generalize seen c g = c' at *
  have sharp : c.z = 0 := by simp [← eq, s.sharp]
  have L i := ((S 1).lone sharp le_rfl d (Finset.mem_univ i)).1
  rw [show c.zp N = c'.zp N by simp [← eq]] at l ⊢
  have r : c'.G ((Chain.join (frame g) 1)⁻¹ • Chain.origin n) = start c' - a := by
    have := enter_smul (frame g) 1 (ι_eq_zero.not.2 z) (s.start_mem.2.ge (ι_mem k))
    rw [eq, frame_mulVec d] at this
    linarith [this.symm.trans (e k z), age_eq (c := c') z]
  have zp := c'.fibreWeight_nonneg N
  have early {t} (k : t < a + duration c' - c'.zp N) : t ∈ c.times N ∧ c.group N t = c.group 1 t := by
    have m := c'.mem_times_smul 1 .. |>.1 (eq.symm ▸ (S 1).atomic (t := t) (by linarith))
    have q := s.clock_one_eq_self l (by rw [duration] at k; linarith) m
    subst eq
    refine ⟨(c'.mem_times_smul ..).2 (q ▸ c'.timeChange_mem_times 1 N m), AddSubgroup.ext fun x => ?_⟩
    rw [← mulVec_inv (Chain.join (frame g) 1) x, Chain.mem_group_smul, Chain.mem_group_smul, ← c'.group_timeChange 1 N m, q]
  have move {t k} : mark N k (comb g (int k)) ∈ (Window.int N).image (c.group 1 t) ↔
      mark N k (int k) ∈ (Window.int N).image (c'.group 1 (t + (start c' - a))) := by
    simp [Window.mem_image, ← r, ← Chain.mem_group_smul, eq, Chain.join_mulVec, frame_mulVec d, mark]
  have point {t k v} (q : t < a + duration c' - c'.zp N) (m : mark N k v ∈ c.atoms _ t) : v ∈ pts c t :=
    let ⟨x, m, e, f⟩ := mark_mem.1 m; ⟨x, (early q).2 ▸ m, e, integral_of_address f⟩
  refine ⟨fun A i => entry_le_of_sharp sharp hw (fun t q _ y m w => Prod.ext (ofLp_injective 2 ?_) w.1) ?_ fun w => ?_,
    fun t q => ⟨(S 1).atomic (by linarith), fun x m f short => ?_⟩⟩
  · have : y = mark N 0 y.1 := Prod.ext rfl (w.1.trans (by ext; simp [mark]))
    exact ((L i).clear t (by linarith)).2 _ (point (by linarith) (this ▸ m)) (by simpa using ((norm_ofLp_le _).trans w.2).trans_lt (c := 2⁻¹) (by linarith))
  · rw [Chain.atoms, (early (by linarith)).2]
    have := (move (t := a)).2 (by rw [add_sub_cancel]; exact mark_mem.2 (A (Pi.single i 1)))
    rwa [int_single, comb_single] at this
  · have a : 7 / 8 ≤ ‖g i‖ := by simpa using le_norm_comb (k := Pi.single i 1) d
    have b : ‖g i‖ ≤ 4⁻¹ := by simpa [mark] using (norm_ofLp_le _).trans (w.2.trans (c := 4⁻¹) (by linarith))
    linarith
  have zero : real x = 0 := by
    have := ((S 1).clear le_rfl d t (by linarith)).2 (real (N • x)).ofLp ⟨_, nsmul_mem m N, rfl, f⟩
      (mem_ball_zero_iff.2 ((norm_ofLp_le _).trans_lt (by rw [map_nsmul]; exact norm_nsmul_le.trans_lt short)))
    rwa [ofLp_eq_zero, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero_iff_right (NeZero.ne _)] at this
  have fix : (Chain.join (frame g) 1).1 *ᵥ x = x := by rw [← vec_real_finite x, zero, Chain.join_mulVec]; simp
  rw [← fix, ← eq, Chain.mem_group_smul, r] at m
  have := s.mem_lattice (NeZero.ne N) l (by rw [duration] at q; linarith) (nsmul_mem m N) (by rw [map_nsmul, zero, smul_zero]) f
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_mem_lattice_iff (NeZero.ne _), inv_mul_cancel₀ (NeZero.ne _)] at this
  exact ⟨zero, this⟩

theorem exists_wait (n : ℕ) : ∃ C, ∀ {c : Chain n} {b ε w τ v}, InPatch c ε b → n * ε ≤ 2⁻¹ → 0 < w → 2 * w ≤ 2⁻¹ → spread c τ ≤ w →
    (∀ t, 2 * w ≤ dist (comb (labelOf b) (int t)) v) → τ - C * c.z ≤ T c w v := by
  obtain ⟨C, -, H⟩ := exists_le_G_round n
  refine ⟨C, fun {c b ε w τ v} h l hw l' s far => ?_⟩
  have := H (toBlurred h.1) (M := 1) (u := vec (toLp 2 v) 0) hw s (((h.free l _).mono le_rfl l').apart 1) fun t m => .inr (by
    obtain ⟨k, rfl⟩ := ((toBlurred h.1).mem_lattice (t := t) (d := 1)).1 (by simpa using m)
    grw [Patch.real_atom, one_mul, ← norm_ofLp_le, far k, dist_eq_norm, comb_labelOf]
    simp only [one_mul, Rat.cast_intCast, real_vec]; rfl)
  simpa [T, entry_one, Window.point] using this

theorem le_stop (h : InPatch c ε b) (l : n * ε ≤ 2⁻¹) (s : spread c τ ≤ 16⁻¹) : τ ≤ (Atoms.ofBlurred h.1 (.of 6 1)).stop 16⁻¹ := by
  refine (Atoms.le_stop _ (by simp)).2 ⟨by simp [c.times_of_z_pos _ h.1.z_pos], s, fun (a : Fin n → ℤ) ne w => ?_⟩
  have : ‖b.pos (fun i => a i / (6 : ℕ)) - 0‖ ≤ 16⁻¹ := w.2
  rw [show (fun i => (a i / (6 : ℕ) : ℝ)) = (6⁻¹ : ℝ) • fun i => (a i : ℝ) by ext; simp [div_eq_inv_mul], map_smul, sub_zero, norm_smul] at this
  norm_num at this
  linarith [h.half_le l ne]

def off (n : ℕ) : Set (Fin n → ℝ) := closedBall 0 1 \ thickening 4⁻¹ (int '' univ)

theorem exists_stays {X Y : ℝ} (s : c.z = 0) (hw : 0 < w) (l : 2 * w ≤ 16⁻¹) (l' : n * (2 * w) ≤ 16⁻¹) (C : Tests.Flat.Clear c (off n) X) (lt : Y < X)
    (h : ∀ i, ∃ v, dist v (std i) ≤ w ∧ T c w v ≤ Y) : ∃ g, dist g std ≤ 2 * w ∧ Spans c .univ 1 g Y X := by
  have tiny := C.tiny le_rfl
  have ex i : ∃ u, dist u (std i) ≤ 2 * w ∧ u ∈ pts c Y := by
    obtain ⟨v, d, k⟩ := h i
    have far : w < ‖v‖ := by linarith [far_of_near norm_std.ge (d.trans (by linarith))]
    obtain ⟨t, q, u, m, (d' : dist u v ≤ w), z⟩ : ∃ t < X, ∃ u ∈ pts c t, u ∈ closedBall v w ∧ u ≠ 0 := by
      contrapose! lt
      exact (le_T s hw far fun t q => ⟨(C t q).1, lt t q⟩).trans k
    have L : EntersWithoutShortVector c u X := ⟨s, (mem_pts_iff z m).2 le_rfl, ((mem_pts_iff z m).1 m).trans_lt q, tiny⟩
    exact ⟨u, by linarith [dist_triangle u v (std i)], (mem_pts_iff z m).2 ((le_T s hw far (L.clear_near.mono
      ((closedBall_subset_ball' (by linarith [dist_comm u v])).trans subset_union_left))).trans k)⟩
  choose g near mem using ex
  have near : dist g std ≤ 2 * w := (dist_pi_le_iff (by positivity)).2 near
  refine ⟨g, near, lt, fun _ => mem _, by simp, fun k => (C _ k).1, fun {t v} k q r => ?_⟩
  by_cases th : v ∈ thickening 4⁻¹ (int '' univ)
  swap
  · exact ⟨0, fun _ _ => rfl, by simp [(C t k).2 v q ⟨by simpa, th⟩]⟩
  obtain ⟨-, ⟨j, -, rfl⟩, d⟩ := mem_thickening_iff.1 th
  have S : Spans c .univ (-1) g _ _ := ⟨lt, fun _ => mem _, by simp, fun k => (C _ k).1, fun {_ v} _ _ _ => by linarith [norm_nonneg v]⟩
  have e := dist_comb g std (int j)
  grw [comb_std, near, show ‖int j‖ ≤ 2 by linarith [norm_le_insert v (int j), dist_eq_norm v (int j)]] at e
  exact ⟨j, by simp, tiny.eq (S.comb_mem (by simp)) q lt k (by linarith [dist_triangle_right (comb g (int j)) v (int j)])⟩

end

variable {P : Type} [Divisors P] {c : P → Chain n}

theorem exists_least {α : Type} [TopologicalSpace α] {f : α → P → ℝ} {K : Set α} (h : FlatFam univ f) (k : IsCompact K) (ne : K.Nonempty) :
    ∃ Y : P → ℝ, (∃ H, Dominates H Y) ∧ ∀ p, (∃ a ∈ K, f a p = Y p) ∧ ∀ a ∈ K, Y p ≤ f a p :=
  let ⟨_, c, e⟩ := h.2.exists_sup k ne
  ⟨_, ⟨_, c.dominates.neg⟩, fun p => ⟨(e p trivial).1.imp fun _ k => ⟨k.1, neg_eq_iff_eq_neg.1 k.2⟩, fun a m => neg_le.1 ((e p trivial).2 ⟨a, m, rfl⟩)⟩⟩

theorem dominated_min {u v : P → ℝ} : (∃ H, Dominates H u) → (∃ H, Dominates H v) → ∃ H, Dominates H fun p => min (u p) (v p)
  | ⟨_, a⟩, ⟨_, b⟩ => (dominated_max ⟨_, a.neg⟩ ⟨_, b.neg⟩).imp fun _ d => by simpa [max_neg_neg] using d.neg

theorem exists_lasting (U : IsUnits c) : ∃ (X : P → ℝ) (C : ℝ), ∃ w > 0, (∃ H, Dominates H X) ∧
    (∀ p, (c p).z = 0 → Tests.Flat.Clear (c p) (off n) (X p)) ∧
    (∀ p g a b, (c p).z = 0 → n * dist g std ≤ 32⁻¹ → Spans (c p) .univ 2 g a b → b ≤ X p) ∧
    ∀ p ε b τ, InPatch (c p) ε b → n * ε ≤ 32⁻¹ → spread (c p) τ ≤ w → τ - C * (c p).z ≤ X p := by
  have : NeZero n := ⟨(c (Divisors.nonempty P).some).dim_ne_zero⟩
  obtain ⟨C, E⟩ := U.estimates
  obtain ⟨C', wait⟩ := exists_wait n
  obtain ⟨r, hr, sub⟩ := Metric.eventually_nhds_iff_ball.1 ((Continuous.tendsto' (f := fun v : Fin n → ℝ => ‖toLp 2 v‖) (by fun_prop) 0 0 (by simp)).eventually_le_const
    (u := 32⁻¹) (by simp))
  obtain ⟨w, hw, wr, wd⟩ : ∃ w > 0, w < r ∧ w < 32⁻¹ / 12 := by simpa using exists_between (lt_min hr (show (0 : ℝ) < 32⁻¹ / 12 by simp))
  have far {v} (m : v ∈ off n) t : 4⁻¹ ≤ dist v (int t) := not_lt.1 fun k => m.2 (mem_thickening_iff.2 ⟨_, ⟨t, trivial, rfl⟩, k⟩)
  have long {v} (m : v ∈ off n) : w < ‖v‖ := by linarith [show 4⁻¹ ≤ ‖v‖ by simpa using far m 0]
  have miss {v} (m : v ∈ off n) {g : Label n} (d : n * dist g std ≤ 32⁻¹) t : 2 * w ≤ dist (comb g (int t)) v := by
    have := dist_comb g std (int t)
    grw [comb_std, d] at this
    linarith [far m t, dist_triangle_left v (int t) (comb g (int t)), norm_le_insert v (int t), dist_eq_norm v (int t), mem_closedBall_zero_iff.1 m.1]
  obtain ⟨X, dX, eX⟩ := exists_least (U.fam_entry (.of 6 1) (32⁻¹ / 12) univ) (isCompact_shell 32⁻¹) (nonempty_shell (c (Divisors.nonempty P).some) (by simp))
  obtain ⟨Y, dY, eY⟩ := exists_least (K := off n) (U.fam_T w univ) ((isCompact_closedBall ..).diff isOpen_thickening) ⟨fun _ => 2⁻¹, by norm_num, fun m => by
    obtain ⟨-, ⟨t, -, rfl⟩, d⟩ := mem_thickening_iff.1 m
    have : |2⁻¹ - (t 0 : ℝ)| < 4⁻¹ := (dist_le_pi_dist (fun _ => (2⁻¹ : ℝ)) (int t) 0).trans_lt d
    have : (0 : ℝ) < t 0 ∧ (t 0 : ℝ) < 1 := by constructor <;> linarith [abs_lt.1 this]
    norm_cast at this; omega⟩
  have low p (A : Atoms (c p) (.of 6 1)) {τ} (l : τ ≤ A.stop 16⁻¹) (s : spread (c p) τ ≤ w) : τ - (C + 2) * (c p).z ≤ X p := by
    obtain ⟨x, m, q⟩ := (eX p).1
    have := (E p).le_entry_shell (A := A) one_ne_zero (δ := 32⁻¹ / 12) (by simp) (by norm_num) m
    rw [(c p).fibreWeight_eq_zero (c p).leg_prime.not_dvd_one, q, show (2 * 32⁻¹ : ℝ) = 16⁻¹ by norm_num] at this
    linarith [(le_cap (c := c p) (w := 32⁻¹ / 12) (by simp)).2 ⟨l, s.trans wd.le⟩]
  refine ⟨_, max (C + 2) C', w, hw, dominated_min dX dY, fun p s t q => ?_, fun p g a b s d S => le_min ?_ ?_, fun p ε b τ h l s => le_min ?_ ?_⟩
  · obtain ⟨A⟩ : Nonempty (Atoms (c p) (.of 6 1)) := inferInstance
    obtain ⟨x, m, k⟩ := exists_le_stop A s (w := 32⁻¹) (by simp)
    have C := (le_stop_iff A s (by simp)).1 (((eX p).2 x m).trans k)
    rw [lt_min_iff] at q
    exact ⟨(C t q.1).1, fun v m i => by linarith [T_le s hw (long i) (C.mono ((closedBall_subset_ball wr).trans sub) q.1.le) m, (eY p).2 v i]⟩
  · obtain ⟨A⟩ : Nonempty (Atoms (c p) (.of 6 1)) := inferInstance
    simpa [s] using low p A ((le_stop_iff A s (by simp)).2 ((S.clear one_le_two (by linarith)).mono fun v (m : ‖toLp 2 v‖ ≤ 16⁻¹) =>
      mem_ball_zero_iff.2 ((norm_ofLp_le (toLp 2 v)).trans_lt (by linarith)))) ((spread_of_sharp s _).trans_le hw.le)
  · obtain ⟨v, m, e⟩ := (eY p).1
    refine e ▸ le_T s hw (long m) fun t q => ⟨S.atomic q, fun u k near => ?_⟩
    obtain ⟨j, -, rfl⟩ := S.span q k (by linarith [norm_le_of_mem_closedBall near, mem_closedBall_zero_iff.1 m.1])
    linarith [miss m d j, mem_closedBall.1 near]
  · have := h.1.z_pos
    grw [← le_max_left]; exact low p _ (le_stop h (by linarith) (by linarith)) s
  · obtain ⟨v, m, e⟩ := (eY p).1
    have := h.1.z_pos
    grw [← le_max_right, ← e]; exact wait h (by linarith) hw (by linarith) s (miss m (by grw [dist_labelOf h, l]))

variable (c N) in
structure Finds (ε δ C : ℝ) (d : ℕ) (e : P → ℝ) : Prop where
  dominated : ∃ H, Dominates H e
  sharp {p : P} : (c p).z = 0 → 0 < e p →
    ∃ g, dist g std ≤ ε ∧ Stays (seen (c p) g) ∧ Accurate (seen (c p) g) N ∧ e p ≤ duration (seen (c p) g) - (c p).zp N
  blurred {p : P} : 0 < (c p).z → (c p).mirror.z ≤ 3 / 2 * (c p).z → 0 < e p →
    ∃ b, InPatch (c p) ε b ∧ HasCells b N (fun i => finite (diag (Pi.single i 1))) ∧ e p ≤ -((c p).z * Real.log (rho b))
  le_sharp {p : P} {g : Label n} : (c p).z = 0 → dist g std ≤ δ → Stays (seen (c p) g) → Accurate (seen (c p) g) N →
    duration (seen (c p) g) - (c p).zp N - (c p).zp d ≤ max (e p) 0
  le_of_blurredBall {p : P} {b : BlurredBall n n} : InPatch (c p) δ b → HasCells b N (fun i => finite (diag (Pi.single i 1))) →
    -((c p).z * Real.log (rho b)) - C * (c p).z ≤ e p

variable (N) in
theorem exists_finds (U : IsUnits c) (hε : 0 < ε) : ∃ δ > 0, ∃ d ≠ 0, ∃ C e, Finds N c ε δ C d e := by
  have : NeZero n := ⟨(c (Divisors.nonempty P).some).dim_ne_zero⟩
  obtain ⟨δ₁, p₁, l₁, d, hd, C₁, _, _, H⟩ := Patch.exists_divisor_le_neg_mul_log_rho (c := c) ⟨U.unit, U.bound⟩ hε
  obtain ⟨D, _, dD, -, -, Ds, Db, Dc⟩ := H N (fun i => finite (diag (Pi.single i 1))) fun _ => finite_diag_mem _
  obtain ⟨X, C₂, w₂, p₂, dX, Xc, Xs, Xb⟩ := exists_lasting U
  obtain ⟨C₃, upper⟩ := Patch.exists_entry_le_patch n
  have small {r : ℝ} (p : 0 < r) (k : ℝ) : ∀ᶠ x in 𝓝[>] 0, k * x ≤ r := eventually_small k p
  obtain ⟨w, (hw : 0 < w), w₁, w₃, w₄⟩ := (eventually_mem_nhdsWithin.and ((small hε 2).and ((small (r := 16⁻¹) (by simp) 2).and (small (r := 16⁻¹) (by simp) (n * 2))))).exists
  obtain ⟨L, pL, lL : ∀ v, ‖toLp 2 v‖ ≤ _⟩ := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.bound
  obtain ⟨δ, (hδ : 0 < δ), a₁, a₂, a₃⟩ := (eventually_mem_nhdsWithin.and ((small hw 1).and ((small p₁ 1).and (small p₁ L)))).exists
  rw [one_mul] at a₁ a₂
  have a₄ : n * δ ≤ 32⁻¹ := by grw [a₁]; linarith
  choose Y dY eY using fun i => exists_least (U.fam_T w univ) (isCompact_closedBall (std i) w) (by simp [hw.le])
  choose Z dZ eZ using fun i => exists_least ((U.fam_entry (.int N) 8⁻¹ univ).comp (k := mark N (Pi.single i 1)) (by unfold mark; fun_prop))
    (isCompact_closedBall (std i) w) (by simp [hw.le])
  obtain ⟨M, ⟨_, dM⟩, eM⟩ : ∃ M : P → ℝ, (∃ H, Dominates H M) ∧ ∀ p a, M p ≤ a ↔ ∀ i, Y i p ≤ a ∧ Z i p ≤ a :=
    ⟨Finset.univ.sup' Finset.univ_nonempty fun i => Y i ⊔ Z i, Finset.sup'_induction (p := fun u => ∃ H, Dominates H u) _ _ (fun _ a _ => dominated_max a)
      fun i _ => dominated_max (dY i) (dZ i), by simp⟩
  have cell (i : Fin n) : (Window.int N).InCell (finite (diag (Pi.single i 1))) fun j => (Pi.single i 1 : Fin n → ℤ) j := by
    simpa [diag_eq] using (Window.int N).inCell_int (Pi.single i 1)
  refine ⟨δ, hδ, d, hd, max C₁ (C₂ + C₃ - Real.log w₂), _, dominated_min ⟨_, dD⟩ ⟨_, (dX.choose_spec.sub dM).sub (U.isConvex_zp₂ N).dominates⟩,
    fun {p} s pos => ?_, fun {p} z l pos => ?_, fun {p g} s near st acc => ?_, fun {p b} h cells => ?_⟩
  · have pos := (lt_min_iff.1 pos).2
    have zp := (c p).fibreWeight_nonneg N
    have le := (eM p _).1 le_rfl
    obtain ⟨g, near, S⟩ := exists_stays (Y := M p) s hw w₃ (by linarith) (Xc p s) (by linarith) fun i => (eY i p).1.imp fun _ k => ⟨k.1, k.2.trans_le (le i).1⟩
    have fine : n * dist g std ≤ 8⁻¹ := by grw [near]; linarith
    obtain ⟨st, l⟩ := S.stays s le_rfl fine
    obtain ⟨a, S', e⟩ := exists_spans st fine
    have k : X p - min (M p) a ≤ _ := (Spans.stays (R := 1) ⟨min_lt_of_left_lt S.lt, fun m => min_rec' (_ ∈ pts (c p) ·) (S.mem m) ((S' 1).mem m), S.other, S.atomic, S.span⟩
      s le_rfl fine).2
    refine ⟨g, near.trans w₁, st, (entry_mark st fine (by linarith) e).2 fun i => (eZ i p).1.imp fun v ⟨(m : dist _ _ ≤ _), q⟩ => ⟨?_, ?_⟩, min_le_of_right_le (by linarith)⟩
    · linarith [dist_triangle_right v (g i) (std i), dist_le_pi_dist g std i]
    · linarith [(le i).2, min_le_right (M p) a]
  · exact (Dc p z l (lt_min_iff.1 pos).1.le).imp fun _ k => ⟨k.1, k.2.1, min_le_of_left_le k.2.2⟩
  · obtain l | l := le_or_gt (duration (seen (c p) g) - (c p).zp N - (c p).zp d) 0
    · exact le_max_of_le_right l
    have : NeZero d := ⟨hd⟩
    have z₁ := (c p).fibreWeight_nonneg N
    have z₂ := (c p).fibreWeight_nonneg d
    have fine : n * dist g std ≤ 8⁻¹ := by grw [near]; linarith
    have close i := (dist_le_pi_dist g std i).trans near
    obtain ⟨a, S, e⟩ := exists_spans st fine
    have h₁ := Ds p a _ s (entry_level (N := d) p₁ l₁ st fine (by linarith) e).2 fun i => by
      obtain ⟨u, r, m, q⟩ := exists_entry_eq_G (c p) one_ne_zero δ₁ (mark N (Pi.single i 1) (g i))
      refine ⟨u, ⟨m.sub_mem (cell i), r ▸ (lL (g i - std i)).trans (by grw [← dist_eq_norm, close, a₃])⟩, ?_⟩
      simpa [q] using (entry_level p₁ l₁ st fine (by linarith) e).1 acc i
    have h₂ := (eM p a).2 fun i => ⟨((eY i p).2 _ ((close i).trans a₁)).trans (T_le s hw (by linarith [far_of_near norm_std.ge ((close i).trans (by linarith))])
      (((S 1).clear le_rfl fine).mono (closedBall_subset_ball (by linarith)) (S 1).lt.le) ((S 1).mem (by simp))),
      ((eZ i p).2 _ ((close i).trans a₁)).trans ((entry_mark st fine (by linarith) e).1 acc i)⟩
    exact le_max_of_le_left (le_min (by linarith) (by linarith [Xs p g _ _ s (by grw [near, a₄]) (S 2)]))
  have z := h.1.z_pos
  have r := Patch.rho_pos h.1
  refine le_min (by grw [← le_max_left]; exact Db p b (h.mono a₂) cells) ?_
  obtain ⟨τ, e⟩ : ∃ τ, Real.exp (τ / (c p).z) = √b.q.trace :=
    ⟨(c p).z * Real.log _, by rw [mul_div_cancel_left₀ _ z.ne', Real.exp_log (Real.sqrt_pos.2 (Patch.trace_pos h.1))]⟩
  have sp : spread (c p) τ = rho b := by rw [Patch.spread_of h.1, e, rho]
  have h₁ := Xb p δ b (τ + (c p).z * Real.log (w₂ / rho b)) h a₄ (by rw [spread_add z (by positivity), sp, div_mul_cancel₀ _ r.ne'])
  have h₂ := (eM p (τ + C₃ * (c p).z)).2 fun i => by
    have close := ((dist_le_pi_dist _ std i).trans (dist_labelOf h)).trans a₁
    have re : real ((toBlurred h.1).atom (Pi.single i 1)) = toLp 2 (labelOf b i) := by
      rw [Patch.real_atom, Patch.cast_single, ← comb_single (g := labelOf b), comb_labelOf]; rfl
    have u₁ := upper (M := 1) (w := w) h (by linarith) hw (by linarith) (by linarith [h.small]) e i
    have u₂ := upper (M := N) (w := 8⁻¹) h (by linarith) (by simp) (by norm_num) (by linarith [h.small]) e i
    have f₁ := Patch.fin_single_mem b i
    have f₂ := cells i
    rw [← Patch.finite_atom h.1] at f₁ f₂
    generalize (toBlurred h.1).atom (Pi.single i 1) = u at re u₁ u₂ f₁ f₂
    have e₁ := entry_le_G (c := c p) (N := .int 1) (w := w) (x := (toLp 2 (labelOf b i), 0)) one_ne_zero re ((Window.int 1).inCell_zero.2 (by simpa using f₁))
    have e₂ := entry_le_G (c := c p) (w := 8⁻¹) (x := mark N (Pi.single i 1) (labelOf b i)) one_ne_zero re ((cell i).of_sub f₂)
    rw [one_mul] at e₁ e₂
    exact ⟨((eY i p).2 _ close).trans (e₁.trans u₁), ((eZ i p).2 _ close).trans (e₂.trans u₂)⟩
  rw [Real.log_div p₂.ne' r.ne'] at h₁
  grw [← le_max_right, atom_zp_eq_zero_of_z_pos z]
  linarith

end FormsAsCovers.Infinity.Deep
