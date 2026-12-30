import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.LocalClass
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.CauchyPompeiu

noncomputable section
open Filter Topology Set Metric

namespace ArtinSoluble.Z.K.DolbeaultComparison

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {P : Per V} {Z : Set V} {δ δ' : ℝ} {f : SmoothFunctionRing V}
  {l : List V} {x : V}

def off (Z : Set V) (δ : ℝ) : Set V := {z | ∀ x ∈ Z, δ < dist z x}

open Pointwise in
theorem isOpen_off (h : IsClosed Z) : IsOpen (off Z δ) := by
  convert (h.add_right_of_isCompact (isCompact_closedBall 0 δ)).isOpen_compl
  ext z; simp [off, Set.mem_add, ← eq_sub_iff_add_eq', dist_eq_norm]

abbrev tiny (δ : ℝ) : Submodule ℂ (SmoothFunctionRing V) := van (closedBall 0 δ)ᶜ
def close (P : Per V) (Z : Set V) (δ : ℝ) := good P tr ⊓ van (off Z δ)

theorem mem_tiny : f ∈ tiny δ ↔ ∀ z, δ < ‖z‖ → f z = 0 := forall_congr' (by simp)

theorem close_mono (h : δ ≤ δ') : close P Z δ ≤ close P Z δ' := fun _ k => ⟨k.1, fun z hz => k.2 z fun x m => h.trans_lt (hz x m)⟩

theorem im_van {O : Set V} (h : IsOpen O) : im db ⊥ (van O) l ≤ van O := im_le.2 ⟨bot_le, fun v _ => wd_van h v⟩

theorem im_sum {M} (h : f ∈ im db ⊥ M l) : ∃ m : Fin l.length → SmoothFunctionRing V, (∀ i, m i ∈ M) ∧ f = ∑ i, db (l.get i) (m i) := by
  induction l generalizing f with
  | nil => exact ⟨0, by simp, h⟩
  | cons v l ih =>
    obtain ⟨g, hg, h⟩ := mem_im_cons.1 h
    obtain ⟨m, hm, e⟩ := ih h
    exact ⟨Matrix.vecCons g m, Fin.cases hg hm, (eq_add_of_sub_eq' e).trans (Eq.symm (Fin.sum_univ_succ _))⟩

theorem exists_part (p : 0 < δ) (x : V) : ∃ T : Module.End ℂ (SmoothFunctionRing V), ∀ f ∈ van (ann x δ),
    (T f ∈ tiny δ ∧ ∀ z, ‖z‖ < 2 * δ → T f z = f (z + x)) ∧ ∀ v, T (db v f) = db v (T f) := by
  obtain ⟨c, c1, c0⟩ := exists_cut (V := V) isClosed_closedBall isOpen_ball (closedBall_subset_ball (x := 0) (lt_two_mul_self p))
  simp only [mem_closedBall_zero_iff, mem_ball_zero_iff] at c1 c0
  have k : ∀ f ∈ van (ann x δ), c * tr (-x) f ∈ tiny δ ∧ ∀ z, ‖z‖ < 2 * δ → (c * tr (-x) f) z = f (z + x) := fun f h => by
    have : ∀ z, ‖z‖ < 2 * δ → δ < ‖z‖ → f (z + x) = 0 := fun z a b => h _ (by simp [ann, a, b])
    exact ⟨mem_tiny.2 fun z b => by by_cases a : ‖z‖ < 2 * δ; exacts [by simp [this z a b], by simp [c0 z a]],
      fun z a => by obtain b | b := le_or_gt ‖z‖ δ <;> simp [c1, this, a, b]⟩
  refine ⟨LinearMap.mulLeft ℂ c ∘ₗ tr (-x), fun f h => ⟨k f h, fun v => SmoothFunctionRing.ext fun z => ?_⟩⟩
  have k' := k (db v f) (wd_van isOpen_ann v f h)
  by_cases a : ‖z‖ < 2 * δ
  · refine (k'.2 z a).trans (.trans (by simp [← tr_wd]) (wd_congr (f := tr (-x) f) ?_))
    exact (tendsto_norm.eventually_lt_const a).mono fun y hy => by simpa using ((k f h).2 y hy).symm
  · have m : z ∈ (closedBall 0 δ)ᶜ := by simp; linarith
    exact (k'.1 z m).trans (wd_van isClosed_closedBall.isOpen_compl v _ (k f h).1 z m).symm

theorem triv_tiny {d} {e : Fin d → V} {F} (p : 0 < δ) (h : F ∈ triv e x δ) :
    ∃ g ∈ im db ⊥ (tiny δ) (.ofFn e), ∀ z, ‖z‖ < 2 * δ → F (z + x) = g z :=
  let ⟨T, hT⟩ := exists_part p x; let ⟨f, a, b⟩ := h
  ⟨_, im_map T (by simp) (fun f h => (hT f h).1.1) (fun v _ f h => (hT f h).2 v) a,
    fun z hz => (b _ (by simpa)).trans ((hT f (im_van isOpen_ann a)).1.2 z hz).symm⟩

theorem triv_grow {d} {e : Fin d → V} {F} (p : 0 < δ) (le : δ ≤ δ') (h : F ∈ triv e x δ) (k : ∀ z ∈ ball x (2 * δ'), δ < dist z x → F z = 0) :
    F ∈ triv e x δ' := by
  obtain ⟨g, a, b⟩ := triv_tiny p h
  refine ⟨_, im_map (M' := van (ann x δ')) (tr x) (by simp) (fun f h z hz => mem_tiny.1 h _ (le.trans_lt (by simpa [dist_eq_norm] using hz.2)))
    (fun _ _ _ _ => tr_wd) a, fun z hz => ?_⟩
  by_cases m : δ < ‖z - x‖
  · rw [k z hz (by rwa [dist_eq_norm]), tr_apply, mem_tiny.1 (im_van isClosed_closedBall.isOpen_compl a) _ m]
  · simpa using b (z - x) (by linarith)

theorem tiny_regular (p : 0 < δ) (φ : V →L[ℂ] ℂ) {v} (one : φ v = 1) (bd : ∀ z, ‖φ z‖ ≤ ‖z‖)
    (nm : ∀ z (w : ℂ), ‖z‖ ≤ max ‖φ z‖ ‖z + w • v‖) (hl : ∀ u ∈ l, φ u = 0) (hf : f ∈ tiny δ) (h : db v f ∈ im db ⊥ (tiny δ) l) :
    f ∈ im db ⊥ (tiny (2 * δ)) l := by
  obtain ⟨c, c1, c0⟩ := exists_cut (V := ℂ) isClosed_closedBall isOpen_ball (closedBall_subset_ball (x := 0) (lt_two_mul_self p))
  simp only [mem_closedBall_zero_iff, mem_ball_zero_iff] at c1 c0
  obtain ⟨b, hb, d⟩ : ∃ b : SmoothFunctionRing V, (∀ z, b z = c (φ z)) ∧ ∀ u z, pd u b z = fderiv ℝ c (φ z) (φ u) :=
    ⟨.mk _ (c.smooth.comp (φ.restrictScalars ℝ).contDiff), fun _ => rfl, fun u z =>
      congr($(((c.diff _).hasFDerivAt.comp z (φ.restrictScalars ℝ).hasFDerivAt).fderiv) u)⟩
  obtain ⟨E, o, hE⟩ := exists_cauchy ((3 * δ : ℂ) • v)
  replace h : db ((3 * δ : ℂ) • v) f ∈ im db ⊥ (tiny δ) l := by
    rw [SmoothFunctionRing.ext (g := star (3 * δ : ℂ) • db v f) (dbar_smul_direction _ v f)]; exact Submodule.smul_mem _ _ h
  have := im_map (N' := ⊥) (D' := db) (M' := tiny (2 * δ)) (LinearMap.mulLeft ℂ b ∘ₗ E) (by simp) (fun g hg => mem_tiny.2 fun z hz => by
    by_cases m : ‖φ z‖ < 2 * δ
    · exact mul_eq_zero_of_right _ ((hE g z).1 fun w => mem_tiny.1 hg _ (by rw [smul_smul]; cases le_max_iff.1 (nm z (w * (3 * δ))) <;> linarith))
    · simp [hb, c0 _ m]) (fun u hu g _ => by ext; simp [wd_mul, ops_wd o, wd_apply (f := b), d, hl u hu]) h
  convert this
  ext z
  have f0 := fun z (h : δ < ‖φ z‖) => mem_tiny.1 hf z (h.trans_le (bd z))
  by_cases m : ‖φ z‖ < 2 * δ
  swap
  · simp [hb, c0 _ m, f0 z (by linarith)]
  have := (hE f z).2 fun w hw => f0 _ (by
    have := norm_sub_le (φ (z + w • (3 * δ : ℂ) • v)) (φ z)
    simp [one, hw, abs_of_pos p] at this ⊢; linarith)
  obtain k | k := le_or_gt ‖φ z‖ δ <;> simp [this, hb, c1, f0, k]

def Sep (Z : Set V) (δ : ℝ) : Prop := ∀ x ∈ Z, ∀ y ∈ Z, ∀ z, dist z x < 2 * δ → dist z y < 2 * δ → x = y

theorem Sep.off (s : Sep Z δ) (p : 0 < δ) (le : δ' ≤ δ) (hx : x ∈ Z) {z} (a : dist z x < 2 * δ) (b : δ' < dist z x) : z ∈ off Z δ' :=
  fun y hy => by_contra fun n => n (s x hx y hy z a (by linarith) ▸ b)

def eventuallyMemSequences (M : Submodule ℂ (SmoothFunctionRing V)) : Submodule ℂ (ℕ → SmoothFunctionRing V) where
  carrier := {f | ∀ᶠ n in atTop, f n ∈ M}
  zero_mem' := by simp
  add_mem' a b := (Eventually.and a b).mono fun _ h => add_mem h.1 h.2
  smul_mem' c _ a := Eventually.mono a fun _ => M.smul_mem c

def shrink (P : Per V) (Z : Set V) := ⨅ δ > 0, eventuallyMemSequences (close P Z δ)
abbrev dbarOnSequences (v : V) : Module.End ℂ (ℕ → SmoothFunctionRing V) := (db v).compLeft ℕ

theorem mem_shrink {f} : f ∈ shrink P Z ↔ ∀ δ > 0, ∀ᶠ n in atTop, f n ∈ close P Z δ := by simp only [shrink, Submodule.mem_iInf]; rfl
theorem shrink_le : shrink P Z ≤ eventuallyMemSequences (good P tr) := fun _ h => (mem_shrink.1 h 1 one_pos).mono fun _ h => h.1
theorem koszulDiff_dbs_apply {y n} : koszulCoboundary₂ dbarOnSequences y l n = koszulCoboundary₂ db (y · n) l := map_koszulDifferential (LinearMap.proj (φ := fun _ => SmoothFunctionRing V) n) fun _ _ => rfl

theorem im_shrink {f : ℕ → SmoothFunctionRing V} (h : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ n in atTop, f n ∈ im db ⊥ (close P Z δ) l) : f ∈ im dbarOnSequences (eventuallyMemSequences ⊥) (shrink P Z) l := by
  classical
  have h : ∀ k : ℕ, ∀ᶠ n in atTop, f n ∈ im db ⊥ (close P Z (1 / (k + 1))) l := fun k =>
    let ⟨δ, a, b⟩ := (h.and (Ioo_mem_nhdsGT k.one_div_pos_of_nat)).exists; a.mono fun _ a => im_mono (close_mono b.2.le) (List.Subset.refl _) a
  let p := fun n k : ℕ => f n ∈ im db ⊥ (close P Z (1 / (k + 1))) l
  choose! m hm e using fun n (h : p n 0) => im_sum (Nat.findGreatest_spec (P := p n) n.zero_le h)
  refine (Submodule.sub_mem_iff_left _ (y := ∑ i, dbarOnSequences (l.get i) (m · i)) (sum_mem fun i _ => mem_im (l.get_mem i) (mem_shrink.2 fun δ d => ?_))).1
    (le_im ((h 0).mono fun n k => by simp [e n k]))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt d
  filter_upwards [h 0, h k, eventually_ge_atTop k] with n a b c
  exact close_mono ((Nat.one_div_le_one_div (Nat.le_findGreatest c b)).trans hk.le) (hm n a i)

variable (cl : IsClosed Z)
include cl

theorem dbar_mem_shrink (v : V) : ∀ f ∈ shrink P Z, dbarOnSequences v f ∈ shrink P Z := fun _ h =>
  mem_shrink.2 fun δ p => (mem_shrink.1 h δ p).mono fun _ h => ⟨ops_good (wd_ops _ _) h.1, wd_van (isOpen_off cl) v _ h.2⟩

theorem glue (per : ∀ a ∈ P.L, ∀ x ∈ Z, x - a ∈ Z) (p : 0 < δ) (s : Sep Z δ) (hf : f ∈ close P Z δ)
    (h : ∀ x ∈ Z, ∃ g ∈ im db ⊥ (tiny δ) l, ∀ z, ‖z‖ < 2 * δ → f (z + x) = g z) : f ∈ im db ⊥ (close P Z δ) l := by
  classical
  have cov : ∀ z, z ∈ off Z δ ∨ ∃ x ∈ Z, z ∈ ball x (2 * δ) := fun z =>
    or_iff_not_imp_right.2 fun n x hx => (lt_two_mul_self p).trans_le (not_lt.1 fun h => n ⟨x, hx, h⟩)
  obtain ⟨T, hT⟩ := choice (im db ⊥ (tiny δ) l) (fun g (m : Fin l.length → tiny (V := V) δ) => g = ∑ i, db (l.get i) (m i))
    (fun _ _ _ _ a b => by simp [a, b, Finset.sum_add_distrib]) (fun _ _ _ a => by simp [a, Finset.smul_sum])
    fun g h => let ⟨m, a, b⟩ := im_sum h; ⟨fun i => ⟨m i, a i⟩, b⟩
  obtain ⟨C, hC⟩ := exists_part p (0 : V)
  have key : ∀ T : SmoothFunctionRing V →ₗ[ℂ] tiny (V := V) δ, ∃ F ∈ close P Z δ, ∀ x ∈ Z, ∀ z ∈ ball x (2 * δ), F z = tr x (T (tr (-x) f)) z := fun T => by
    obtain ⟨F, F0, F1⟩ : ∃ F : V → ℂ, (∀ z ∈ off Z δ, F z = 0) ∧ ∀ x ∈ Z, ∀ z ∈ ball x (2 * δ), F z = tr x (T (tr (-x) f)) z := by
      refine ⟨fun z => if h : ∃ x ∈ Z, z ∈ ball x (2 * δ) then tr h.choose (T (tr (-h.choose) f)) z else 0,
        fun z hz => dite_eq_right_iff.2 fun h => mem_tiny.1 (T _).2 _ (dist_eq_norm z _ ▸ hz _ h.choose_spec.1), fun x hx z hz => ?_⟩
      have h : ∃ x ∈ Z, z ∈ ball x (2 * δ) := ⟨x, hx, hz⟩
      rw [s x hx _ h.choose_spec.1 z hz h.choose_spec.2]; exact dif_pos h
    refine ⟨.mk F (contDiff_iff_contDiffAt.2 fun z => ?_), ⟨?_, F0⟩, F1⟩
    · obtain hz | ⟨x, hx, hz⟩ := cov z
      · exact contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem ((isOpen_off cl).mem_nhds hz) F0)
      · exact (SmoothFunctionRing.smooth _).contDiffAt.congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds hz) (F1 x hx))
    refine IsRel.good (R := fun f F => F ∈ van (off Z δ) ∧ ∀ x ∈ Z, ∀ z ∈ ball x (2 * δ), F z = tr x (T (tr (-x) f)) z)
      ⟨fun F => ⟨fun h => SmoothFunctionRing.ext fun z => (cov z).elim (h.1 z) fun ⟨x, a, b⟩ => by simp [h.2 x a z b], by simp +contextual⟩,
        fun a b => ⟨add_mem a.1 b.1, fun x h z k => by simp [a.2 x h z k, b.2 x h z k]⟩,
        fun c _ _ a => ⟨Submodule.smul_mem _ c a.1, fun x h z k => by simp [a.2 x h z k]⟩⟩
      (fun a ha f F h => ⟨fun z hz => h.1 _ fun x hx => ?_, fun x hx z hz => ?_⟩) ⟨F0, F1⟩ hf.1
    · simpa [dist_sub_eq_dist_add_left] using hz _ (per _ (neg_mem ha) x hx)
    · rw [tr_apply, h.2 _ (per a ha x hx) _ (by simpa using hz), show tr (-x) (tr a f) = tr (-(x - a)) f from
        SmoothFunctionRing.ext fun z => congrArg f (by beta_reduce; abel)]; simp
  choose F hF e using fun i => key (LinearMap.proj i ∘ₗ T ∘ₗ C)
  convert sum_mem fun i (_ : i ∈ Finset.univ) => mem_im (D := db) (N := ⊥) (l.get_mem i) (hF i)
  ext z
  rw [SmoothFunctionRing.sum_apply]
  obtain hz | ⟨x, hx, hz⟩ := cov z
  · rw [hf.2 z hz, Finset.sum_eq_zero fun i _ => wd_van (isOpen_off cl) _ _ (hF i).2 z hz]
  obtain ⟨g, a, b⟩ := h x hx
  have g0 := im_van isClosed_closedBall.isOpen_compl a
  obtain ⟨⟨c0, c1⟩, -⟩ := hC (tr (-x) f) fun z hz => by simpa [b z (by simpa using hz.1)] using g0 z hz.2
  obtain rfl : C (tr (-x) f) = g := SmoothFunctionRing.ext fun z => by
    by_cases m : δ < ‖z‖
    · rw [mem_tiny.1 c0 z m, mem_tiny.1 g0 z m]
    · simp [c1 z (by linarith), b z (by linarith)]
  have := b _ (mem_ball_iff_norm.1 hz)
  rw [sub_add_cancel, hT _ a, SmoothFunctionRing.sum_apply] at this
  exact this.trans (Finset.sum_congr rfl fun i _ => by rw [wd_congr (eventually_of_mem (isOpen_ball.mem_nhds hz) (e i x hx)), ← tr_wd]; rfl)

omit cl in
theorem dolbeault_vanishing_complement {J : Type} [Fintype J] [DecidableEq J] {d} (o : Fin d ≃ J) {P : Per (J → ℂ)} {Z} (cl : IsClosed Z)
    (per : ∀ a ∈ P.L, ∀ x ∈ Z, x - a ∈ Z) (sep : ∀ᶠ δ in 𝓝[>] 0, Sep Z δ) (hL : Submodule.span ℝ (P.L : Set (J → ℂ)) = ⊤)
    (one : ∃ ν ∈ P.kill, (ν.sum fun _ c => c) = 1) {q} (lt : q < d) (y : List _ → _) (hy : ∀ l, l.length = q → y l ∈ eventuallyMemSequences (good P tr))
    (dy : ∀ l, l.length = q + 1 → koszulCoboundary₂ dbarOnSequences y l ∈ shrink P Z)
    (top : q + 1 = d → ∀ δ > 0, Sep Z δ → ∀ᶠ n in atTop, ∀ x ∈ Z, toFn (koszulCoboundary₂ dbarOnSequences y (.ofFn (bs o)) n) ∈ triv (bs o) x δ) :
    IsKoszulExactAt dbarOnSequences (shrink P Z) (eventuallyMemSequences (good P tr)) q y := by
  have comm : ∀ (v w : J → ℂ) b, dbarOnSequences v (dbarOnSequences w b) = dbarOnSequences w (dbarOnSequences v b) := fun v w b => funext fun _ => wd_comm v w _
  refine (depth (N := eventuallyMemSequences ⊥) (E := .ofFn (bs o)) comm (fun v f h => Eventually.mono h (by simp +contextual)) (dbar_mem_shrink cl) ?_ (q + 1) [] (.ofFn (bs o)) rfl
    (by simpa) _ dy (by simp [koszulDifferential_koszulDifferential comm]) fun e => im_shrink ?_).elim fun u ⟨hu, e⟩ => ?_
  · intro a v b e f hf h
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 (show v ∈ List.ofFn (bs o) by simp [← e])
    have pw : (List.ofFn (bs o)).Pairwise (· ⬝ᵥ · = 0) := List.pairwise_ofFn.2 fun i j h => by simp [bs, h.ne]
    rw [← e, List.pairwise_append] at pw
    refine im_shrink ?_
    filter_upwards [sep, self_mem_nhdsWithin] with δ s (p2 : 0 < δ)
    obtain ⟨δ, rfl⟩ : ∃ η, δ = 2 * η := ⟨δ / 2, by ring⟩
    have p : 0 < δ := by linarith
    have h : ∀ᶠ n in atTop, db (bs o k) (f n) ∈ im db ⊥ (close P Z δ) a := (im_le (S := eventuallyMemSequences _)).2
      ⟨fun _ h => Eventually.mono h fun _ h => le_im h, fun v hv m hm => (mem_shrink.1 hm δ p).mono fun _ => mem_im hv⟩ h
    filter_upwards [h, mem_shrink.1 hf δ p] with n h hf
    refine glue cl per p2 s (close_mono (by linarith) hf) fun x hx => ?_
    obtain ⟨T, hT⟩ := exists_part p x
    replace hT := fun f (h : f ∈ close P Z δ) => hT f fun z hz => h.2 z (s.off p2 (by linarith) hx (lt_trans hz.1 (by linarith)) (not_le.1 hz.2))
    refine ⟨_, tiny_regular p (.proj (o k)) (v := bs o k) (by simp [bs]) (norm_le_pi_norm · _)
      (fun z w => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_) (fun u hu => by simpa [bs] using pw.2.2 u (by simpa) _ (.head _)) (hT _ hf).1.1
      ((hT _ hf).2 _ ▸ im_map T (by simp) (fun f h => (hT f h).1.1) (fun v _ f h => (hT f h).2 v) h), fun z hz => ?_⟩
    · by_cases e : j = o k
      · simp [e]
      · exact le_max_of_le_right (le_trans (by simp [bs, e]) (norm_le_pi_norm _ j))
    by_cases m : δ < ‖z‖
    · rw [mem_tiny.1 (hT _ hf).1.1 z m, hf.2 _ (s.off p2 (by linarith) hx (by simpa) (by simpa))]
    · rw [(hT _ hf).1.2 z (by linarith)]
  · filter_upwards [sep, self_mem_nhdsWithin] with δ s p
    filter_upwards [top (by simpa using e) δ p s, mem_shrink.1 (dy _ e.symm) δ p] with n a b
    exact glue cl per p s b fun x hx => triv_tiny p (a x hx)
  obtain ⟨ν, a, b⟩ := one
  obtain ⟨W, w, hW⟩ := exists_null hL a b
  choose! inj G hG eG using hW
  obtain ⟨g, hg, eg⟩ : ∃ g : List _ → _, (∀ l, l.length = q → g l ∈ eventuallyMemSequences (good P tr)) ∧ ∀ l, l.length = q → ∀ᶠ n in atTop, W (g l n) = y l n - u l n :=
    have := fun l e => sub_mem (hy l e) (shrink_le (hu l (by omega)))
    ⟨fun l n => G (y l n - u l n), fun l e => Eventually.mono (this l e) fun _ => hG _, fun l e => Eventually.mono (this l e) fun _ => eG _⟩
  have dg : ∀ l, l.length = q + 1 → ∀ᶠ n in atTop, koszulCoboundary₂ db (g · n) l = 0 := fun l k => by
    have a : koszulCoboundary₂ dbarOnSequences g l ∈ eventuallyMemSequences (good P tr) := koszulDifferential_mem fun v t _ _ _ => Eventually.mono (hg t (by omega)) fun _ => ops_good (wd_ops _ _)
    have b : koszulCoboundary₂ dbarOnSequences (fun l n => W (g l n) - (y l n - u l n)) l ∈ eventuallyMemSequences ⊥ := koszulDifferential_mem fun v t _ _ _ => (eg t (by omega)).mono (by simp +contextual)
    refine (Eventually.and a (Eventually.and b (e l k))).mono fun n ⟨a, b, c⟩ => ?_
    simp only [Pi.sub_apply, koszulDiff_dbs_apply, koszulDifferential_sub₂, Submodule.mem_bot] at a b c
    rw [c, sub_zero] at b
    exact inj _ a ((map_koszulDifferential W fun _ _ => ops_wd (null_ops w) _ _ _).trans b)
  obtain ⟨v, hv, ev⟩ : ∃ v : List _ → _, (∀ l, l.length + 1 = q → v l ∈ eventuallyMemSequences (good P tr)) ∧ ∀ l, l.length = q → ∀ᶠ n in atTop, W (g l n) = koszulCoboundary₂ db (v · n) l := by
    clear inj eG eg
    induction w using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨E, o, v, rfl⟩ := h
      exact ⟨fun l n => E (g (v :: l) n), fun l e => Eventually.mono (hg (v :: l) e) fun _ => ops_good o, fun l e =>
        (dg (v :: l) (by simpa)).mono fun n h => (congrArg E (sub_eq_zero.1 h)).trans (map_koszulDifferential E fun _ _ => ops_wd o _ _ _)⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨⟨v, a⟩, w, b⟩ := And.intro a b
      exact ⟨v + w, fun l e => add_mem (a.1 l e) (b.1 l e), fun l e => ((a.2 l e).and (b.2 l e)).mono fun n h => by simp [h, koszulDifferential_add₂]⟩
    | smul c _ _ a =>
      obtain ⟨v, a⟩ := a
      exact ⟨c • v, fun l e => Submodule.smul_mem _ c (a.1 l e), fun l e => (a.2 l e).mono fun n h => by simp [h, koszulDifferential_smul₂]⟩
  refine ⟨fun l => if l.length + 1 = q then v l else 0, fun l => by dsimp only; split_ifs with h; exacts [hv l h, zero_mem _], fun l e => ?_⟩
  rw [koszulDifferential_congr (c' := v) fun t _ h => if_pos (h.trans e), ← Submodule.sub_mem_iff_left _ (hu l (by omega))]
  exact mem_shrink.2 fun _ _ => ((ev l e).and (eg l e)).mono fun n h => by simp [koszulDiff_dbs_apply, ← h.1, h.2]

end ArtinSoluble.Z.K.DolbeaultComparison
