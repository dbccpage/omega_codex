import Gln.GaussianModel.FormsAsCovers.Bounds.FlatModules.Weights
import Gln.GaussianModel.FormsAsCovers.Bounds.FlatModules.ModuleMixtures
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex

namespace FormsAsCovers.Bound.Flat
open Filter Topology Set

theorem exists_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (E × ℝ × ℝ)} (c : Convex ℝ S) {K : ℝ} (K0 : 0 ≤ K)
    (h : ∀ x ∈ S, ∀ y ∈ S, x.2.1 - y.2.2 ≤ K * ‖x.1 - y.1‖) : ∃ (f : E →ₗ[ℝ] ℝ) (a : ℝ), ∀ x ∈ S, f x.1 + a ∈ Icc x.2.1 x.2.2 := by
  obtain rfl | ⟨z, hz⟩ := S.eq_empty_or_nonempty
  · exact ⟨0, 0, nofun⟩
  obtain ⟨f, u, lo, hi⟩ := geometric_hahn_banach_open (s := {p : E × ℝ | K * ‖p.1‖ < p.2})
    (by simpa using ((convexOn_univ_norm (E := E)).smul K0).convex_strict_epigraph) (isOpen_lt (by fun_prop) continuous_snd)
    ((c.prod c).is_linear_image (f := fun p => (p.1.1 - p.2.1, p.1.2.1 - p.2.2.2))
      ⟨fun _ _ => by simp [add_sub_add_comm], fun _ _ => by simp [smul_sub, mul_sub]⟩)
    (disjoint_right.2 (forall_mem_image.2 fun p m => (h _ m.1 _ m.2).not_gt))
  have e (v r) : f (v, r) = f (v, 0) + r * f (0, 1) := by rw [← smul_eq_mul, ← map_smul, ← map_add]; simp
  replace hi {x y} (a : x ∈ S) (b : y ∈ S) := (hi _ ⟨(x, y), ⟨a, b⟩, rfl⟩).trans_eq (e ..)
  replace lo (v r) (l : K * ‖v‖ < r) := (e v r).symm.trans_lt (lo (v, r) l)
  have neg : f (0, 1) < 0 := by
    have a := hi hz hz
    have b := lo 0 1 (by simp)
    have d := h z hz z hz
    simp only [sub_self, norm_zero, mul_zero] at a d
    nlinarith
  have u0 : 0 ≤ u := not_lt.1 fun n => by
    simpa [neg.ne, Prod.mk_zero_zero] using lo 0 (u / f (0, 1)) (by simpa using div_pos_of_neg_of_neg n neg)
  let g : E →ₗ[ℝ] ℝ := (-f (0, 1))⁻¹ • f.toLinearMap ∘ₗ .inl ℝ E ℝ
  have key {x y} (a : x ∈ S) (b : y ∈ S) : x.2.1 - y.2.2 ≤ g (x.1 - y.1) :=
    (le_inv_mul_iff₀ (neg_pos.2 neg)).2 (show _ ≤ f (x.1 - y.1, 0) by linarith [hi a b])
  obtain ⟨a, p, q⟩ := exists_between_of_forall_le (Nonempty.image (fun x => x.2.1 - g x.1) ⟨z, hz⟩)
    (Nonempty.image (fun x => x.2.2 - g x.1) ⟨z, hz⟩) (forall_mem_image.2 fun x a => forall_mem_image.2 fun y b => by
      linarith [key a b, map_sub g x.1 y.1])
  exact ⟨g, a, fun x m => ⟨by linarith [p (mem_image_of_mem _ m)], by linarith [q (mem_image_of_mem _ m)]⟩⟩

namespace Band
variable {Λ : Type} [Ring Λ] {𝔹 : Band Λ} {c : ℕ} {μ : ∀ ⦃V⦄, Mod Λ V → ℝ} {η C : ℝ} {V V' : Values} {W : Mod Λ V} {W' : Mod Λ V'}

theorem Depth.exists_mix (d : 𝔹.Depth c W) (d' : 𝔹.Depth c W') {s t : ℝ} (p : 0 < s) (q : 0 < t) :
    ∃ (U : Values) (X : Mod Λ U), 𝔹.Depth c X ∧ ∀ a, X.corank a = s * W.corank a + t * W'.corank a := by
  obtain ⟨U, X, e, z⟩ := W.exists_mix W' p q
  refine ⟨U, X, ⟨fun a m => ?_, z _ d.zero d'.zero⟩, e⟩
  obtain ⟨⟨i, h⟩, j, k⟩ := And.intro (d.lies a m) (d'.lies a m)
  exact ⟨i + j, (map_pow ..).symm.trans (z _ (by simp [pow_add, h]) (by simp [pow_add, k]))⟩

theorem exists_multiple {I : Type} (s : Finset I) (g : I → Λ) (m : ∀ i, g i ∈ 𝔹.G) :
    ∃ h ∈ 𝔹.G, ∀ i ∈ s, ∀ ⦃V⦄ (W : Mod Λ V), W.corank (g i) ≤ W.corank h := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | cons i s n h =>
    obtain ⟨h, k, l⟩ := h
    exact ⟨_, mul_mem (m i) k, (Finset.forall_mem_cons ..).2
      ⟨fun _ W => W.corank_mono (dvd_mul_right ..), fun j m _ W => (l j m W).trans (W.corank_le_mul ..)⟩⟩

theorem Steady.lipschitz (s : 𝔹.Steady η μ) (h : IsGauge 𝔹.Z C μ) (η0 : 0 ≤ η) (c) :
    ∃ t : Finset Λ, ∃ g ∈ 𝔹.G, ∃ K ≥ 0, ∀ ⦃V V'⦄ ⦃W : Mod Λ V⦄ ⦃W' : Mod Λ V'⦄, 𝔹.Depth c W → 𝔹.Depth c W' → W.len = 1 → W'.len = 1 →
      μ W - μ W' ≤ η + K * (W.corank g + W'.corank g + ‖t.restrict W.corank - t.restrict W'.corank‖) := by
  obtain ⟨t, g, m, e, e0, near⟩ := s c
  refine ⟨t, g, m, |C| / e, by positivity, fun V V' W W' d d' l l' => ?_⟩
  set v := t.restrict W.corank - t.restrict W'.corank
  have := norm_nonneg v; have := W.corank_nonneg g; have := W'.corank_nonneg g
  obtain big | small := le_total e (W.corank g + W'.corank g + ‖v‖)
  · linarith [mul_le_mul_of_nonneg_left big (show 0 ≤ |C| / e by positivity), div_mul_cancel₀ |C| e0.ne', l ▸ h.le d.lies, h.nonneg d'.lies, le_abs_self C]
  exact le_add_of_le_of_nonneg (le_of_abs_le (near W W' d d' l l' (by linarith) (by linarith)
    fun a k => (norm_le_pi_norm v ⟨a, k⟩).trans (by linarith))) (by positivity)

theorem Steady.exists_linear (s : 𝔹.Steady η μ) (h : IsGauge 𝔹.Z C μ) (η0 : 0 ≤ η) (c) : ∃ (L : Λ →₀ ℝ), ∃ g ∈ 𝔹.G, ∃ K ≥ 0,
    ∀ ⦃V⦄ ⦃W : Mod Λ V⦄, 𝔹.Depth c W → |μ W - L.linearCombination ℝ W.corank| ≤ η * W.len + K * W.corank g := by
  classical
  obtain ⟨t, g, m, K, K0, lip⟩ := s.lipschitz h η0 c
  obtain ⟨f, a, fit⟩ := exists_affine (S := {x | ∃ (V : Values) (W : Mod Λ V), 𝔹.Depth c W ∧ W.len = 1 ∧
    x = (t.restrict W.corank, μ W - K * W.corank g, μ W + η + K * W.corank g)}) (convex_iff_forall_pos.2 <| by
      rintro _ ⟨V, W, d, l, rfl⟩ _ ⟨V', W', d', l', rfl⟩ u v p q one
      obtain ⟨U, X, k, e⟩ := d.exists_mix d' p q
      have len : X.len = 1 := by simpa [l, l', one] using e 0
      obtain rfl := eq_sub_of_add_eq one
      refine ⟨U, X, k, len, Prod.ext (funext fun i => (e _).symm) (Prod.ext ?_ ?_)⟩ <;>
        simp only [h.linear k.lies d.lies d'.lies p q e, e, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;> ring) K0 (by
      rintro _ ⟨V, W, d, l, rfl⟩ _ ⟨V', W', d', l', rfl⟩; dsimp only; linarith [lip d d' l l'])
  obtain ⟨L, eq⟩ : ∃ L : Λ →₀ ℝ, ∀ w, L.linearCombination ℝ w = f (t.restrict w) + a * w 0 :=
    ⟨∑ i : t, .single i.1 (f fun j => if i = j then 1 else 0) + .single 0 a, fun w => by rw [f.pi_apply_eq_sum_univ (t.restrict w)]; simp [mul_comm]⟩
  refine ⟨L, g, m, K, K0, fun V W d => ?_⟩
  rw [eq]
  obtain z | pos := W.len_nonneg.eq_or_lt'
  · have e (a) : W.corank a = 0 := (z ▸ W.corank_le a).antisymm (W.corank_nonneg a)
    simp [show t.restrict W.corank = 0 from funext fun _ => e _, (h.nonneg d.lies).antisymm' (by simpa [z] using h.le d.lies), z, e]
  obtain ⟨U, X, e, z⟩ := W.exists_smul (inv_pos.2 pos)
  have k := d.of_zero z
  have len : X.len = 1 := by simpa [pos.ne'] using e 0
  replace e (a) : W.corank a = W.len * X.corank a := by rw [e, mul_inv_cancel_left₀ pos.ne']
  obtain ⟨lo, hi⟩ := fit _ ⟨U, X, k, len, rfl⟩
  dsimp only at lo hi
  rw [h.smul d.lies k.lies pos e, show t.restrict W.corank = W.len • t.restrict X.corank from funext fun _ => e _, map_smul, smul_eq_mul,
    W.corank_zero, e, abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left lo pos.le, mul_le_mul_of_nonneg_left hi pos.le, mul_nonneg η0 pos.le]

variable (𝔹) in
def IsFirm : Prop := ∀ ⦃c⦄, 2 ≤ c → ∀ ⦃v w⦄, 𝔹.IsGeneric c v → 𝔹.IsGeneric c w → v c 0 = w c 0 → v c ≤ w c → ∀ a, w c a ≤ v c a

theorem HasSubbands.le (h : 𝔹.HasSubbands) (two : 2 ≤ c) {v w} (p : 𝔹.IsGeneric c v) (q : 𝔹.IsGeneric c w) (e : v c 0 = w c 0) (l : v c ≤ w c) (a) :
    w c a ≤ v c a := by
  have c0 : (0 : ℝ) < c := by positivity
  rw [p.flat, q.flat, mul_right_inj' c0.ne'] at e
  refine le_of_mul_le_mul_left (le_of_forall_pos_le_add fun δ δ0 => ?_) (inv_pos.2 c0)
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt δ0 (2 * w 1 0)
  obtain ⟨x, s, m, k⟩ := h c two (rate (.proj 0) 1 - rate (.proj a) c) (fun v p => by
    have := p.nonneg (f := fun v => v c 0 - v c a) (one_mem _) 0 fun _ W d => by simpa [d.weight_eq, W.corank_of_zero d.zero] using W.corank_le a
    simpa [rate_apply, div_le_iff₀' c0, ← p.flat, div_nonneg (p.total_nonneg c a) c0.le] using this) ε pos
  have u := le_of_abs_le (k v p c (by omega))
  have u' := neg_le_of_abs_le (k w q c (by omega))
  simp only [sub_apply, rate_apply, ContinuousLinearMap.proj_apply, e, div_eq_inv_mul] at u u'
  linarith [mul_le_mul_of_nonneg_left (l x) m.1]

theorem HasSubbands.isFirm (h : 𝔹.HasSubbands) : 𝔹.IsFirm := fun _ two _ _ => h.le two

theorem IsFirm.exists_near (h : 𝔹.IsFirm) (two : 2 ≤ c) (a) (pos : 0 < η) : ∃ g ∈ 𝔹.G, ∃ n : ℕ, ∀ ⦃V V'⦄ ⦃W : Mod Λ V⦄ ⦃W' : Mod Λ V'⦄,
    𝔹.Depth c W → 𝔹.Depth c W' → W.len = 1 → W'.len = 1 → W.corank ≤ W'.corank → W'.corank g + 𝔹.defect c W' ≤ 1 / (n + 1) →
      W'.corank a ≤ W.corank a + η := by
  classical
  choose g m large using fun s : Finset 𝔹.G => exists_multiple s Subtype.val (·.2)
  by_contra! bad
  choose V V' W W' d d' l l' le small gap using fun i : Finset 𝔹.G × ℕ => bad _ (m i.1) i.2
  obtain ⟨U, top⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop : Filter (Finset 𝔹.G × ℕ))
  have null := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_snd.mono_left top)
  have lim {V : _ → Values} (X : ∀ i, Mod Λ (V i)) (d : ∀ i, 𝔹.Depth c (X i)) (l : ∀ i, (X i).len = 1) (le : ∀ i, (X i).corank ≤ (W' i).corank) :
      ∃ v, 𝔹.IsGeneric c v ∧ v c 0 = 1 ∧ ∀ a, Tendsto (fun i => (X i).corank a) U (𝓝 (v c a)) := by
    obtain ⟨v, -, t : Tendsto (fun i => 𝔹.weight (X i)) U _⟩ := (isCompact_Icc (a := 0) (b := 1)).ultrafilter_le_nhds' (U.map fun i => 𝔹.weight (X i))
      (univ_mem' (f := U.1) fun i => ⟨fun _ _ => Mod.top_nonneg .., fun _ _ => (Mod.top_le ..).trans (((X i).corank_le _).trans (l i).le)⟩)
    have u (c a) := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t c) a
    have k (a) := (u c a).congr fun i => congrFun (d i).weight_eq a
    have one : v c 0 = 1 := tendsto_nhds_unique (k 0) (by simp [l])
    refine ⟨v, ⟨mem_closure_of_tendsto t (.of_forall fun i => ⟨_, _, d i, rfl⟩), fun x m => tendsto_nhds_unique (k x) ?_, ?_⟩, one, k⟩
    · exact squeeze_zero' (.of_forall fun _ => Mod.corank_nonneg ..) (((tendsto_fst.mono_left top).eventually_ge_atTop {⟨x, m⟩}).mono fun i s =>
        (le i x).trans <| (large i.1 ⟨x, m⟩ (by simpa using s) _).trans ((le_add_of_nonneg_right (d' i).defect_nonneg).trans (small i))) null
    · refine one.trans (sub_eq_zero.1 (tendsto_nhds_unique (((u 1 0).const_mul (c : ℝ)).sub_const 1) (squeeze_zero (fun i => ?_) (fun i => ?_) null))).symm
      · simpa [defect, l] using (d i).defect_nonneg
      · refine le_trans (le_add_of_nonneg_of_le (Mod.corank_nonneg ..) ?_) (small i)
        rw [defect, l', weight_zero, pow_one]; gcongr; exact le i _
  obtain ⟨v, p, e, s⟩ := lim W d l le
  obtain ⟨w, q, e', t⟩ := lim W' d' l' fun _ => le_rfl
  linarith [h two p q (e.trans e'.symm) (fun a => le_of_tendsto_of_tendsto' (s a) (t a) (le · a)) a,
    le_of_tendsto_of_tendsto' ((s a).add_const η) (t a) fun i => (gap i).le]

theorem IsFirm.rigid (h : 𝔹.IsFirm) (two : 2 ≤ c) (a) (pos : 0 < η) : ∃ g ∈ 𝔹.G, ∃ A ≥ 0, 𝔹.Rigid η c (.proj a) g A := by
  obtain ⟨g, m, n, near⟩ := h.exists_near two a pos
  refine ⟨g, m, n + 1, by positivity, fun V V' W W' d d' len le => (abs_of_nonneg (sub_nonneg.2 (le a))).trans_le ?_⟩
  have z := mul_nonneg n.cast_add_one_pos.le (add_nonneg (W'.corank_nonneg g) d'.defect_nonneg)
  obtain big | small := le_or_gt W'.len ((n + 1) * (W'.corank g + 𝔹.defect c W'))
  · linarith [W'.corank_le a, W.corank_nonneg a, mul_nonneg pos.le W'.len_nonneg]
  have l0 := z.trans_lt small
  obtain ⟨_, X, e, k⟩ := W.exists_smul (inv_pos.2 l0)
  obtain ⟨_, X', e', k'⟩ := W'.exists_smul (inv_pos.2 l0)
  have := near (d.of_zero k) (d'.of_zero k') (by simpa [len, l0.ne'] using e 0) (by simpa [l0.ne'] using e' 0)
    (fun a => by rw [e, e']; gcongr; exact le a) (by
      rw [defect] at small; rw [defect, ← X'.corank_zero, e', e', e', W'.corank_zero]; field_simp; linarith)
  rw [e, e'] at this; field_simp at this; linarith

theorem IsFirm.exists_fits (r : 𝔹.IsFirm) (h : IsGauge 𝔹.Z C μ) (s : 𝔹.Steady η μ) (η0 : 0 < η) (two : 2 ≤ c) :
    ∃ L g A, 𝔹.Fits η μ c L g A := by
  have key (f : Λ →₀ ℝ) : ∀ η > 0, ∃ L : (Λ → ℝ) →L[ℝ] ℝ, (∀ w, L w = f.linearCombination ℝ w) ∧ ∃ g ∈ 𝔹.G, ∃ A ≥ 0, 𝔹.Rigid η c L g A := by
    induction f using Finsupp.induction_linear with intro η pos
    | zero => exact ⟨0, by simp, 1, one_mem _, 0, le_rfl, (Fits.zero pos).rigid⟩
    | add _ _ p q =>
      obtain ⟨⟨L, e, g, m, A, a, p⟩, L', e', g', m', A', a', q⟩ := And.intro (p _ (half_pos pos)) (q _ (half_pos pos))
      refine ⟨L + L', by simp [e, e'], _, mul_mem m m', _, add_nonneg a a', fun _ _ _ W d d' l k => (abs_add_le ..).trans ?_⟩
      exact (add_le_add (p d d' l k) (q d d' l k)).trans (by
        linarith [mul_le_mul_of_nonneg_left (W.corank_mono (dvd_mul_right g g')) a, mul_le_mul_of_nonneg_left (W.corank_le_mul g g') a'])
    | single a s =>
      obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt pos |s|
      obtain ⟨g, m, A, A0, p⟩ := r.rigid two a pos
      refine ⟨s • .proj a, by simp, g, m, |s| * A, by positivity, fun _ _ _ W d d' l k => (abs_mul ..).trans_le ?_⟩
      exact (mul_le_mul_of_nonneg_left (p d d' l k) (abs_nonneg s)).trans (by linarith [mul_le_mul_of_nonneg_right small.le W.len_nonneg])
  obtain ⟨f, g, m, K, K0, near⟩ := s.exists_linear h η0.le c
  obtain ⟨L, e, g', m', A, A0, rigid⟩ := key f η η0
  have z : 0 ≤ ∑ a ∈ f.support, |f a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨L, g * g', K + A + ∑ a ∈ f.support, |f a|, η0, mul_mem m m', by positivity, fun {w d} l => ?_, fun {_ W} d => ?_, fun _ _ _ W d d' l k => ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg K0 A0)) ((abs_nonneg _).trans (l 0)))
    rw [e, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs (fun a => f a * w a) _).trans (Finset.sum_le_sum fun a _ => by rw [abs_mul]; gcongr; exact l a)
  · exact e _ ▸ (near d).trans (add_le_add le_rfl (mul_le_mul (by linarith) (W.corank_mono (dvd_mul_right ..)) (W.corank_nonneg _) (by positivity)))
  · exact (rigid d d' l k).trans (add_le_add le_rfl (mul_le_mul (by linarith) (add_le_add (W.corank_le_mul ..) le_rfl)
      (add_nonneg (W.corank_nonneg _) d'.defect_nonneg) (by positivity)))

end Band
end FormsAsCovers.Bound.Flat
