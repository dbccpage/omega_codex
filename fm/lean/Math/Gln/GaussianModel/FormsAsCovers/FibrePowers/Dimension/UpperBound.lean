import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Defs
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Rays
import Gln.GaussianModel.FormsAsCovers.FibrePowers.StableMultiplicities.Mean

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open Grand.Variety (late)

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {φ : Flow k} {Λ a s : ℝ}

namespace Smallness.Stable
variable {I : Type} {𝓣 : Smallness φ} {𝒰 : Ultrafilter I} {N M W Z : I → Sys Ω} (𝓢 : 𝓣.Stable 𝒰 W)

theorem exists_base₂ (x : Systems k 𝒰 N) (y : Systems k 𝒰 M) : ∃ P κ, 𝓣.IsBase 𝒰 𝓢.hull P κ N ∧ 𝓣.IsBase 𝒰 𝓢.hull P κ M :=
  have ⟨P, κ, _, _, _, h⟩ := 𝓢.bases (s := {N, M}) (by simp)
  ⟨P, κ, h N (by simp) x, h M (by simp) y⟩

theorem le_of_under (u : Under k 𝒰 N M) (x : Systems k 𝒰 N) (y : Systems k 𝒰 M) (l : 0 ≤ Λ) : 𝓢.hull N Λ ≤ 𝓢.hull M Λ := by
  obtain ⟨P, κ, a, b⟩ := 𝓢.exists_base₂ x y
  have p := a.negligible.systems
  rw [← a.eq l, ← b.eq l]; exact (u.mul_left p).hullIn_le (p.mul x) (p.mul y) a.pos l

theorem negligible_mul_le (z : 𝓣.Negligible 𝒰 Z) (x : Systems k 𝒰 N) (l : 0 ≤ Λ) : 𝓢.hull (Z * N) Λ ≤ 𝓢.hull N Λ :=
  le_of_forall_pos_le_add fun _ e => have ⟨δ, d, h⟩ := 𝓢.small x l e; h Z (z δ d)

def HasOrder (N : ℕ → I → Sys Ω) (a : ℝ) : Prop := ∀ η > 0, ∃ K > 0, ∀ᶠ t : ℕ in atTop, 𝓢.hull (N t) (K * t ^ a) ≤ η * (K * t ^ a)

variable {𝓢}

theorem HasOrder.under {N M : ℕ → I → Sys Ω} (h : 𝓢.HasOrder M a) (u : ∀ᶠ t in atTop, Under k 𝒰 (N t) (M t) ∧ Systems k 𝒰 (N t) ∧ Systems k 𝒰 (M t)) :
    𝓢.HasOrder N a := fun η e => (h η e).imp fun K ⟨p, h⟩ => ⟨p, by
  filter_upwards [h, u] with t h u using (𝓢.le_of_under u.1 u.2.1 u.2.2 (by positivity)).trans h⟩

theorem HasOrder.dim_le (h : 𝓢.HasOrder (φ.along · W) a) (w : Systems k 𝒰 W) : 𝓢.D ≤ a := by
  obtain ⟨K, p, h⟩ := h _ one_half_pos
  by_contra! lt
  obtain ⟨t, h, pos, big⟩ := (h.and ((eventually_gt_atTop 0).and
    (((tendsto_rpow_atTop (sub_pos.2 lt)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K))).exists
  have e := 𝓢.flow (t := t) (Λ := K * t ^ a / t ^ 𝓢.D) w (by positivity) (by positivity)
  rw [Function.comp, Real.rpow_sub (by positivity), le_div_iff₀ (by positivity), ← div_le_one (by positivity)] at big
  rw [𝓢.ruler (by positivity), min_eq_right big, Rat.cast_natCast, mul_div_cancel₀ _ (by positivity)] at e
  linarith [show 0 < K * (t : ℝ) ^ a by positivity]

end Smallness.Stable

theorem Smallness.IsBase.tendsto_hull {I : Type} {𝓣 : Smallness φ} {𝒰 : Ultrafilter I} {h P κ N} (b : 𝓣.IsBase 𝒰 h P κ N) (l : 0 ≤ Λ) :
    Tendsto (fun n => (P n * N n).hull k (Λ * κ n) / κ n) 𝒰 (𝓝 (h N Λ)) := b.eq l ▸ tendsto_hullIn (b.negligible.systems.mul b.over) b.pos l

theorem Factor.Ruler.exists_gain {𝓕 : Factor} (R : 𝓕.Ruler) (e C : ℕ) {η : ℝ} (η0 : 0 < η) (s0 : 0 ≤ s) : ∃ K > 0, ∀ t ≥ (1 : ℝ), ∀ E N,
    𝓕.H.Size E (s * t) → 𝓕.H.Gains e C E t → (∀ T > 0, 𝓕.H.Within late N T (s * t)) → ∃ P, 𝓕.H.Negligible late P ∧ ∀ᶠ n in late, ∃ X : Sys 𝓕.F, ∃ u > 0,
      X.IsSub 𝓕.k (P n * R.X n) ∧ 1 / 2 * (P n * R.X n).rank ≤ X.rank ∧ 1 - η ≤ (X * E).hull 𝓕.k u / u ∧
        (X * E * N n).hull 𝓕.k (K * t ^ (𝓕.d - e : ℝ) * u) ≤ 6 * η * (K * t ^ (𝓕.d - e : ℝ) * u) := by
  obtain ⟨A, A0, tail⟩ := 𝓕.stable.tail
  obtain ⟨b, w⟩ := R.bounded
  have b0 := (w 1 one_pos).nonneg zero_le_one
  have v0 := R.big
  have vol := R.fills.hull_eq R.polytope v0.le
  rw [min_self] at vol
  generalize Volume.vol _ R.Q = v at v0 vol
  obtain ⟨T, T0, hT⟩ : ∃ T > 0, max 2 η⁻¹ ^ C * (1 + 2 * (1 + 2 * b)) = T := ⟨_, by positivity, rfl⟩
  obtain ⟨B, B0, hB⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (A * (b + 6 * s) / η))).exists
  refine ⟨2 * A * B ^ 𝓕.d * T ^ e / (η * v), by positivity, fun t t1 E N size gain small => ?_⟩
  have t0 := one_pos.trans_le t1
  have Bt := mul_pos B0 t0
  have all := (w _ Bt).mul (Sizes.Within.mul (X := fun _ => E) (.of_forall fun _ => ⟨size.over, size.le Bt.le⟩) (small _ Bt) Bt.le) Bt.le
  obtain ⟨P, κ, first, second⟩ := 𝓕.stable.exists_reads₂ R.bounded.systems all.systems
  obtain ⟨L, L0, hL⟩ : ∃ L > 0, L = A * (B * t) ^ 𝓕.d / η := ⟨_, by positivity, rfl⟩
  refine ⟨P, first.negligible, ?_⟩
  filter_upwards [(first.negligible.within T0.le one_pos).mul (w T T0) T0.le, small 1 one_pos,
    (first.tendsto v0.le).eventually_const_le (show 3 / 4 * v < _ by linarith), (second.tendsto L0.le).eventually_le_const (show _ < 3 * η * L by
      have := tail _ _ ((b + 6 * s) * t) L Bt L0.le (all.mono (by nlinarith))
      rw [mul_div_mul_right _ _ t0.ne'] at this
      linear_combination this - (eq_div_iff η0.ne').1 hL + L * (div_le_comm₀ η0 B0).1 hB + η * L0)] with n ⟨o, tilt⟩ ⟨x, _⟩ lo hi
  have := first.pos n
  rw [le_div_iff₀ this] at lo
  rw [div_le_iff₀ this, Pi.mul_apply, ← mul_assoc, Pi.mul_apply] at hi
  rw [Pi.mul_apply] at o tilt
  obtain ⟨X, σ, sub, -, rank, -, full, tan⟩ := exists_minimiser (Λ := v * κ n / 2) o (by positivity)
  have half : 1 / 2 ≤ σ := le_of_mul_le_mul_left (by linarith [tan (v * κ n) (by positivity), o.hull_le (Λ := v * κ n / 2) (by positivity)]) (mul_pos v0 this)
  have share : 1 / 2 * (P n * R.X n).rank ≤ X.rank := rank ▸ mul_le_mul_of_nonneg_right half o.pos.le
  obtain ⟨y, full⟩ := full (by linarith)
  refine ⟨X, v * κ n / 2 * (t / T) ^ e, by positivity, sub, share, (le_div_iff₀ (by positivity)).2 ?_, ?_⟩
  · refine le_trans ?_ (gain.le y (by positivity) full (le_max_left 2 η⁻¹) T0 (le_trans ?_ hT.le)) <;> gcongr
    exacts [inv_le_of_inv_le₀ η0 (by simp), by linarith [𝓕.H.tilt_of_share sub o share T0.le]]
  · rw [show 2 * A * B ^ 𝓕.d * T ^ e / (η * v) * t ^ (𝓕.d - e : ℝ) * (v * κ n / 2 * (t / T) ^ e) = L * κ n by
      simp only [hL, Real.rpow_sub t0, Real.rpow_natCast, mul_pow, div_pow]; field_simp]
    rw [mul_assoc X]; linarith [share_mul_hull_le sub o share (size.over.mul x) (mul_pos L0 this).le]

namespace Compositum
variable {J : Type} [Fintype J] {𝓕 : J → Factor} (𝓚 : Compositum 𝓕 φ) {j : J}

def image (j : J) : (ℕ → Sys (𝓕 j).F) →* ℕ → Sys Ω := (sysMap (𝓚.emb j)).compLeft ℕ

omit [Fintype J] in
theorem image_apply (N n) : 𝓚.image j N n = sysMap (𝓚.emb j) (N n) := rfl

omit [Fintype J] in
theorem systems_image {N} (x : Systems (𝓕 j).k late N) : Systems k late (𝓚.image j N) := x.mono fun _ => over_emb (𝓚.const j)

theorem prod_image (N) : ∏ j, 𝓚.image j (N j) = 𝓚.family N := by ext1; simp [family, prod_apply, image_apply]

variable [Complete Ω] {𝓚} {W : ℕ → Sys Ω} {𝓢 : 𝓚.smallness.Stable late W}

theorem hasOrder_trade (R : (𝓕 j).Ruler) {e C : ℕ} {E : ℕ → Sys (𝓕 j).F} {N : ℕ → ℕ → Sys (𝓕 j).F} {M : ℕ → ℕ → Sys Ω}
    (s0 : 0 ≤ s) (h : 𝓢.HasOrder (fun t => 𝓚.image j (R.X * fun _ => E t) * M t) a)
    (good : ∀ᶠ t : ℕ in atTop, (𝓕 j).H.Size (E t) (s * t) ∧ (𝓕 j).H.Gains e C (E t) t ∧ (∀ T > 0, (𝓕 j).H.Within late (N t) T (s * t)) ∧ Systems k late (M t)) :
    𝓢.HasOrder (fun t => 𝓚.image j (N t) * M t) ((𝓕 j).d - e + a) := fun η η0 => by
  obtain ⟨K, K0, gain⟩ := R.exists_gain e C (η := η / 9) (by positivity) s0
  obtain ⟨L, L0, h⟩ := h (η / 9) (by positivity)
  refine ⟨K * L, by positivity, ?_⟩
  filter_upwards [h, good, eventually_gt_atTop 0] with t h ⟨size, gains, small, m⟩ pos
  obtain ⟨P, neg, all⟩ := gain t (mod_cast pos) _ _ size gains small
  rw [Real.rpow_add (by positivity), mul_mul_mul_comm]
  have A0 : 0 < K * (t : ℝ) ^ ((𝓕 j).d - e : ℝ) := by positivity
  have B0 : 0 < L * (t : ℝ) ^ a := by positivity
  generalize K * (t : ℝ) ^ ((𝓕 j).d - e : ℝ) = A, L * (t : ℝ) ^ a = B at *
  have x := (small 1 one_pos).systems
  have y := (𝓚.systems_image (R.bounded.systems.mul (.const size.over))).mul m
  replace h := (𝓢.negligible_mul_le (Z := 𝓚.image j P) (fun δ d => 𝓚.small_emb j (neg δ d)) y B0.le).trans h
  obtain ⟨S, κ, first, second⟩ := 𝓢.exists_base₂ ((𝓚.systems_image x).mul m) ((𝓚.systems_image neg.systems).mul y)
  refine (le_of_tendsto_of_tendsto (first.tendsto_hull (by positivity)) (((second.tendsto_hull B0.le).const_mul (2 * A)).add_const (7 / 9 * η * (A * B))) ?_).trans
    (by linear_combination 2 * A * h)
  filter_upwards [all, x, m, first.negligible.systems, neg.systems.mul R.bounded.systems] with n ⟨X, u, u0, sub, share, lo, hi⟩ x m o p
  have := first.pos n
  have r := (isMeter_emb (𝓚.const j) (𝓕 j).stable.rich 𝓢.rich (m.mul o)).ruzsa (t := B * κ n / u)
    ((sub.over p ((mul_pos one_half_pos p.pos).trans_le share)).mul size.over) x u0 (mul_pos A0 u0) (by positivity)
  have sub' : (sysMap (𝓚.emb j) X).IsSub k (sysMap (𝓚.emb j) (P n * R.X n)) := by
    obtain ⟨_, _, _, c, l, rfl, e⟩ := sub
    rw [← e, sysMap_sys, sysMap_sys]; exact Sys.isSub_sys (𝓚.const j c) ((𝓚.emb j).toLax.mono l) _
  have b := share_mul_hull_le (σ := 1 / 2) sub' (over_emb (𝓚.const j) p) (by simpa only [rank_sysMap]) ((over_emb (𝓚.const j) size.over).mul (m.mul o))
    (mul_pos B0 this).le
  rw [div_mul_cancel₀ _ u0.ne', show B * κ n / u * (A * u) = A * B * κ n by field_simp] at r
  simp only [Pi.mul_apply, image_apply, map_mul, mul_comm (S n), mul_assoc (G := Sys Ω)] at r b ⊢
  grw [← lo, hi, (le_div_iff₀' one_half_pos).2 b] at r
  generalize Sys.hull _ k (A * B * κ n) = p, Sys.hull _ k (B * κ n) = q at r ⊢
  field_simp at r ⊢; linarith

omit [Complete Ω] in
theorem hasOrder_ruler : 𝓢.HasOrder (fun _ => W) 0 := fun η e => ⟨η⁻¹, by positivity, .of_forall fun t => by simp [𝓢.ruler (inv_pos.2 e).le, e.ne']⟩

theorem exists_within (R : ∀ j, (𝓕 j).Ruler) (C : ℕ) : ∃ s ≥ (C : ℝ), ∀ (j) {t : ℕ}, 0 < t → ∀ T > 0,
    (𝓕 j).H.Within late (fun n => (𝓕 j).φ.flow t ((R j).X n)) T (s * t) := by
  choose b flow using fun j => (R j).bounded.exists_flow (𝓕 j).stable.scales
  obtain ⟨s, big, le⟩ := ((eventually_ge_atTop (C : ℝ)).and (eventually_all.2 fun j => eventually_ge_atTop (b j))).exists
  exact ⟨s, big, fun j t p T q => (flow j t (by positivity) T q).mono (by grw [le j, mul_comm])⟩

theorem dim_le_add [DecidableEq J] {R} {𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)} {i : J} {e : J → ℕ} {C : ℕ} {E : ℕ → ∀ j, Sys (𝓕 j).F} {N : ℕ → Sys (𝓕 i).F}
    (h : ∀ᶠ t : ℕ in atTop, (∀ j, (𝓕 j).H.Size (E t j) (C * t) ∧ (𝓕 j).H.Gains (e j) C (E t j) t) ∧ (𝓕 i).H.Size (N t) (C * t) ∧
      Sys.Covers k 0 (sysMap (𝓚.emb i) (N t)) (𝓚.prod (E t)))
    (first : 𝓢.HasOrder (fun t : ℕ => 𝓚.image i ((fun n => (𝓕 i).φ.flow t ((R i).X n)) * fun _ : ℕ => N t) * ∏ j ∈ Finset.univ.erase i, 𝓚.image j (R j).X) a) :
    𝓢.D ≤ ∑ j ∈ Finset.univ.erase i, ((𝓕 j).d - e j : ℝ) + a := by
  obtain ⟨s, big, small⟩ := exists_within R C
  have s0 : 0 ≤ s := C.cast_nonneg.trans big
  let V j (t : ℕ) n := (𝓕 j).φ.flow t ((R j).X n)
  have o j := (R j).bounded.systems
  have v j t : Systems k late (𝓚.image j (V j t)) := 𝓚.systems_image ((o j).flow _ _)
  have rest : Systems k late (∏ j ∈ Finset.univ.erase i, 𝓚.image j (R j).X) := .prod fun j _ => 𝓚.systems_image (o j)
  change 𝓢.HasOrder (fun t => 𝓚.image i (V i t * _) * _) a at first
  have all (A : Finset J) : ∀ (M : ℕ → ℕ → Sys Ω) a, (∀ᶠ t in atTop, Systems k late (M t)) → 𝓢.HasOrder (fun t => (∏ j ∈ A, 𝓚.image j ((R j).X * fun _ => E t j)) * M t) a →
      𝓢.HasOrder (fun t => (∏ j ∈ A, 𝓚.image j (V j t)) * M t) (∑ j ∈ A, ((𝓕 j).d - e j : ℝ) + a) := by
    induction A using Finset.cons_induction with
    | empty => simp
    | cons j A _ ih =>
      intro M a m order
      simp only [Finset.prod_cons, Finset.sum_cons, mul_assoc, add_assoc] at order ⊢
      refine hasOrder_trade (R j) (C := C) (E := (E · j)) s0 ?_ ?_
      · simp only [mul_left_comm (𝓚.image j _)] at order ⊢
        exact ih _ _ ((h.and m).mono fun t h => (𝓚.systems_image ((o j).mul (.const (h.1.1 j).1.over))).mul h.2) order
      · filter_upwards [h, m, eventually_gt_atTop 0] with t ⟨g, _⟩ m p
        exact ⟨(g j).1.mono (by gcongr), (g j).2, small j p, (Systems.prod fun j _ => v j t).mul m⟩
  have last := all (Finset.univ.erase i) (𝓚.image i <| V i ·) _ (.of_forall (v i)) <| first.under <| h.mono fun t ⟨g, n, c⟩ => by
    have x j : Systems k late (𝓚.image j fun _ => E t j) := 𝓚.systems_image (.const (g j).1.over)
    have u : Under k late (∏ j ∈ Finset.univ.erase i, 𝓚.image j fun _ => E t j) (𝓚.image i fun _ => N t) :=
      (Under.mul_self 𝓢.rich (.prod fun j _ => x j) (x i)).trans <| by
        rw [Finset.mul_prod_erase _ (fun j => 𝓚.image j fun _ => E t j) (Finset.mem_univ i), prod_image]; exact .of_zero (.of_forall fun _ => c)
    simp only [map_mul, Finset.prod_mul_distrib]
    exact ⟨(u.mul_left (rest.mul (v i t))).congr (by ac_rfl) (by ac_rfl), (rest.mul (.prod fun j _ => x j)).mul (v i t),
      ((v i t).mul (𝓚.systems_image (.const n.over))).mul rest⟩
  have w : Systems k late (𝓚.ruler R) := by rw [ruler, ← prod_image]; exact .prod fun j _ => 𝓚.systems_image (o j)
  refine Smallness.Stable.HasOrder.dim_le (last.under ((eventually_gt_atTop 0).mono fun t p => ?_)) w
  rw [Finset.prod_erase_mul _ (fun j => 𝓚.image j (V j t)) (Finset.mem_univ i)]
  exact ⟨.of_eq (by rw [prod_image, 𝓚.along_family (by positivity)]; simp [V]), w.along (by positivity), .prod fun j _ => v j t⟩

theorem dim_le {R} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) (i : J) (e : J → ℕ) (C : ℕ) (h : ∀ᶠ t : ℝ in atTop, ∃ (E : ∀ j, Sys (𝓕 j).F) (N : Sys (𝓕 i).F),
      (∀ j, (𝓕 j).H.Size (E j) (C * t) ∧ (𝓕 j).H.Gains (e j) C (E j) t) ∧ (𝓕 i).H.Size N (C * t) ∧
        Sys.Covers k 0 (sysMap (𝓚.emb i) N) (𝓚.prod E) ∧ Sys.Covers k 0 1 (sysMap (𝓚.emb i) (E i))) : 𝓢.D ≤ ∑ j, ((𝓕 j).d - e j : ℝ) := by
  classical
  obtain ⟨E, h⟩ := Filter.skolem.1 (tendsto_natCast_atTop_atTop.eventually h)
  obtain ⟨N, h⟩ := Filter.skolem.1 h
  obtain ⟨s, big : _ ≤ _, small⟩ := exists_within R C
  have s0 : 0 ≤ s := C.cast_nonneg.trans big
  have o j := (R j).bounded.systems
  have rest : Systems k late (∏ j ∈ Finset.univ.erase i, 𝓚.image j (R j).X) := .prod fun j _ => 𝓚.systems_image (o j)
  have first := hasOrder_trade (𝓢 := 𝓢) (R i) (e := e i) (C := C) (E := (E · i)) (N := fun t => (fun n => (𝓕 i).φ.flow t ((R i).X n)) * fun _ : ℕ => N t) (s := 3 * s)
    (M := fun _ => ∏ j ∈ Finset.univ.erase i, 𝓚.image j (R j).X) (by positivity) (hasOrder_ruler.under <| h.mono fun t ⟨g, _, _, c⟩ => by
      rw [ruler, ← prod_image, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      refine ⟨.mul_right ?_ rest, (𝓚.systems_image ((o i).mul (.const (g i).1.over))).mul rest, (𝓚.systems_image (o i)).mul rest⟩
      simpa using (Under.of_zero (M := 1) (N := 𝓚.image i fun _ : ℕ => E t i) (.of_forall fun _ => c)).mul_left (𝓚.systems_image (o i))) <| by
        filter_upwards [h, eventually_gt_atTop 0] with t ⟨g, n, _⟩ p
        exact ⟨(g i).1.mono (by gcongr; linarith), (g i).2, fun T q =>
          ((small i p T q).mul (.of_forall fun _ => ⟨n.over, n.le (le_of_lt q)⟩) (le_of_lt q)).mono (by grw [big]; linarith), rest⟩
  exact (dim_le_add (h.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) first).trans_eq (by rw [add_zero, Finset.sum_erase_add _ _ (Finset.mem_univ i)])

end Compositum
end FormsAsCovers.Powers
