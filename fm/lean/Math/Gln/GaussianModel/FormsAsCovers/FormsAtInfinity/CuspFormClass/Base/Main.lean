import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Base.ModulusDivisor
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Base.ShortDifferential
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Base.GoodPairs
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Base.StrictTransforms

namespace FormsAsCovers.Infinity.True

open Grand NumberField Pole Filter Topology Base
open Grand.Limit hiding Tame
open FormsAsCovers.Graph (Pair IsChains IsDivisor IsGauss base)
open FormsAsCovers.Tube (view)
open Polar (large Labels HasLabel)
open scoped ContDiff

variable {n k N d : ℕ} [HasField n] {P Q : Type} {pr : P → Pair n} {S : Set P} {φ : P → Q} {c : Q → Chain (base n)} {ε M₁ : ℝ} {ψ χ : ℝ → ℝ} {V W τ : Q → ℝ}

theorem IsSlender.shrink {At At' : P → Point k → Prop} {z τ V V' W y₀ η} (h : IsSlender At z τ V W y₀ η) (a : ∀ p x, At' p x → detAt x ≠ 0 → At p x) (l : V' ≤ V) :
    IsSlender At' z τ V' W y₀ η :=
  ⟨l.trans h.le, h.depth, h.wide.imp fun _ h p x m ne => h p x (a p x m ne) ne, h.near.imp fun _ h p x m ne s pos => h p x (a p x m ne) ne s (pos.trans_le (l p))⟩

variable [Divisors P] [Divisors Q]

theorem exists_base_labels [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (h : IsChains c) :
    ∃ (K : Patch.Complexify (base n) 1) (B : Labels 1 Q), (∀ q, B.z q = (c q).z) ∧ (∀ {κ q x}, B.At κ q x → ∃ κ, HasLabel K (view (c q) 1) κ x) ∧
      ∀ q, 0 < (c q).z → 0 < (c q).mirror.z → ∃ x, (∃ κ, HasLabel K (view (c q) 1) κ x) ∧ (x.1 0 0 ≠ 0 → ∃ κ, B.At κ q x) := by
  obtain ⟨K, frames⟩ := Polar.exists_complex_frames (n := base n) (k := 1) hi two
  have complex q := frames (c q) (h.1 q) ⟨fun _ b _ => b.q.rank_le_width.trans (b.rank_le.trans two.le), fun _ _ => (Matrix.rank_le_width _).trans two.le⟩
  refine ⟨K, Polar.labels K (c := fun q => view (c q) 1) (.moved ⟨h.2, h.3⟩ _) complex, fun _ => Chain.smul_z .., fun l => ⟨_, l⟩, fun q z z' => ?_⟩
  obtain ⟨b, -, blurred, -⟩ := (Patch.exists_base_points hi two).choose_spec _ (h.1 q) z z'
  have cx : Patch.IsComplex K (view (c q) 1) := by simpa using complex q 1 (.one_left _)
  obtain ⟨b, x, blurred, r⟩ := cx.exists_point blurred
  have l : HasLabel K (view (c q) 1) _ x := ⟨b, blurred, rfl, r⟩
  exact ⟨x, ⟨_, l⟩, fun ne => ⟨⟨l.isUnit.unit, l.commute cx (by simpa [detAt] using ne)⟩, l⟩⟩

variable (pr S φ c) in
structure LiesOver : Prop where
  pulls : Pulls S φ
  chains : IsChains c
  det : ∀ p ∈ S, (pr p).det = c (φ p)
  zero : ∀ p ∉ S, ∀ f, (pr p).det.G f = 0

namespace LiesOver

variable (h : LiesOver pr S φ c)
include h

theorem z_eq {p} (m : p ∉ S) : (pr p).chain.z = 0 := by rw [← (legs_det _).1]; simp [Chain.z, Chain.anomaly, h.zero p m]

theorem pull_z : pull S φ (c · |>.z) = fun p => (pr p).chain.z := funext fun p => by
  by_cases m : p ∈ S
  exacts [by simp [pull, m, ← h.det p m, legs_det], by simp [pull, m, h.z_eq m]]

theorem mem {p} (pos : 0 < (pr p).chain.z) : p ∈ S := by_contra fun m => pos.ne' (h.z_eq m)

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]

theorem isQuarter [NeZero N] [NeZero d] (s : IsStrict c ψ N d M₁ W) (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) (one : ψ ≤ 1) :
    Near.Copy.IsQuarter pr N d M₁ (pull S φ W) := fun p => by
  by_cases m : p ∈ S
  · simpa only [← h.det p m, legs_det, zp_det_eq_zp_chain, pull, Set.indicator_of_mem m, Function.comp] using s.isUnder near one (h.chains.1 (φ p))
  simp only [pull, Set.indicator_of_notMem m, h.z_eq m, ← zp_det_eq_zp_chain]
  simp only [Chain.zp, Chain.anomaly, h.zero p m, max_self, mul_zero, add_zero]
  exact ⟨fun _ _ => Graph.graph_nonneg .., by simp⟩

variable [NeZero n] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (pε : 0 < ε) (good : ∀ p, pr p ∈ good n ε) {K : Patch.Complexify n k}
include hi two pε good

theorem exists_root (L : Labels k P) (ez : ∀ p, L.z p = (pr p).chain.z)
    (label : ∀ p x, detAt x ≠ 0 → ((∃ κ, L.At κ p x) ↔ ∃ κ, HasLabel K (view (pr p).chain 1) κ x)) :
    ∃ G : Q → ℝ, IsConvex G ∧ ∀ᶠ y₀ in 𝓝[>] 0, BoundsRoot L y₀ (pull S φ G) := by
  obtain ⟨K', B, bz, sound, full⟩ := exists_base_labels hi two h.chains
  obtain ⟨δ, pδ, u, ⟨H, dom⟩, eu⟩ := exists_modulus B
  obtain ⟨_, -, square⟩ := B.exists_square
  obtain ⟨a, sa⟩ := dom.1.exists_size; obtain ⟨b, sb⟩ := dom.2.exists_size
  obtain ⟨G, cG, -, eG⟩ := square (S := max 1 (max a b)) dom.1 dom.2 (sa.mono (by simp)) (sb.mono (by simp)) one_pos (by simp)
  refine ⟨_, cG.const_mul two_pos.le, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT pε, Ioc_mem_nhdsGT (show 0 < min 1 δ / Real.exp 2 by positivity)] with y₀ l₁ l₂ X le
  obtain ⟨v, cv, ev⟩ := eG X le
  refine ⟨_, h.pulls _ (cv.const_mul two_pos.le), fun κ p x a ne near small => ?_⟩
  obtain ⟨_, has⟩ := (label p x ne).1 ⟨κ, a⟩
  have z := legs_pos has; have m := h.mem z.1
  have tiny := le_min_iff.1 (norm_le_of_log ne near (small.trans l₂.2))
  have legs := legs_det (pr p)
  rw [h.det p m] at legs
  obtain ⟨q, l, full⟩ := full (φ p) (z.1.trans_eq legs.1.symm) (z.2.trans_eq legs.2.symm)
  have same {q} (l : ∃ κ, HasLabel K' (view (c (φ p)) 1) κ q) : ‖q.1 0 0‖ = ‖detAt x‖ ∧ ‖q.2.1 0 * q.2.2 0‖ = ‖detAt x * yAt x‖ ∧ yAt x ≠ 0 := by
    rw [← h.det p m] at l
    exact (moduli (good p) has ne (small.trans l₁.2) l.choose_spec).imp_right (.imp_right And.left)
  obtain ⟨ν, on⟩ := full (by rwa [← norm_ne_zero_iff, (same l).1, norm_ne_zero_iff])
  replace bz : B.z (φ p) = L.z p := by rw [bz, legs.1, ez]
  have e : u (φ p) = B.z (φ p) * root x := eu ν _ q ‖detAt x * yAt x‖ on (by rwa [← norm_ne_zero_iff, (same l).1, norm_ne_zero_iff])
    (by rwa [(same l).1]) ⟨⟨norm_pos_iff.2 (mul_ne_zero ne (same l).2.2), tiny.1⟩, fun _ _ l => (same (sound l)).2.1⟩ tiny.2
  simp only [pull, Set.indicator_of_mem m, Function.comp]
  rw [ev _ (H (φ p)) (root x) (bz ▸ ez p ▸ z.1) (abs_root_le tiny.1) (by rw [e]) (by rw [e]), bz]; ring

theorem eventually_isNarrow [NeZero k] (L : Labels k P) (ez : ∀ p, L.z p = (pr p).chain.z)
    (label : ∀ p x, detAt x ≠ 0 → ((∃ κ, L.At κ p x) ↔ ∃ κ, HasLabel K (view (pr p).chain 1) κ x)) :
    ∀ᶠ y₀ in 𝓝[>] 0, ∀ᶠ Z in large Q, ∀ᶠ H in large P, ∀ {Y : Tests.Space P} (F : Norm.Fibre Y), (∀ u, u ∈ Y.Convex ↔ IsConvex u) → F.z = L.z → F.H = H →
      ∀ {A : Norm.Atlas k F} {N κ}, L.IsAtlas A N κ y₀ → IsNarrow A (pull S φ Z) := by
  obtain ⟨G, cG, root⟩ := h.exists_root hi two pε good L ez label
  filter_upwards [root, eventually_narrow L] with y₀ root narrow
  exact (Polar.eventually_above (cG.const_mul (show 0 ≤ 64 * Real.exp 2 by positivity))).mono fun Z above => narrow.mono fun H narrow =>
    narrow root (h.pulls _ cG) ((h.pulls _ above).congr fun p => by by_cases m : p ∈ S <;> simp [pull, m])

theorem eventually_isSlender : ∀ᶠ y₀ in 𝓝[>] 0, ∀ {ψ N d M₁ W}, IsStrict c ψ N d M₁ W → (∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) → ψ ≤ 1 → Real.exp (-M₁) ≤ y₀ / 2 →
    ∃ τ, IsDivisor τ ∧ τ.FactorsThrough c ∧ W ≤ τ ∧ ∀ {χ η}, ContDiff ℝ ∞ χ → χ ≤ ψ → (∀ σ, χ σ ≠ 0 → |σ| ≤ 2 * η ∧ ψ σ = 1) →
      ∃ V, IsStrict c χ N d (M₁ + 4) V ∧ (∀ q, V q + (c q).z ≤ W q) ∧
        IsSlender (fun p x => ∃ κ, HasLabel K (view (pr p).chain 1) κ x) (fun p => (pr p).chain.z) (pull S φ τ)
          (pull S φ V + fun p => (pr p).chain.z) (pull S φ W) y₀ η := by
  filter_upwards [Ioc_mem_nhdsGT pε, Ioc_mem_nhdsGT one_pos] with y₀ l₁ l₂ ψ N d M₁ W s near one big
  have pM : 0 ≤ M₁ := neg_nonpos.1 (Real.exp_le_one_iff.1 (by linarith [l₂.2]))
  obtain ⟨τ, dτ, base, wide⟩ := exists_wide (n := base n) two h.chains
  obtain ⟨R, pR, pole⟩ := s.pole
  refine ⟨_, s.isDivisor.max dτ, fun _ _ e => by simp only [base e, s.base e], fun _ => le_max_left .., fun {χ η} smooth le inner => ?_⟩
  obtain ⟨V, t, margin⟩ := s.exists_inside (n := Graph.base n) two h.chains smooth
    (.of_support_subset_isCompact isCompact_Icc fun σ m => abs_le.1 (inner σ m).1) pM le
  have key {p} {x : Point k} (a : ∃ κ, HasLabel K (view (pr p).chain 1) κ x) (ne : detAt x ≠ 0) (small : ‖yAt x‖ < y₀) :
      (∀ u, pull S φ u p = u (φ p)) ∧ (pr p).chain.z = (c (φ p)).z ∧ 0 < (c (φ p)).z ∧ IsQuaternion (c (φ p)) ∧
        ‖yAt x‖ = Real.exp (-(depth (c (φ p)) / (c (φ p)).z)) ∧ spot (c (φ p)) = -2 * ‖detAt x‖.log := by
    have z := (legs_pos a.choose_spec).1
    rw [← h.det p (h.mem z)]
    exact ⟨fun _ => Set.indicator_of_mem (h.mem z) _, (legs_det _).1.symm, z.trans_eq (legs_det _).1.symm,
      depth_label hi two (good p) a.choose_spec ne (small.le.trans l₁.2) (small.le.trans l₂.2)⟩
  refine ⟨V, t, margin, fun p => ?_, fun _ => Set.indicator_le_indicator (le_max_left ..), ⟨1, fun p x a ne small => ?_⟩, M₁ + 3 * R, fun p x a ne small => ?_⟩
  · rw [← h.pull_z]; by_cases m : p ∈ S <;> simp [pull, m, margin]
  all_goals obtain ⟨e, ez, z, q, y, pos⟩ := key a ne small; simp only [Pi.add_apply, e, ez, y]; intro on; have := mul_nonneg pM z.le
  · have := near (spot (c (φ p))) fun e => by linarith [e ▸ (pole _ q).1]
    refine ⟨by grind, ?_, Real.exp_le_exp.2 ?_⟩
    · grw [← big, ← Real.exp_add, Real.exp_le_exp, ← (pole _ q).1.trans (mul_le_of_le_one_right (depth_nonneg _) (one _))]; apply le_of_eq; field_simp; ring
    linarith [div_le_div_of_nonneg_right ((wide _ q this).trans (le_max_right (W (φ p)) _)) z.le]
  obtain ⟨l, e⟩ := inner (spot (c (φ p))) fun e => by linarith [e ▸ (t.pole.choose_spec.2 _ q).1]
  refine ⟨by grind, Real.exp_le_exp.2 ?_⟩
  have := (pole _ q).2
  grw [e, mul_one, mirror_le q (near _ (e ▸ one_ne_zero))] at this
  grw [this]; apply le_of_eq; field_simp; ring

end LiesOver

end FormsAsCovers.Infinity.True
