import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.StabilisingOperators
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Main

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] {d : ℕ} (X : Grand.Variety K E d)

theorem drift_le_of_fraction {P N : Set F} {s σ y : F} {g : 𝔖} {Λ c : ℝ} (f : P.Finite) (l : 0 < Λ) (o : 1 ≤ c) (mem : σ ∈ span Kᵐᵒᵖ N) (u : IsUnit σ)
    (h : ev s * od σ ∈ span Kᵐᵒᵖ ((g • ·) '' N) ⊔ ideal K y) : drift K Λ P s ≤ ‖y‖ + excess K (Λ * c) P ∅ + (c + 2) * excess K Λ (tens N P) (od '' P) := by
  obtain ⟨β, b, _, ⟨w, rfl⟩, eq⟩ := Submodule.mem_sup.1 h
  obtain ⟨τ, right, left⟩ := isUnit_iff_exists.1 (u.map od)
  have x : drift K Λ P (od σ) ≤ _ := (drift_move _).trans_le (drift_le_of_mem mem)
  have z : drift K Λ P β ≤ _ := (drift_copy g⁻¹).ge.trans (drift_le_of_mem (N := N) (by simpa using copy_mem_span g⁻¹ b))
  have near : ‖ev s - β * τ‖ ≤ ‖y‖ := by rw [← mul_one (ev s), ← right, ← mul_assoc, ← eq, ← sub_mul, add_sub_cancel_left, mul_assoc]; exact rank_mul_le_left ..
  rw [← show drift K Λ P (ev s) = _ from drift_move _]
  grw [drift_le_add_norm (β * τ), near, drift_mul, drift_inv f left l o, z, x]
  linarith

theorem exists_volumes : ∃ v : ℕ → ℝ, (∀ t : ℕ, 0 < v t ∧ v t ≤ X.vol ((t + 1 : ℝ) • X.H) ∧ IsStable K late X.κ (X.pad ((t + 1 : ℝ) • X.H)) (v t)) ∧
    ∀ n, ∀ c > 1, ∀ᶠ t in atTop, v (t + n) < c * v t := by
  choose v pos s using fun t : ℕ => X.axioms.stable (t + 1) (by positivity)
  simp only [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at s
  have vol (t : ℕ) : X.vol ((t : ℝ) • X.H) = t ^ d * X.vol X.H := by simpa using Grand.Variety.vol_smul X X.polytope (Nat.cast_nonneg (α := ℚ) t)
  have hi (t : ℕ) : v t ≤ X.vol ((t + 1 : ℝ) • X.H) := by
    have := Pads.Rk_space (s t) ▸ X.axioms.Rk_Γ _ ▸ Rk.mono_left (Y := ⊥) (X.space_le_Γ ((t + 1 : ℝ) • X.H))
    exact (ENNReal.ofReal_le_ofReal_iff'.1 this).resolve_right (pos t).not_ge
  have lo (t : ℕ) : X.vol ((t : ℝ) • X.H) ≤ v t := ENNReal.toReal_le_of_le_ofReal (pos t).le (Pads.Rk_space (s t) ▸ Rk.mono_left
    (show X.Γ ((t : ℝ) • X.H) ≤ _ from iInf₂_le_of_le 1 one_pos (by rw [← add_smul])))
  have big : 0 < X.vol X.H := by simpa using (pos 0).trans_le (hi 0)
  refine ⟨v, fun t => ⟨pos t, hi t, s t⟩, fun n c (l : 1 < c) => ?_⟩
  filter_upwards [eventually_gt_atTop 0, (((tendsto_const_div_atTop_nhds_zero_nat (n + 1 : ℝ)).const_add 1).pow d).eventually_lt_const (u := c) (by simpa)] with t t0 lt
  grw [hi, ← lo, ← Nat.cast_succ, vol, vol, ← mul_assoc]
  gcongr
  rw [← div_lt_iff₀ (by positivity), ← div_pow]
  exact lt.trans_eq' (by congr 1; push_cast; field)

section
variable {X} {v : ℕ → ℝ} (pos : ∀ t, 0 < v t) (stable : ∀ t : ℕ, IsStable K late X.κ (X.pad ((t + 1 : ℝ) • X.H)) (v t))
include pos stable

theorem tendsto_excess_pad (t : ℕ) {c} (o : 1 ≤ c) : Tendsto (fun i => excess K (X.κ i * v t * c) (X.pad ((t + 1 : ℝ) • X.H) i) ∅) late (𝓝 c⁻¹) := by
  simpa [mul_assoc, div_mul_cancel_left₀ (pos t).ne', inv_le_one_of_one_le₀ o] using stable t _ (mul_pos (pos t) (one_pos.trans_le o))

theorem eventually_keeps (slow : ∀ n, ∀ c > 1, ∀ᶠ t in atTop, v (t + n) < c * v t) (n : ℕ) {ε} (e : 0 < ε) : ∀ᶠ t : ℕ in atTop, ∀ᶠ N in X.sections ((n : ℝ) • X.H),
    ∀ᶠ i in late, excess K (X.κ i * v t) (tens N (X.pad ((t + 1 : ℝ) • X.H) i)) (od '' X.pad ((t + 1 : ℝ) • X.H) i) ≤ 4 * ε := by
  have κ (i) : (0 : ℝ) < X.κ i := mod_cast X.κ_pos i
  have lim (t u : ℕ) {c} (p : 0 < c) : Tendsto (fun i => excess K (X.κ i * v t * c) (X.pad ((u + 1 : ℝ) • X.H) i) ∅) late (𝓝 (min 1 (v u / (v t * c)))) := by
    simpa only [mul_assoc] using stable u _ (mul_pos (pos t) p)
  have large {ε : ℝ} (e : 0 < ε) : ∃ c : ℝ, 1 ≤ c ∧ c⁻¹ < ε := ((eventually_ge_atTop 1).and (tendsto_inv_atTop_zero.eventually_lt_const e)).exists
  have mono {a b : ℝ} (l : a ≤ b) (i) : X.pad (a • X.H) i ⊆ X.pad (b • X.H) i := X.pad_mono fun G => mul_le_mul_of_nonneg_right l (X.H_nonneg G)
  obtain ⟨c, o, lt⟩ := large e
  have c0 := one_pos.trans_le o
  filter_upwards [slow (n + 1) (1 + ε) (by simpa)] with t near
  have := pos t
  filter_upwards [X.eventually_excess ((n : ℝ) • X.H) ((t + 1 : ℝ) • X.H) one_pos (ε := ε / max 1 (v t)⁻¹) (by positivity)] with N h
  filter_upwards [h, (((lim t (t + (n + 1)) c0).const_mul (c + 1)).sub ((tendsto_excess_pad pos stable t o).const_mul c)).eventually_le_const (u := 3 * ε) (by
    grw [min_le_right, near.le]; linear_combination (norm := skip) lt + ε * inv_le_one_of_one_le₀ o; exact le_of_eq (by field))] with i h few
  have := κ i
  rw [← add_smul, ← add_smul, show (n + (t + 1) + 1 : ℝ) = (t + (n + 1) : ℕ) + 1 by push_cast; ring] at h
  have a := excess_add_le (K := K) (mul_pos (κ i) (pos t)) c0 (X.pad ((((t + (n + 1) : ℕ) : ℝ) + 1) • X.H) i) (X.pad ((t + 1 : ℝ) • X.H) i)
  rw [union_eq_right.2 (mono (by gcongr; simp) i), ← excess_move GaussianFoundations.TestsBoundedBy.odd (X.finite_pad ..) (X.finite_pad ..)] at a
  refine (excess_triangle _ (od '' X.pad ((((t + (n + 1) : ℕ) : ℝ) + 1) • X.H) i) _).trans ((add_le_add (show _ ≤ ε from ?_) ((le_sub_iff_add_le.2 a).trans few)).trans_eq (by ring))
  refine (excess_le_mul (le_max_left 1 (v t)⁻¹)).trans ((le_div_iff₀' (by positivity)).1 ((excess_mono ?_ subset_rfl subset_rfl).trans h))
  grw [← le_max_right, mul_inv_cancel_right₀ (pos t).ne']

end

theorem Generates.ratio {S N : Set F} (gen : Generates K S) (f : F →ₒ X.F) (const : ∀ a, f (emb K F a) = emb K X.F a) (h : ∀ s ∈ S, IsRatio X.toPads {f s})
    (fin : N.Finite) : IsRatio X.toPads (f '' N) := by
  obtain ⟨v, all, slow⟩ := exists_volumes X
  choose pos hi stable using all
  have κ (i) : (0 : ℝ) < X.κ i := mod_cast X.κ_pos i
  have large {ε : ℝ} (e : 0 < ε) : ∃ c : ℝ, 1 ≤ c ∧ c⁻¹ < ε := ((eventually_ge_atTop 1).and (tendsto_inv_atTop_zero.eventually_lt_const e)).exists
  have mono {a b : ℝ} (l : a ≤ b) (i) : X.pad (a • X.H) i ⊆ X.pad (b • X.H) i := X.pad_mono fun G => mul_le_mul_of_nonneg_right l (X.H_nonneg G)
  refine isRatio_of_narrow X (fin.image f) fun δ δ0 => ?_
  suffices ∀ᶠ a in (atTop : Filter ℕ).curry late, excess K (X.κ a.2 * v a.1) (tens (f '' N) (X.pad ((a.1 + 1 : ℝ) • X.H) a.2)) (od '' X.pad ((a.1 + 1 : ℝ) • X.H) a.2) ≤ δ by
    obtain ⟨t, h⟩ := (eventually_curry_iff.1 this).exists
    refine ⟨t + 1, by positivity, h.mono fun i => le_trans ?_⟩
    push_cast
    exact excess_mono (by grw [hi]) subset_rfl (add_smul (t + 1 : ℝ) _ X.H ▸ image_mono (mono (le_add_of_nonneg_left (by positivity)) i))
  refine gen.eventually_le (P := fun a : ℕ × ℕ => X.pad ((a.1 + 1 : ℝ) • X.H) a.2) (Λ := fun a => X.κ a.2 * v a.1)
    (.of_forall fun a => ⟨X.finite_pad .., mul_pos (κ _) (pos _)⟩)
    (fun ε e => (large e).imp fun c h => ⟨h.1, eventually_curry_iff.2 (.of_forall fun t => (tendsto_excess_pad pos stable t h.1).eventually_le_const h.2)⟩) f const (fun s m ε e => ?_) fin δ0
  obtain ⟨D, -, frac⟩ := h s m (ε / 3) (by positivity)
  obtain ⟨c, o, lt⟩ := large (ε := ε / 3) (by positivity)
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) (4 * (c + 2))
  obtain ⟨n, -, sub⟩ := X.exists_pad_subset (D ⊔ (D + D))
  have terms : Tendsto (X.pad ((n : ℝ) • X.H) · ∪ 1) late (X.sections ((n : ℝ) • X.H)) := X.tendsto_union.comp ((X.axioms.tendsto_pad _).prodMk
    fun U m => Eventually.of_forall (f := late.toFilter) fun _ => X.one_mem_sections (X.sections_mono (fun G => mul_nonneg n.cast_nonneg (X.H_nonneg G)) m))
  refine eventually_curry_iff.2 ((eventually_keeps pos stable slow n η0).mono fun t keep => ?_)
  obtain ⟨j, keep, σ, mem, u, g, y, norm, frac⟩ := ((terms.eventually keep).and frac).exists
  have le {A} (l : A ≤ D ⊔ (D + D)) : X.pad A j ⊆ X.pad ((n : ℝ) • X.H) j := (X.pad_mono l).trans (sub j)
  filter_upwards [keep, (tendsto_excess_pad pos stable t o).eventually_le_const lt] with i keep few
  have := drift_le_of_fraction (X.finite_pad ((t + 1 : ℝ) • X.H) i) (mul_pos (κ i) (pos t)) o (Submodule.span_mono (union_subset_union_left _ (le le_sup_left)) mem) u
    (sup_le_sup_right (Submodule.span_mono (image_mono ((le le_sup_right).trans subset_union_left))) (ideal K y) (frac _ rfl))
  linear_combination this + norm + few + (c + 2) * keep + small

end FormsAsCovers.Powers
