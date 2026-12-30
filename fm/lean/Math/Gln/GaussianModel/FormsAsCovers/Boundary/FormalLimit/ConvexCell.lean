import Gln.GaussianModel.FormsAsCovers.Boundary.FormalLimit.HalvesOverlap
import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.SmallCell

noncomputable section
namespace FormsAsCovers.Boundary.Tower
open Grand Grand.Limit Grand.𝔸 Set Filter Topology
variable {n : ℕ} [HasField n] {P : Type} [Divisors P] {S : Support P n} {c : P → Chain n} {w : ℝ} {x : Fin n → 𝔸} {φ : Test (Fin n) ℝ}

def bumps (x : Fin n → 𝔸) : Filter (Test (Fin n) ℝ) := (𝓝 x).smallSets.comap (Function.support ·) ⊓ 𝓟 {ψ | ∀ y, ψ y ∈ Icc 0 1}

omit [HasField n] in
theorem eventually_bumps {p : Test (Fin n) ℝ → Prop} :
    (∀ᶠ ψ in bumps x, p ψ) ↔ ∃ O ∈ 𝓝 x, ∀ ψ : Test (Fin n) ℝ, Function.support ψ ⊆ O → (∀ y, ψ y ∈ Icc 0 1) → p ψ :=
  eventually_inf_principal.trans ((𝓝 x).hasBasis_smallSets.comap _).eventually_iff

omit [HasField n] in
theorem eventually_half_le (pos : ∀ y, 0 ≤ φ y) (z : φ 0 = 0) (h : 0 < φ x) :
    ∃ B > 0, ∀ᶠ ψ in bumps x, ∀ c : Chain n, half c w ψ ≤ B * half c w φ := by
  refine ⟨2 / φ x, by positivity, eventually_bumps.2 ⟨_, (φ.continuous.tendsto x).eventually (lt_mem_nhds (half_lt_self h)), fun ψ s m c =>
    le_of_abs_le (Half.abs_half_le c z fun y => ?_)⟩⟩
  by_cases e : ψ y = 0
  · have := pos y; rw [e, abs_zero]; positivity
  have : φ x / 2 < φ y := s e
  rw [abs_of_nonneg (m y).1, div_mul_eq_mul_div]; exact (m y).2.trans ((one_le_div h).2 (by linarith))

structure IsAge (c : P → Chain n) (w : ℝ) (x : Fin n → 𝔸) (v : P → ℝ) : Prop where
  convex : IsConvex v
  le : ∃ Z, Small c Z ∧ ∀ᶠ ψ in bumps x, halves c w ψ ≤ (-v)⁺ + Z
  ge {φ : Test (Fin n) ℝ} : (∀ y, 0 ≤ φ y) → φ 0 = 0 → 0 < φ x →
    ∃ B > 0, ∀ᶠ ψ in bumps x, ∃ Z, Small c Z ∧ ∀ p, Z p < half (c p) w ψ → -v p ≤ B * half (c p) w φ + Z p

theorem exists_isAge (h : Leg S S.chain w) (z : x ≠ 0) : ∃ v, IsAge S.chain w x v := by
  obtain ⟨r, hr, D, _, den, cloud⟩ := h.exists_clouds (isCompact_singleton (x := x))
  obtain ⟨χ, pl, one, -⟩ := Half.exists_isPlateau hr z (den x rfl) univ_mem
  obtain ⟨g, pos, g0, g1, y, _, Z, cy, -, sZ, flat⟩ := h.exists_flatOn cloud pl one
  obtain ⟨u, cu, time⟩ := (isCut (Half.dim_ne_zero S.chain) h.pos).concave h.units
  obtain ⟨A, hA, inside⟩ := eventually_half_le (w := w) pos g0 (g1 ▸ one_pos)
  obtain ⟨W, sW, pW, age⟩ : ∃ W, Small S.chain W ∧ (∀ p, 0 ≤ W p) ∧
      ∀ᶠ ψ in bumps x, ∀ p, W p < half (S.chain p) w ψ → |half (S.chain p) w χ + (u p + y p)| ≤ W p := by
    refine ⟨fun p => (A + 1) * |Z p| + |cutTime (S.chain p) w + u p|, (sZ.abs.smul _).add (h.small time).abs, fun _ => by positivity, inside.mono fun ψ le p lt => ?_⟩
    have a := le_abs_self (Z p)
    have b := abs_nonneg (Z p)
    have t := abs_le.1 (le_refl |cutTime (S.chain p) w + u p|)
    have := abs_le.1 (flat p (lt_of_lt_of_le (b := half (S.chain p) w g) (by nlinarith [le (S.chain p)]) (le_abs_self _))).1
    simp only [Pi.sub_apply, halves_apply] at this
    rw [abs_le]; constructor <;> nlinarith
  refine ⟨fun p => u p + y p, cu.add cy, ⟨W, sW, ?_⟩, fun {φ} pos z' q => ?_⟩
  · filter_upwards [age, eventually_bumps.2 ⟨_, one, fun ψ s m p => Half.abs_half_le (w := w) (B := 1) (g := ψ) (S.chain p) pl.zero fun y => by
      by_cases e : ψ y = 0
      · simp [e, (pl.mem y).1]
      rw [abs_of_nonneg (m y).1, show χ y = 1 from s e, one_mul]; exact (m y).2⟩] with ψ age le p
    change half _ w ψ ≤ max (-(u p + y p)) 0 + W p
    have := age p
    have := le p
    grind
  obtain ⟨B, hB, le⟩ := eventually_half_le (w := w) pos z' q
  obtain ⟨O, near, le⟩ := eventually_bumps.1 le
  obtain ⟨χ', pl', one', sub⟩ := Half.exists_isPlateau hr z (den x rfl) near
  refine ⟨B, hB, ?_⟩
  filter_upwards [age, eventually_bumps.2 ⟨_, one', fun ψ s _ => s⟩] with ψ age s
  obtain ⟨C⟩ := cloud _ (mul_ne_zero ψ.level_ne_zero (mul_ne_zero χ.level_ne_zero χ'.level_ne_zero))
  have a := C.tiny_local (pl'.toIsLocal.mono (g := ψ) (by linarith) fun y e => (s e).trans_ne one_ne_zero) (dvd_mul_right ..)
  have b := (C.tiny_plateau pl ((dvd_mul_right ..).mul_left _)).sub (C.tiny_plateau pl' ((dvd_mul_left ..).mul_left _))
  have key {ψ χ χ' a b c life v W B : ℝ} (pW : 0 ≤ W) (age : W < ψ → |χ + v| ≤ W) (le : χ' ≤ B) (l : b * life ≤ life) (one : a ≠ 0 → c = 1)
      (lt : W + (|ψ - a * life| + |χ - b * life - (χ' - c * life)|) < ψ) : -v ≤ B + (W + (|ψ - a * life| + |χ - b * life - (χ' - c * life)|)) := by
    clear * - pW age le l one lt
    by_cases e : a = 0
    · subst e; grind
    · obtain rfl := one e; generalize a * life = x at *; generalize b * life = y at *; grind
  exact ⟨_, sW.add (h.small (a.abs.add b.abs)), fun p => key (pW p) (age p) (le χ' sub pl'.mem (S.chain p))
    (mul_le_of_le_one_left (C.duration_nonneg (real x) p) (pl.mem (C.label (real x) p)).2) (@s (C.label (real x) p))⟩

theorem IsAge.eventually {v τ} (h : IsAge c w x v) (units : HasUnits c) (hw : 0 < w) (dwell : Dwells c τ) (band : 0 ≤ τ) :
    ∀ᶠ w' in 𝓝[>] 0, ∀ φ : Test (Fin n) ℝ, (∀ y, 0 ≤ φ y) → φ 0 = 0 → 0 < φ x → ∃ B C : ℕ, ∀ᶠ ψ in bumps x, ∃ Z, Small c Z ∧
      halves c w ψ ≤ B • (halves c w' φ ⊓ earlyHalf c w' φ)⁺ + Z + (C • τ + v)⁺ := by
  filter_upwards [(narrow_cut units small_of_tiny hw).eventually_reparam_le_cutRadius_add units small_of_tiny, self_mem_nhdsWithin] with w' ⟨Y, pY, sY, later⟩ hw' φ pos z q
  obtain ⟨A, -, mass⟩ := exists_upto_le pos
  obtain ⟨C, Z, sZ, early⟩ := dwell w hw w' hw' φ pos
  obtain ⟨B, hB, ge⟩ := h.ge pos z q
  obtain ⟨W, sW, le⟩ := h.le
  refine ⟨⌈2 * B⌉₊, ⌈2 * B * |C|⌉₊, ?_⟩
  filter_upwards [ge, le] with ψ ⟨X, sX, ge⟩ le
  refine ⟨fun p => |W p| + 2 * (|X p| + B * (|A * Y p| + |Z p|)), sW.abs.add ((sX.abs.add (((sY.smul A).abs.add sZ.abs).smul B)).smul 2), fun p => ?_⟩
  have t : 0 ≤ τ p := band p
  have a : half (c p) w φ ≤ half (c p) w' φ + _ := mass (pY p) (later p)
  have b : half (c p) w φ ≤ earlyHalf c w' φ p + C * τ p + Z p := early p
  have le : half (c p) w ψ ≤ max (-v p) 0 + W p := le p
  change half (c p) w ψ ≤ ⌈2 * B⌉₊ • max (min (half (c p) w' φ) (earlyHalf c w' φ p)) 0 + _ + max (⌈2 * B * |C|⌉₊ • τ p + v p) 0
  have m : half (c p) w φ ≤ max (min (half (c p) w' φ) (earlyHalf c w' φ p)) 0 + |C| * τ p + (|A * Y p| + |Z p|) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self C) t
    have := mul_nonneg (abs_nonneg C) t
    generalize |C| * τ p = k at *; grind
  have o := le_max_right (min (half (c p) w' φ) (earlyHalf c w' φ p)) 0
  generalize max (min (half (c p) w' φ) (earlyHalf c w' φ p)) 0 = k at *
  grw [nsmul_eq_mul, nsmul_eq_mul, ← Nat.le_ceil, ← Nat.le_ceil]
  have := le_max_left (2 * B * |C| * τ p + v p) 0
  have := le_max_right (2 * B * |C| * τ p + v p) 0
  have := mul_le_mul_of_nonneg_left m hB.le
  have := mul_nonneg hB.le o
  have : 0 ≤ B * (|A * Y p| + |Z p|) := by positivity
  have := le_abs_self (X p)
  have := le_abs_self (W p)
  obtain l | l := le_or_gt (half (c p) w ψ) (X p)
  · linarith [abs_nonneg (X p), abs_nonneg (W p)]
  obtain e | e := max_choice (-v p) 0 <;> linarith [ge p l, abs_nonneg (X p)]

end FormsAsCovers.Boundary.Tower
