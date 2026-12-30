import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.VerticalDivisorMean
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.AxialHarmonicFunction

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Grand.Limit FormsAsCovers.Graph Set Filter Topology Fn Real
open scoped ContDiff

variable {d : ℕ} {P : Type} [Meets d P] [TopologicalSpace P] [DiscreteTopology P] {A : units P}

def Fn.clampUnitInterval (f : Fn A) : Fn A := f.pos - (f - 1).pos

theorem Fn.ramp_nonneg_le_one_spec (f : Fn A) (p : P) : 0 ≤ f.clampUnitInterval p ∧ f.clampUnitInterval p ≤ 1 ∧ (f.clampUnitInterval p ≠ 0 → 0 < f p) ∧ (1 ≤ f p → f.clampUnitInterval p = 1) := by
  simp only [clampUnitInterval, Fn.sub_apply, pos_apply, one_apply]; grind

variable (A) in
structure Region where
  (cut a b s : Fn A)
  cut_nonneg (p) : 0 ≤ cut p
  cut_le (p) : cut p ≤ 1
  pos {p} : cut p ≠ 0 → 0 < fib A p ∧ 0 < s p
  log : ∃ E, IsDivisor E ∧ ∀ p, cut p ≠ 0 → E p = -(fib A p * log (s p))

namespace Region

variable (R : Region A)

def above (δ : ℝ) : Set P := {p | R.cut p ≠ 0 ∧ δ ≤ R.s p}

structure Cutoff (κ : Fn A) : Prop where
  nonneg (p) : 0 ≤ κ p
  sub : ∃ δ > 0, ∀ p, κ p ≠ 0 → p ∈ R.above δ

def Flat (f : Fn A) : Prop := ∀ δ > 0, NullOn A (R.above δ) (kl f)

def Harmonic : Prop := ∀ f ∈ [R.a, R.b, R.a * R.b, 2 * (R.a * R.a) - R.s, 2 * (R.b * R.b) - R.s,
  R.a * (2 * (R.a * R.a) - 3 * R.s), R.b * (2 * (R.b * R.b) - 3 * R.s),
  8 * (R.a * (R.a * (R.a * R.a - 3 * R.s))) + 3 * (R.s * R.s)], R.Flat f

def consts (Ω : Graph.Cycle P) : Subalgebra ℝ (Fn A) := ⨅ κ : {κ // R.Cutoff κ}, constants κ.1 Ω

structure Vanishes (x : P → ℝ) : Prop where
  flat : ∀ ε > 0, ∃ f, R.Flat f ∧ ∀ p, R.cut p = 1 → |x p - f p| ≤ ε
  boundary : ∃ D, IsVertical (fib A) D ∧ ∀ p, R.cut p = 1 → |x p| * -(fib A p * Real.log (R.s p)) ≤ D p

def pt (p : P) : Axial := ((R.a p, R.b p), R.s p)

theorem exists_cutoff {δ : ℝ} (pδ : 0 < δ) : ∃ κ, R.Cutoff κ ∧ (∀ p, κ p ≤ 1) ∧ ∀ p, R.cut p = 1 → δ ≤ R.s p → κ p = 1 := by
  have h := ((2 / δ) • R.s - 1).ramp_nonneg_le_one_spec
  generalize ((2 / δ) • R.s - 1).clampUnitInterval = r at h
  simp only [Fn.sub_apply, Fn.smul_apply, one_apply, sub_pos, le_sub_iff_add_le, div_mul_eq_mul_div, lt_div_iff₀ pδ, le_div_iff₀ pδ] at h
  exact ⟨R.cut * r, ⟨fun p => mul_nonneg (R.cut_nonneg p) (h p).1, _, half_pos pδ, fun p ne =>
    ⟨left_ne_zero_of_mul ne, by linarith [(h p).2.2.1 (right_ne_zero_of_mul ne)]⟩⟩,
    fun p => (mul_le_of_le_one_left (h p).1 (R.cut_le p)).trans (h p).2.1, fun p e l => by simp [e, (h p).2.2.2 (by linarith)]⟩

variable {R} {Ω : Graph.Cycle P} {κ f k : Fn A}

omit [DiscreteTopology P] in
theorem Flat.lap (h : R.Flat f) (c : R.Cutoff κ) (Ω) : lap κ Ω f = 0 := DFunLike.ext _ _ fun u =>
  have ⟨δ, p, sub⟩ := c.sub
  (meet_comm ..).trans ((h δ p).meet (u := κ * u) Ω fun p ne => sub p (left_ne_zero_of_mul ne))

theorem Harmonic.exists_lap (h : R.Harmonic) (cut : R.Cutoff κ) (c : ℝ × ℝ) {F G : ℝ → ℝ} (sF : ContDiff ℝ ∞ F) (sG : ContDiff ℝ ∞ G) :
    ∃ φ ψ : Fn A, (∀ p, φ p = F (sqDist c (R.pt p)) * G (R.s p)) ∧ (∀ p, ψ p = axialLaplacian F G (sqDist c (R.pt p)) (R.s p)) ∧
      lap κ Ω φ = ψ • lap κ Ω R.s := by
  replace h (f m) := (h f m).lap cut Ω
  simp only [List.forall_mem_cons] at h
  obtain ⟨ha, hb, ab, aa, bb, as, bs, ss, -⟩ := h
  have num (k : ℕ) [k.AtLeastTwo] (f : Fn A) : grad κ Ω f ofNat(k) = 0 := grad_C' κ Ω f ofNat(k)
  simp only [map_sub, map_add, lap_ofNat_mul] at aa bb ss
  simp only [lap_mul κ Ω R.a, lap_mul κ Ω R.b, lap_mul κ Ω R.s, map_sub, lap_ofNat_mul, ha, hb, grad_sub', grad_mul', num,
    smul_zero, zero_add, add_zero] at ab aa bb as bs ss
  replace as : grad κ Ω R.a R.s = 0 := Dist.cancel 3 (by linear_combination (norm := module) (3 * R.a) • aa - as)
  replace bs : grad κ Ω R.b R.s = 0 := Dist.cancel 3 (by linear_combination (norm := module) (3 * R.b) • bb - bs)
  rw [as] at ss
  replace ss : grad κ Ω R.s R.s = (2 * R.s) • lap κ Ω R.s :=
    Dist.cancel 3 (by linear_combination (norm := module) ss - (24 * R.a ^ 2 - 12 * R.s) • aa)
  obtain ⟨t, ht⟩ : ∃ t : Fn A, t = (R.a - C c.1) * (R.a - C c.1) + (R.b - C c.2) * (R.b - C c.2) + R.s := ⟨_, rfl⟩
  have et (p : P) : t p = sqDist c (R.pt p) := by simp [ht, sqDist, pt, sq]
  have ba := (grad_comm ..).trans ab
  have sa := (grad_comm ..).trans as
  have sb := (grad_comm ..).trans bs
  obtain ⟨t₁, t₂, t₃⟩ : lap κ Ω t = (2 : Fn A) • lap κ Ω R.s ∧ grad κ Ω t t = (2 * t) • lap κ Ω R.s ∧
      grad κ Ω R.s t = (2 * R.s) • lap κ Ω R.s := by
    simp only [ht, map_add, map_sub, lap_mul, lap_C, grad_add, grad_add', grad_mul, grad_mul', grad_sub, grad_sub', grad_C, grad_C',
      ha, hb, ab, ba, as, sa, bs, sb, ss]
    exact ⟨by linear_combination (norm := skip) (C 2⁻¹ : Fn A) • (aa + bb)
              match_scalars <;> (ext; simp <;> norm_num),
      by linear_combination (norm := module) (2 * (R.a - C c.1) ^ 2) • aa + (2 * (R.b - C c.2) ^ 2) • bb, by module⟩
  have parts (f : Fn A) {F : ℝ → ℝ} (s : ContDiff ℝ ∞ F) : ∃ a b c : Fn A, (∀ p, a p = F (f p)) ∧ (∀ p, b p = deriv F (f p)) ∧
      ∀ p, c p = deriv (deriv F) (f p) :=
    ⟨f.comp s, f.comp (smooth_deriv s), f.comp (smooth_deriv (smooth_deriv s)), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨F₀, F₁, F₂, f₀, f₁, f₂⟩ := parts t sF
  obtain ⟨G₀, G₁, G₂, g₀, g₁, g₂⟩ := parts R.s sG
  obtain ⟨x₁, x₂⟩ := lap_comp κ Ω t G₀ sF f₀ f₁ f₂
  obtain ⟨y₁, y₂⟩ := lap_comp κ Ω R.s t sG g₀ g₁ g₂
  refine ⟨F₀ * G₀, (t * F₂ + 2 * F₁) * G₀ + 2 * R.s * F₁ * G₁ + F₀ * (R.s * G₂ + G₁), by simp [f₀, g₀, et],
    by simp [f₀, f₁, f₂, g₀, g₁, g₂, et, axialLaplacian], Dist.cancel 2 ?_⟩
  rw [t₁, t₂] at x₂
  rw [ss] at y₂
  rw [lap_mul, x₁, grad_comm, y₁, t₃]
  linear_combination (norm := module) G₀ • x₂ + F₀ • y₂

theorem Harmonic.meet_nonneg (h : R.Harmonic) (nef : ∀ δ > 0, NefOn A (R.above δ) Ω) (c : R.Cutoff κ) : 0 ≤ meet Ω κ R.s := by
  obtain ⟨δ, p, sub⟩ := c.sub
  have a := (nef δ p).symbol R.a c.nonneg sub
  have b := (h (2 * (R.a * R.a) - R.s) (by simp) δ p).meet Ω sub
  rw [meet_comm _ R.a, (h R.a (by simp) δ p).meet (u := R.a * κ) Ω fun p ne => sub p (right_ne_zero_of_mul ne), meet_comm, sq] at a
  rw [two_mul, map_sub, map_add] at b
  linarith

variable (R Ω) in
structure IsVolume (μ : (P → ℝ) →ₗ[ℝ] ℝ) : Prop where
  eq {u : Fn A} {δ : ℝ} : 0 < δ → (∀ p, u p ≠ 0 → R.cut p = 1 ∧ δ ≤ R.s p) → μ u = meet Ω u R.s
  nonneg {f : P → ℝ} {B : ℝ} : (∀ p, R.cut p = 1 → 0 ≤ f p ∧ f p ≤ B) → 0 ≤ μ f
  bounded : ∃ K, ∀ {f : P → ℝ} {B : ℝ}, 0 ≤ B → (∀ p, R.cut p = 1 → |f p| ≤ B) → |μ f| ≤ B * K
  small {D} : IsVertical (fib A) D → ∃ K, ∀ {f : P → ℝ} {B η δ : ℝ}, 0 ≤ B → 0 ≤ η → 0 < δ →
    (∀ p, R.cut p = 1 → |f p| ≤ B ∧ (f p ≠ 0 → R.s p ≤ δ ∧ fib A p * |f p| ≤ η * D p)) → |μ f| ≤ K * (η * δ)

theorem isVertical_fib : IsVertical (fib A) (fib A) :=
  ⟨convex_fib A, fib_nonneg A, (convex_fib A).isDivisor, fib_nonneg A, fun x => by
    have := kl_mul_one (1 : Fn A)
    simp only [kl_apply, one_apply, mul_one] at this
    rw [show cl (fib A) * cl (fib A) = 0 from this]; simp⟩

theorem Harmonic.exists_volume (h : R.Harmonic) (nef : ∀ δ > 0, NefOn A (R.above δ) Ω) : ∃ μ, R.IsVolume Ω μ := by
  let Le (f : P → ℝ) (c : ℝ) := ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ u : Fn A, (∃ δ > 0, ∀ p, u p ≠ 0 → p ∈ R.above δ) ∧
    (∀ p, (if R.cut p = 1 ∧ δ ≤ R.s p then f p else 0) ≤ u p) ∧ meet Ω R.s u ≤ c
  obtain ⟨μ, H⟩ := exists_below Le (.of_forall fun _ => ⟨0, ⟨1, by simp⟩, by simp⟩)
    (fun a b => (Eventually.and a b).mono fun _ ⟨⟨u, ⟨δ, p, s⟩, l, m⟩, v, ⟨δ', p', s'⟩, l', m'⟩ => ⟨u + v, ⟨_, lt_min p p', fun p ne => by
      have := s p; have := s' p; simp only [above, mem_ofPred_eq, Fn.add_apply] at *; grind⟩,
      fun p => by have := l p; have := l' p; simp only [Fn.add_apply, Pi.add_apply]; grind, by rw [map_add]; gcongr⟩)
    (fun {f a t} pt k => Eventually.mono k fun _ ⟨u, ⟨δ, p, s⟩, l, m⟩ => ⟨t • u, ⟨δ, p, fun p ne => s p (right_ne_zero_of_mul ne)⟩,
      fun p => by simpa using mul_le_mul_of_nonneg_left (l p) pt.le, by simpa [pt]⟩)
    fun k => have ⟨_, u, s, l, m⟩ := Eventually.exists k
      (h.meet_nonneg nef ⟨by simpa using l, s⟩).trans (meet_comm Ω u _ ▸ m)
  have key {D} (v : IsVertical (fib A) D) : ∃ K, ∀ {f : P → ℝ} {B η δ : ℝ}, 0 ≤ B → 0 ≤ η → 0 < δ →
      (∀ p, R.cut p = 1 → |f p| ≤ B ∧ (f p ≠ 0 → R.s p ≤ δ ∧ fib A p * |f p| ≤ η * D p)) → Le f (K * (η * δ)) := by
    obtain ⟨E, dE, hE⟩ := R.log
    obtain ⟨K, wall⟩ := exists_wall_le v dE Ω
    refine ⟨2 * K, fun {f B η δ} pB pη pδ l => eventually_mem_nhdsWithin.mono fun δ' pδ' => ?_⟩
    obtain ⟨κ, ⟨κ₀, δ'', p'', sub⟩, κ₁, κ₂⟩ := R.exists_cutoff pδ'
    obtain ⟨g, hg⟩ := exists_fn_eq_clip_div_fib (A := A) (v.divisor.const_mul η) pB
    have hr := (2 - δ⁻¹ • R.s).ramp_nonneg_le_one_spec
    generalize (2 - δ⁻¹ • R.s).clampUnitInterval = r at hr
    simp only [Fn.sub_apply, Fn.smul_apply, ofNat_apply, sub_pos, le_sub_comm (a := (1 : ℝ)), inv_mul_lt_iff₀ pδ, inv_mul_le_iff₀ pδ] at hr
    have nn (p : P) := mul_nonneg pη (v.nonneg p)
    have nn' (p : P) := le_min (div_nonneg (nn p) (fib_nonneg A p)) pB
    replace hg (p : P) := (hg p).trans (max_eq_right ((neg_nonpos.2 pB).trans (nn' p)))
    have g₀ (p : P) : 0 ≤ g p := hg p ▸ nn' p
    have u₀ (p : P) : 0 ≤ (κ * (r * g)) p := mul_nonneg (κ₀ p) (mul_nonneg (hr p).1 (g₀ p))
    refine ⟨κ * (r * g), ⟨δ'', p'', fun p ne => sub p (left_ne_zero_of_mul ne)⟩, fun p => ?_, ?_⟩
    · split_ifs with m
      swap; exact u₀ p
      obtain e | ne := eq_or_ne (f p) 0
      · exact e ▸ u₀ p
      obtain ⟨l₁, l₂⟩ := (l p m.1).2 ne
      rw [mul_apply, mul_apply, κ₂ p m.1 m.2, (hr p).2.2.2 (by linarith), one_mul, one_mul, hg]
      exact le_of_abs_le (le_min ((le_div_iff₀' (R.pos (by simp [m.1])).1).2 l₂) (l p m.1).1)
    rw [meet_comm]
    refine (le_of_abs_le (wall pη (mul_pos pδ two_pos) (fun p => ⟨u₀ p, ?_⟩) fun p ne => ?_)).trans_eq (by ring)
    · obtain e | k := (fib_nonneg A p).eq_or_lt
      · simpa [← e] using nn p
      rw [← le_div_iff₀' k]
      exact (mul_le_of_le_one_left (mul_nonneg (hr p).1 (g₀ p)) (κ₁ p)).trans
        ((mul_le_of_le_one_left (g₀ p) (hr p).2.1).trans ((hg p).trans_le (min_le_left ..)))
    · have m := (sub p (left_ne_zero_of_mul ne)).1
      exact ⟨(R.pos m).2, ((hr p).2.2.1 fun e => ne (by simp [e])).le, hE p m⟩
  have two {f c} (a : Le f c) (b : Le (-f) c) : |μ f| ≤ c := abs_le'.2 ⟨H a b, by simpa using H b (by simpa using a)⟩
  obtain ⟨K, bd⟩ : ∃ K, ∀ {f : P → ℝ} {B : ℝ}, 0 ≤ B → (∀ p, R.cut p = 1 → |f p| ≤ B) → Le f (B * K) := by
    obtain ⟨K, k⟩ := key isVertical_fib
    refine ⟨K * (‖R.s‖ + 1), fun {f B} pB l => mul_left_comm B .. ▸ k pB pB (by positivity) fun p m => ⟨l p m, fun _ => ⟨?_, ?_⟩⟩⟩
    · linarith [le_of_abs_le (R.s.abs_le p)]
    · nlinarith [l p m, fib_nonneg A p]
  refine ⟨μ, fun {u δ} pδ sub => ?_, fun {f B} l => ?_, ⟨K, fun p l => two (bd p l) (bd p (by simpa))⟩,
    fun v => (key v).imp fun _ k _ _ _ _ a b c l => two (k a b c l) (k a b c (by simpa using l))⟩
  · have self (u : Fn A) (sub : ∀ p, u p ≠ 0 → R.cut p = 1 ∧ δ ≤ R.s p) : Le u (meet Ω R.s u) := by
      filter_upwards [Ioo_mem_nhdsGT pδ] with δ' m
      exact ⟨u, ⟨δ, pδ, fun p ne => ⟨by simp [sub p ne], (sub p ne).2⟩⟩, fun p => by have := sub p; have := m.2; grind, le_rfl⟩
    have a := self u sub
    have b : Le (-⇑u) _ := self (-u) (by simpa)
    rw [meet_comm]
    exact (H a b).antisymm (by simpa using H b (by simpa using a))
  · simpa using H (f := -f) (a := 0) (.of_forall fun _ => ⟨0, ⟨1, by simp⟩, fun p => by have := l p; simp; grind, by simp⟩)
      (bd (abs_nonneg B) fun p m => by simpa using abs_le_abs_of_nonneg (l p m).1 (l p m).2)

variable {μ : (P → ℝ) →ₗ[ℝ] ℝ} {x : P → ℝ} {O : Set (ℝ × ℝ)} {ρ : ℝ}

omit [DiscreteTopology P] in
theorem Vanishes.bounded (v : R.Vanishes x) (k : Fn A) : ∃ B ≥ 0, ∀ p, R.cut p = 1 → |x p * k p| ≤ B := by
  obtain ⟨f, -, l⟩ := v.flat 1 one_pos
  refine ⟨(1 + ‖f‖) * ‖k‖, by positivity, fun p m => ?_⟩
  grw [abs_mul, k.abs_le p]; gcongr; linarith [abs_sub_abs_le_abs_sub (x p) (f p), l p m, f.abs_le p]

theorem IsVolume.axis (vol : R.IsVolume Ω μ) (h : R.Harmonic) (v : R.Vanishes x) (hk : k ∈ R.consts Ω) (hO : IsOpen O)
    (inside : ∀ c ∈ O, ∀ p, k p ≠ 0 → sqDist c (R.pt p) ≤ ρ → R.cut p = 1) :
    AxisHarmonic (μ ∘ₗ LinearMap.mulLeft ℝ (x * ⇑k) ∘ₗ LinearMap.funLeft ℝ ℝ R.pt)
      (Icc ((-‖R.a‖, -‖R.b‖), 0) ((‖R.a‖, ‖R.b‖), ‖R.s‖)) O ρ := by
  have mem (p : P) (m : R.cut p = 1) : R.pt p ∈ Icc ((-‖R.a‖, -‖R.b‖), 0) ((‖R.a‖, ‖R.b‖), ‖R.s‖) :=
    have l (f : Fn A) := _root_.abs_le.1 (f.abs_le p)
    ⟨⟨⟨(l _).1, (l _).1⟩, (R.pos (by simp [m])).2.le⟩, ⟨(l _).2, (l _).2⟩, (l _).2⟩
  obtain ⟨B, pB, bd⟩ := v.bounded k
  obtain ⟨K, hK⟩ := vol.bounded
  have bd' (p : P) (m : R.cut p = 1) {a : ℝ} (l : |a| ≤ 1) : |x p * k p * a| ≤ B := by grw [abs_mul, l, bd p m, mul_one]
  refine ⟨isCompact_Icc, hO, fun _ m => m.1.2, ⟨B * K, fun φ l => hK pB fun p m => bd' p m (l _ (mem p m))⟩, fun ε pε => ?_, ?_⟩
  · obtain ⟨D, vD, le⟩ := v.boundary
    obtain ⟨K, small⟩ := vol.small vD
    filter_upwards [Ioo_mem_nhdsGT one_pos, ((tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).const_div_atTop
      (K * ‖k‖)).eventually_le_const pε] with δ ⟨pδ, o⟩ lim φ l
    have pl := neg_pos.2 (log_neg pδ o)
    refine (small (η := ‖k‖ / -Real.log δ) pB (by positivity) pδ fun p m => ⟨bd' p m (l _ (mem p m)).1, fun ne => ?_⟩).trans ?_
    swap
    · grw [← lim]; exact le_of_eq (by simp only [Function.comp_apply]; ring)
    have near : R.s p ≤ δ := le_of_not_ge (mt (l _ (mem p m)).2 (right_ne_zero_of_mul ne))
    obtain ⟨p₁, p₂⟩ := R.pos (p := p) (by simp [m])
    refine ⟨near, show fib A p * |x p * k p * φ (R.pt p)| ≤ _ from ?_⟩
    grw [abs_mul, abs_mul, (l _ (mem p m)).1, k.abs_le p, ← le p m, near]
    exact le_of_eq (by field_simp [(log_neg pδ o).ne])
  rintro c m F G rF sG ⟨δ, pδ, zG⟩
  obtain ⟨κ, cκ, -, one⟩ := R.exists_cutoff pδ
  obtain ⟨φ, ψ, hφ, hψ, e⟩ := h.exists_lap (Ω := Ω) cκ c rF.1 sG
  have supp (p : P) (ne : k p ≠ 0) : R.cut p = 1 ∧ δ ≤ R.s p ∨ φ p = 0 ∧ ψ p = 0 := by
    have z {F : ℝ → ℝ} {U : Set ℝ} (o : IsOpen U) (z : EqOn F (fun _ => 0) U) {t} (m : t ∈ U) : F t = 0 ∧ deriv F t = 0 ∧ deriv (deriv F) t = 0 := by
      simp [z m, z.deriv o m, (z.deriv o).deriv o m]
    obtain l | l := lt_or_ge ρ (sqDist c (R.pt p))
    · simp [hφ, hψ, axialLaplacian, z isOpen_Ioi (fun t l => rF.2 t (le_of_lt l)) l]
    obtain l' | l' := lt_or_ge (R.s p) δ
    · simp [hφ, hψ, axialLaplacian, z isOpen_Iio (fun t l => zG t (le_of_lt l)) l']
    exact .inl ⟨inside c m p ne l, l'⟩
  have sφ (p : P) (ne : k p * φ p ≠ 0) := (supp p (left_ne_zero_of_mul ne)).resolve_right fun e => ne (by simp [e])
  have sψ (p : P) (ne : k p * ψ p ≠ 0) := (supp p (left_ne_zero_of_mul ne)).resolve_right fun e => ne (by simp [e])
  refine abs_nonpos_iff.1 (le_zero_of_small (C := ‖k * ψ‖ * K) fun ε pε _ => ?_)
  obtain ⟨f, flat, near⟩ := v.flat ε pε
  have zero : μ ⇑(k * ψ * f) = 0 := by
    have := DFunLike.congr_fun (Algebra.mem_iInf.1 hk ⟨κ, cκ⟩ φ) f
    rw [e, smul_smul, Dist.smul_apply, lap_apply, lap_apply,
      meet_congr Ω (g := f) fun p ne => by simp [one p (sφ p ne).1 (sφ p ne).2],
      (flat δ pδ).meet (u := k * φ) Ω fun p ne => ⟨by simp [sφ p ne], (sφ p ne).2⟩] at this
    rw [vol.eq (u := k * ψ * f) pδ fun p ne => sψ p (left_ne_zero_of_mul ne), meet_comm, this]
    congr 1; ext p
    obtain e | ne := eq_or_ne (k p * ψ p) 0
    · simp only [mul_apply, e, zero_mul, mul_zero]
    · simp [one p (sψ p ne).1 (sψ p ne).2]
  have := hK (f := fun p => (x p - f p) * (k * ψ) p) (B := ε * ‖k * ψ‖) (by positivity) fun p m => by
    grw [abs_mul, near p m, Fn.abs_le]
  rw [mul_assoc, ← add_zero (μ _), ← zero, ← map_add] at this
  refine le_of_eq_of_le (congrArg (|μ ·|) (funext fun p => ?_)) this
  simp [hψ, pt]; ring

theorem Harmonic.meet_eq_zero (h : R.Harmonic) (nef : ∀ δ > 0, NefOn A (R.above δ) Ω) {ι : Type} [Fintype ι] {x : ι → P → ℝ}
    (v : ∀ i, R.Vanishes (x i)) {q : ι → Fn A} (hq : ∀ i, q i ∈ Algebra.adjoin ℝ ({R.a, R.b, R.s} ∪ R.consts Ω : Set (Fn A)))
    (hk : k ∈ R.consts Ω) (hO : IsOpen O) (pρ : 0 < ρ) (inside : ∀ c ∈ O, ∀ p, k p ≠ 0 → sqDist c (R.pt p) ≤ ρ → R.cut p = 1)
    {c} (m : c ∈ O) {F} (r : Radial ρ F) {u : Fn A} (cu : R.Cutoff u) (sub : ∀ p, u p ≠ 0 → R.cut p = 1)
    (le : ∀ p, R.cut p = 1 → u p ≤ k p * F (sqDist c (R.pt p)) * ∑ i, q i p * x i p) : meet Ω u R.s = 0 := by
  obtain ⟨μ, vol⟩ := h.exists_volume nef
  have zero (i : ι) {q} (hq : q ∈ Algebra.adjoin ℝ ({R.a, R.b, R.s} ∪ R.consts Ω : Set (Fn A))) :
      μ (fun p => x i p * (q p * k p * F (sqDist c (R.pt p)))) = 0 := by
    let Z (e : Fn A) := ∀ k' ∈ R.consts Ω, ∀ Q ∈ Algebra.adjoin ℝ ({(·.1.1), (·.1.2), (·.2)} : Set (Axial → ℝ)),
      μ (⇑e * fun p => x i p * (k' p * k p) * (Q (R.pt p) * F (sqDist c (R.pt p)))) = 0
    suffices ∀ e, Z e → Z (q * e) from Eq.trans (congrArg μ (funext fun p => by simp; ring)) (this 1 (fun k' m' Q hQ =>
      Eq.trans (congrArg μ (one_mul _)) ((vol.axis h (v i) (mul_mem m' hk) hO fun c m p ne =>
        inside c m p (right_ne_zero_of_mul ne)).eq_zero pρ hQ m r)) 1 (one_mem _) 1 (one_mem _))
    induction hq using Algebra.adjoin_induction with
    | algebraMap a => exact fun e z k' m Q hQ => .trans (congrArg μ (funext fun p => by simp; ring)) (z _ (Subalgebra.smul_mem _ m a) Q hQ)
    | add _ _ _ _ a b =>
      intro e z k' m Q hQ
      have := congrArg₂ (· + ·) (a e z k' m Q hQ) (b e z k' m Q hQ)
      simp only [← map_add, ← add_mul, add_zero] at this
      rwa [add_mul]
    | mul _ _ _ _ a b => exact fun e z => by simpa only [mul_assoc] using a _ (b e z)
    | mem q hq =>
      intro e z k' m Q hQ
      have by_ (G : Axial → ℝ) (mem) := z k' m (G * Q) (mul_mem (Algebra.subset_adjoin mem) hQ)
      obtain (rfl | rfl | rfl) | hq := hq
      · exact .trans (congrArg μ (funext fun p => by simp [pt]; ring)) (by_ (·.1.1) (by simp))
      · exact .trans (congrArg μ (funext fun p => by simp [pt]; ring)) (by_ (·.1.2) (by simp))
      · exact .trans (congrArg μ (funext fun p => by simp [pt]; ring)) (by_ (·.2) (by simp))
      · exact .trans (congrArg μ (funext fun p => by simp; ring)) (z _ (mul_mem (show q ∈ R.consts Ω from hq) m) Q hQ)
  obtain ⟨δ, pδ, above⟩ := cu.sub
  let g := ((R.a - C c.1) ^ 2 + (R.b - C c.2) ^ 2 + R.s).comp r.1
  choose B _ bd using fun i => (v i).bounded (q i * k * g)
  have := vol.nonneg (f := (∑ i, fun p => x i p * (q i p * k p * F (sqDist c (R.pt p)))) - ⇑u) (B := ∑ i, B i) fun p m => by
    rw [Pi.sub_apply, Finset.sum_apply]
    exact ⟨sub_nonneg.2 ((le p m).trans_eq (by rw [Finset.mul_sum]; congr! 1; ring)),
      (sub_le_self _ (cu.nonneg p)).trans (Finset.sum_le_sum fun i _ => le_of_abs_le (bd i p m))⟩
  rw [map_sub, map_sum, vol.eq pδ fun p ne => ⟨sub p ne, (above p ne).2⟩] at this
  exact le_antisymm (by simpa [zero _ (hq _)] using this) (h.meet_nonneg nef cu)

end Region

end FormsAsCovers.Infinity.Patch
