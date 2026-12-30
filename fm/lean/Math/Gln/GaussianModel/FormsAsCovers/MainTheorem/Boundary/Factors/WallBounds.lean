import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.DivisorScales
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.WallDomination

namespace FormsAsCovers.Summit.Joint
open Filter Set Fibres Layers
open Real (exp exp_pos)
open _root_.FormsAsCovers.Summit.Boundary (Scale scales)
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d r : ℕ} {X : Summit.Model P d} {f V W D : P → ℝ} {s : Fin r → P → ℝ} {i j : Fin r} {K K' L x y c θ : ℝ} {l : List (P → ℝ)} {σ : ℕ → ℝ}

variable (X f s i) in
def broad : Filter (ℕ × (P → ℝ)) where
  sets := {S | ∃ K, ∀ᶠ L : ℕ in atTop, ∃ W, IsBroad X f s i K L W ∧ ∀ V, IsConvex (V - W) → (L, V) ∈ S}
  univ_sets := ⟨0, .of_forall fun _ => ⟨0, .zero, fun _ _ => trivial⟩⟩
  sets_of_superset := fun ⟨K, h⟩ sub => ⟨K, h.mono fun _ => .imp fun _ => .imp_right fun k V c => sub (k V c)⟩
  inter_sets := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, (h.and k).mono fun _ ⟨⟨_, a, x⟩, _, b, y⟩ => ⟨_, a.add b, fun V c =>
    ⟨x V ((c.add b.isConvex).congr fun _ => by dsimp; ring), y V ((c.add a.isConvex).congr fun _ => by dsimp; ring)⟩⟩⟩

theorem exists_broad {p : ℕ × (P → ℝ) → Prop} (h : ∀ᶠ x in broad X f s i, p x) :
    ∃ (W : ℝ → P → ℝ) (K : ℝ), ∀ᶠ L : ℕ in atTop, IsBroad X f s i K L (W L) ∧ p (L, W L) := by
  obtain ⟨K, h⟩ := h
  obtain ⟨W, h⟩ := skolem.1 h
  exact ⟨(W ⌊·⌋₊), K, h.mono fun L k => by simp only [Nat.floor_natCast]; exact ⟨k.1, k.2 _ (IsConvex.zero.congr (by simp))⟩⟩

omit [Divisors P] in
theorem smul_posPart (p : 0 ≤ c) (u : P → ℝ) : (c • u)⁺ = c • u⁺ := funext fun q => by simp [posPart, mul_max_of_nonneg _ _ p]

variable (G : X.IsGrid f s)
include G

theorem le_narrow (K0 : 0 ≤ K) (a : x ≤ exp (-(L / 2))) (b : y ≤ 1) : K • (x • f + y • s i) ≤ K • (exp (-(L / 2)) • f + s i + exp (-(L / 9)) • ∑ j, s j) :=
  smul_le_smul_of_nonneg_left (le_add_of_le_of_nonneg (add_le_add (smul_le_smul_of_nonneg_right a G.first.1) (smul_le_of_le_one_left (G.segment i).1 b))
    (smul_nonneg (exp_pos _).le (Finset.sum_nonneg fun j _ => (G.segment j).1))) K0

theorem isBroad_wall (h : X.IsWall (K • (x • f + y • s i)) (c • s j) W) (K0 : 0 ≤ K) (a : x ≤ exp (-(L / 2))) (b : y ≤ 1) (m : c ∈ Icc 0 (K * sides i L j)) :
    IsBroad X f s i K L W := by
  refine ⟨Pi.single j c, fun k => ?_, ?_⟩
  · by_cases e : k = j
    exacts [by rwa [e, Pi.single_eq_same], by rw [Pi.single_eq_of_ne e]; exact ⟨le_rfl, mul_nonneg K0 (sides_pos ..).le⟩]
  rw [show ∑ k, (Pi.single j c : Fin r → ℝ) k • s k = c • s j by simp [Pi.single_apply]]
  exact h.mono (le_narrow G K0 a b)

omit G in
theorem isBroad_raise (K0 : 0 ≤ K') (c : IsConvex V) (le : W ≤ V) (p : X.Pseudo (K' • (exp (-(L / 2)) • f + s i + exp (-(L / 9)) • ∑ j, s j) - (V - W))) :
    IsBroad X f s i K L W → IsBroad X f s i (K + K') L V := fun ⟨a, m, h⟩ =>
  ⟨a, fun j => ⟨(m j).1, (m j).2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right K0) (sides_pos ..).le)⟩, c, h.nonneg.trans le,
    (h.le.add p).mono (le_of_eq (by module)), ((h.ge.add p).add (.of_nonneg (smul_nonneg (zero_le_two (α := ℝ)) (sub_nonneg.2 le)))).mono (le_of_eq (by module))⟩

theorem isBroad_line (ne : j ≠ i) : IsBroad X f s i 1 L (s j) := isBroad_wall G (x := 0) (y := 0) (c := 1) (j := j)
  ⟨(G.segment j).convex, (G.segment j).1, .of_nonneg (by simp), .of_nonneg (by simp)⟩ zero_le_one (exp_pos _).le zero_le_one (by simp [sides, ne])

theorem isBroad_ends (h : ∀ υ ∈ l, ∃ j ≠ i, s j = υ ⊔ 0) : IsBroad X f s i l.length L (ends l) := by
  induction l with
  | nil => rw [List.length_nil, Nat.cast_zero]; exact .zero
  | cons υ l old =>
    obtain ⟨⟨j, ne, e⟩, h⟩ := List.forall_mem_cons.1 h
    rw [List.length_cons, Nat.cast_succ, add_comm]
    exact (e ▸ isBroad_line G ne).add (old h)

theorem low_of_broad (L0 : 0 ≤ L) (h : IsBroad X f s i K L W) : W ∈ X.lows (f + ∑ j, s j) := by
  refine ⟨h.isConvex, h.nonneg, 2 * |K| * (1 + exp (L / 9)), by positivity, ((h.mono G (le_abs_self K)).pseudo G (abs_nonneg K) L0).mono (sub_le_sub_right ?_ _)⟩
  rw [mul_smul _ (1 + _), add_smul, one_smul]
  gcongr
  exact le_add_of_nonneg_of_le G.first.1 (Finset.single_le_sum (fun j _ => (G.segment j).1) (Finset.mem_univ i))

theorem isLow_of_isDominatedByWall (x0 : 0 ≤ x) (D0 : 0 ≤ D) : IsRim X f (s i) K x D → X.IsLow (f + ∑ j, s j) D := by
  rintro ⟨A, dom, le, p, c, m, wall⟩
  have K0 := m.1.trans m.2
  rw [← inv_smul_smul₀ (exp_pos (-x)).ne' D]
  exact .smul _ ⟨A, ⟨wall.convex, wall.nonneg, K, K0, p.mono (sub_le_sub_right (smul_le_smul_of_nonneg_left (add_le_add
    (smul_le_of_le_one_left G.first.1 (Real.exp_le_one_iff.2 (by linarith))) (Finset.single_le_sum (fun j _ => (G.segment j).1) (Finset.mem_univ i))) K0) _)⟩,
    A, ⟨dom.1, dom.2⟩, fun p => ⟨(abs_of_nonneg (wall.nonneg p)).le, (abs_of_nonneg (mul_nonneg (exp_pos _).le (D0 p))).trans_le (le p)⟩⟩

theorem broad_line (ne : j ≠ i) : ∀ᶠ x in broad X f s i, IsConvex (x.2 - s j) := ⟨1, .of_forall fun _ => ⟨_, isBroad_line G ne, fun _ => id⟩⟩

theorem broad_scales {p : ℕ → Scale X → Prop} (h : ∀ᶠ L in atTop, ∀ᶠ S in scales X (f + ∑ j, s j), p L S) : ∀ᶠ x in broad X f s i, ∃ base : AddSubgroup (P → ℝ),
    (∀ u ∈ base, u⁺ ∈ base) ∧ (∀ u ∈ base, ∃ t > (0 : ℝ), (convex P).Dominates (t • x.2) u) ∧ ∀ᶠ H in polars P, ∀ S : Scale X, S.H = H → S.base = base → p x.1 S := by
  refine ⟨0 + 1, h.mono fun L h => ?_⟩
  obtain ⟨base, pos, B, ⟨cB, B0, c, c0, low⟩, sub, all⟩ := Summit.Boundary.exists_scales G.nonneg h
  obtain ⟨t, t0, small⟩ := exists_pos_mul_lt (exp_pos (-(L / 2))) c
  refine ⟨t • B, isBroad_raise zero_le_one (Divisors.smul_mem t0.le cB) (smul_nonneg t0.le B0) ((low.smul t0.le).mono ?_) .zero, fun V more => ⟨base, pos, fun u m => ?_, all⟩⟩
  · rw [smul_sub, smul_smul, mul_comm, sub_zero, one_smul, smul_add]
    exact sub_le_sub_right (add_le_add (le_add_of_le_of_nonneg (smul_le_smul_of_nonneg_right small.le G.first.1) (G.segment i).1) (smul_le_smul_of_nonneg_right
      (small.le.trans (Real.exp_le_exp.2 (by linarith [L.cast_nonneg (α := ℝ)]))) (Finset.sum_nonneg fun j _ => (G.segment j).1))) _
  obtain ⟨x, x0, dom⟩ := sub u m
  exact ⟨x / t, by positivity, dom.mono ((more.const_mul (div_pos x0 t0).le).congr fun _ => by dsimp; field_simp)⟩

variable (late : ∀ᶠ L : ℕ in atTop, 17 / 10 * L ≤ σ L)
include late

theorem broad_wall {Z : ℝ → P → ℝ} (ne : j ≠ i) (h : ∀ x, ∃ t ∈ Icc 0 K, X.IsWall (K • (exp (-x) • f + s i)) (t • s j) (exp (-x) • Z x)) :
    ∀ᶠ x in broad X f s i, IsConvex (exp (σ x.1) • x.2 - Z (σ x.1)) := ⟨K, late.mono fun L late =>
  let ⟨t, m, wall⟩ := h (σ L)
  ⟨_, isBroad_wall G ((one_smul ℝ (s i)).symm ▸ wall) (m.1.trans m.2) (Real.exp_le_exp.2 (by linarith [L.cast_nonneg (α := ℝ)])) le_rfl (by simpa [sides, ne] using m),
    fun V more => (more.const_mul (exp_pos (σ L)).le).congr fun _ => by dsimp; rw [Real.exp_neg]; field_simp⟩⟩

variable {D : ℕ → P → ℝ} (rims : ∀ᶠ L in atTop, 0 ≤ D L ∧ IsRim X f (s i) K (σ L) (D L)) (θ0 : 0 < θ)
include rims θ0

theorem eventually_dominates_large_multiple : ∀ᶠ x in broad X f s i, (convex P).Dominates (θ • exp (σ x.1) • x.2) ((⌈exp (x.1 / 9)⌉₊ : ℝ) • D x.1) := by
  refine ⟨2 / θ * K, (late.and rims).mono ?_⟩
  rintro L ⟨late, -, A, dom, -, -, c, m, wall⟩
  have L0 := L.cast_nonneg (α := ℝ)
  have ceil := Nat.ceil_le_two_mul (a := exp (L / 9)) (by linarith [Real.add_one_le_exp (L / 9)])
  refine ⟨_, (isBroad_wall G (W := exp (L / 9) • A) (j := i) (c := c * exp (L / 9)) (x := exp (L / 9 + -(3 * σ L) / 8)) (y := exp (L / 9 + -σ L / 8))
    (by convert wall.smul (exp_pos (L / 9)).le using 1 <;> (try simp only [Real.exp_add]) <;> module) (m.1.trans m.2) (Real.exp_le_exp.2 (by linarith))
    (Real.exp_le_one_iff.2 (by linarith)) ⟨mul_nonneg m.1 (exp_pos _).le, by grw [m.2]; simp [sides]⟩).smul (by positivity), fun V more => ?_⟩
  have k := Tests.Space.Dominates.smul (Y := convex P) ⟨dom.1, dom.2⟩ (c := ⌈exp (L / 9)⌉₊ * exp (σ L)) (a := 2 * exp (L / 9) * exp (σ L))
    (by grw [abs_of_nonneg (by positivity), ceil])
  rw [mul_smul (⌈_⌉₊ : ℝ), Real.exp_neg, smul_inv_smul₀ (exp_pos _).ne'] at k
  exact k.mono ((more.const_mul (mul_pos θ0 (exp_pos (σ L))).le).congr fun _ => by dsimp; field_simp)

theorem broad_strict (h : ∀ υ ∈ l, ∃ j ≠ i, s j = υ ⊔ 0) :
    ∀ᶠ x in broad X f s i, (convex P).Dominates (θ • exp (σ x.1) • x.2) (strict (D x.1) (l.map (exp (σ x.1) • ·))) := by
  refine ⟨θ⁻¹ * (2 * l.length + 3 * K), (late.and rims).mono ?_⟩
  rintro L ⟨late, D0, A, dom, le, narrow, c, m, wall⟩
  have K0 := m.1.trans m.2
  have e : strict (D L) (l.map (exp (σ L) • ·)) = exp (σ L) • (exp (-σ L) • D L - ends l)⁺ := by
    rw [strict_eq D0, ← smul_posPart (exp_pos _).le, smul_sub, Real.exp_neg, smul_inv_smul₀ (exp_pos _).ne']
    simp only [ends, List.smul_sum, List.map_map, Function.comp_def, smul_posPart (exp_pos _).le]
  generalize exp (-σ L) • D L = u at dom le e
  have points := isBroad_ends G (L := L) h
  have low : IsConvex (ends l + A) := points.isConvex.add wall.convex
  have top : IsConvex (ends l + A + (u - ends l)⁺) := IsConvex.congr (Divisors.sup_mem dom.1 low) fun _ => by dsimp [posPart]; clear * -; grind
  have less : (u - ends l)⁺ ≤ A := sup_le ((sub_le_self _ (ends_nonneg l)).trans le) wall.nonneg
  have R0 := posPart_nonneg (u - ends l)
  generalize (u - ends l)⁺ = R at e top less R0
  refine ⟨_, (isBroad_raise (V := ends l + A + (ends l + A + R)) (mul_nonneg zero_le_three K0) (low.add top)
    (fun p => by have := wall.nonneg p; have := R0 p; dsimp at *; linarith) ((narrow.smul zero_le_three).mono ?_) (points.smul zero_le_two)).smul (inv_pos.2 θ0).le, fun V more => ?_⟩
  · rw [smul_sub, smul_smul]
    have := le_narrow G (i := i) (L := L) (x := exp (-σ L / 2)) (mul_nonneg zero_le_three K0) (Real.exp_le_exp.2 (by linarith [L.cast_nonneg (α := ℝ)])) le_rfl
    rw [one_smul] at this
    exact sub_le_sub this fun p => by have := less p; dsimp; linarith
  change (convex P).Dominates _ (strict (D L) _)
  rw [e]
  exact (Tests.Space.Dominates.smul (Y := convex P) (H := ends l + A + (ends l + A + R))
    ⟨(top.add top).congr fun _ => by dsimp; ring, (low.add low).congr fun _ => by dsimp; ring⟩ (Real.abs_exp _).le).mono
    ((more.const_mul (mul_pos θ0 (exp_pos (σ L))).le).congr fun _ => by dsimp; field_simp)

end FormsAsCovers.Summit.Joint
