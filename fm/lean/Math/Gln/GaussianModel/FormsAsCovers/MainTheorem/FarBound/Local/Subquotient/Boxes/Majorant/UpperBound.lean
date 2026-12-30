import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.RegularUnitSeries
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SurfaceModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.BaseDivisors

noncomputable section
namespace FormsAsCovers.Summit.Total
open Filter Topology Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period NumberField Far.Boxes
open GaussianFoundations (Lin World)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Total.Surface L n} (T : Total 𝓖 𝓗 S) (full : T.IsFull)

structure IsTame (v : T.P → ℝ) : Prop where
  convex : IsConvex v
  nonneg : 0 ≤ v
  le : v ≤ majorant
  limit : Counted.IsLimit (T.toBase full).val v
  bound (ψ) : ∃ M, ∀ p, |T.val p (full.hom.exp ψ)| ≤ M * v p
  ball : ∃ C ≥ 0, ∀ᶠ o in atTop, ∀ f p, |(T.place p).1.det.G f| ≤ f.gauge o * (C * v p)
  below : ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ p, v p - Δ ((T.val p).comp full.hom.exp) ∈ Set.Icc 0 (ε * majorant p)
  flat : (∀ i, ∃ C, ∀ p, 0 ≤ (T.place p).2 i + C * ((T.place p).1.det.z + (T.place p).1.det.mirror.z)) → ∃ o, Bounds T.bases.K' o ∧
    ∃ G, (∀ t ∈ [(1 : ℝ), -1], IsConvex (t • G) ∧ Counted.IsLimit (T.toBase full).val (t • G)) ∧
      ∀ p, letI c := (T.place p).1.det; |G p| ≤ v p ∧ ∀ m ≥ 0, BoundsTestsByGauge o m c → v p ≤ m + G p + (c.z + c.mirror.z)
  finite : (∀ i, ∃ C, ∀ p, 0 ≤ (T.place p).2 i + C * ((T.place p).1.det.z + (T.place p).1.det.mirror.z)) →
    ∃ G ν, (∀ t : ℝ, ∀ u ∈ [G, ν], IsConvex (t • u) ∧ Counted.IsLimit (T.toBase full).val (t • u)) ∧ ∃ C D, ∀ p, letI c := (T.place p).1.det
      (∀ u ∈ [G, ν], |u p| ≤ 2 * v p) ∧ 0 ≤ G p + C * ν p + D * (c.z + c.mirror.z) ∧ (Graph.IsFinite c → v p ≤ G p + C * ν p)

theorem flat_series {f : ℕ → _} {a} (sum : Summable a) (le : ∀ i p, |(T.toBase full).val p (f i)| ≤ a i * majorant p) (t : ℝ) :
    letI G p := ∑' i, (T.toBase full).val p (f i); IsConvex (t • G) ∧ Counted.IsLimit (T.toBase full).val (t • G) := by
  let B := T.toBase full
  have small i p : ‖t * B.val p (f i)‖ ≤ |t| * a i * majorant p := by rw [Real.norm_eq_abs, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (le i p) (abs_nonneg t)
  replace sum := sum.mul_left |t|
  refine ⟨(IsConvex.tsum (f := fun i p => t * B.val p (f i)) (fun _ => Divisors.unit_mem (Submodule.smul_mem _ t ((T.mem_units _).2 ⟨_, rfl⟩))) small sum).congr fun _ => tsum_mul_left,
    fun ε z => ?_⟩
  obtain ⟨k, tail⟩ := ((tendsto_sum_nat_add (|t| * a ·)).eventually_le_const z).exists
  obtain ⟨ψ, e⟩ := B.real t (∑ i ∈ .range k, f i)
  refine ⟨fun x => x ψ, ⟨{ψ}, Finset.singleton_nonempty _, rfl⟩, fun p => ?_⟩
  change |t * ∑' i, B.val p (f i) - B.val p ψ| ≤ _
  rw [show B.val p ψ = t * B.val p _ from e p, map_sum, Finset.mul_sum, ← tsum_mul_left, ← ((sum.mul_right _).of_norm_bounded (small · p)).sum_add_tsum_nat_add k, add_sub_cancel_left]
  exact (tsum_of_norm_bounded (((summable_nat_add_iff k).2 sum).hasSum.mul_right _) fun i => small (i + k) p).trans (mul_le_mul tail (Meets.le_weak p) (Divisors.majorant_pos p).le z.le)

theorem isPlanar (p : T.P) : Series.IsPlanar (T.place p).1.det := ⟨(T.place p).1.det_fixed, fun a b =>
  have h := Infinity.Pole.legs_det (T.place p).1
  (Infinity.Pole.isQuaternion_det (p := (T.place p).1) T.bases.hi T.bases.two (by linarith only [h.1, a]) (by linarith only [h.2, b])).1⟩

theorem exists_regular {o A} (all : ∀ p : T.P, BoundsTestsByGauge o (|A| * majorant p) (T.place p).1.det) : ∃ l ≥ o, ∃ (f : ℕ → _) (a : _), letI u p i := (T.toBase full).val p (f i)
    Summable a ∧ (∀ i p, |u p i| ≤ a i * majorant p) ∧ ∃ C ≥ 0, ∃ D, ∀ p, letI c := (T.place p).1.det; letI S := ∑' i, |u p i|; letI ν := ∑' i, u p i
      S ≤ majorant p / 2 ∧ (∀ x ≥ 0, BoundsTestsByGauge o x c → S ≤ x) ∧ |ν| ≤ S ∧ S ≤ ν + D * (c.z + c.mirror.z) ∧ (Graph.IsFinite c → BoundsTestsByGauge l (C * ν) c) := by
  obtain ⟨ψ, D, ⟨Z, sum⟩, poles, regular, C, C0, main⟩ := Series.exists_series (n := Graph.base n) T.bases.two o
  obtain ⟨⟨l, more, main⟩, q, q0, small⟩ := And.intro ((eventually_ge_atTop o).and main).exists (exists_pos_mul_lt one_pos (Z * (2 * |A| + 1)))
  obtain ⟨_, _, _, exponent⟩ := Build.exists_exponent (HasField.pos (Graph.base n)).ne' 0
  choose f val using fun i => show ∃ f, ∀ p, (T.toBase full).val p f = q * (T.place p).1.det.G (ψ i) from let ⟨φ, _, e⟩ := exponent (ψ i)
    ⟨T.lowExp full (q • φ) 0, fun p => (T.val_lowExp full p _ 0).trans (by simp [e])⟩
  have le {p x} (h : BoundsTestsByGauge o x (T.place p).1.det) i : |(T.toBase full).val p (f i)| ≤ (ψ i).gauge o * (q * x) := by grw [val, abs_mul, abs_of_pos q0, h _, mul_left_comm]
  have s p := (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (le (all p)) (sum.summable.mul_right _)).hasSum
  have key {p x} (x0 : 0 ≤ x) (h : BoundsTestsByGauge o x (T.place p).1.det) : (2 * |A| + 1) * ∑' i, |(T.toBase full).val p (f i)| ≤ x := by
    grw [hasSum_le (le h) (s p) (sum.mul_right _)]; linarith only [mul_le_mul_of_nonneg_right small.le x0]
  refine ⟨l, more, f, _, sum.summable.mul_right (q * |A|), fun i p => (le (all p) i).trans_eq (by ring), C / q, by positivity, (∑' i, |D i|) * (2 * q), fun p => ?_⟩
  have pos := Divisors.majorant_pos p; have z := add_nonneg (T.place p).1.det.z_nonneg (T.place p).1.det.mirror.z_nonneg; have ν := (s p).summable.of_abs.hasSum
  refine ⟨le_of_mul_le_mul_left ((key (by positivity) (all p)).trans (by linarith only [pos])) (by positivity),
    fun x x0 h => (le_mul_of_one_le_left ((s p).nonneg fun _ => abs_nonneg _) (by simp)).trans (key x0 h), ν.norm_le_of_bounded (s p) fun _ => le_rfl,
    hasSum_le (fun i => ?_) (s p) (ν.add ((poles.abs.hasSum.mul_right _).mul_right _)), fun fin => (main (T.isPlanar p) fin ((ν.div_const q).congr_fun fun i => ?_)).mono (le_of_eq (by ring))⟩
  · have low := mul_nonneg q0.le ((regular i (T.isPlanar p)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self _) z)))
    rw [val]; exact abs_le'.2 ⟨le_add_of_nonneg_right (by positivity), by linarith only [low]⟩
  rw [val, mul_div_cancel_left₀ _ q0.ne']

set_option maxHeartbeats 800000 in
theorem exists_tame : ∃ v, T.IsTame full v := by
  let B := T.toBase full
  have mem ψ : (B.val · ψ) ∈ Divisors.units T.P := (T.mem_units _).2 ⟨_, rfl⟩
  have eq p φ χ : B.val p (T.lowExp full φ χ) = _ := T.val_lowExp full p φ χ
  have single ψ : IsPolytope fun x : Val B.source.E => x ψ := ⟨{ψ}, Finset.singleton_nonempty _, rfl⟩
  have inner {ψ : ℕ → B.source.E} {a} (sum : Summable a) (le : ∀ i p, |B.val p (ψ i)| ≤ a i * majorant p) {ε : ℝ} (pos : 0 < ε) :
      ∃ Δ, IsPolytope Δ ∧ ∀ p, ∑' i, |B.val p (ψ i)| - Δ (B.val p) ∈ Set.Icc 0 (ε * majorant p) := by
    obtain ⟨k, tail⟩ := ((tendsto_sum_nat_add a).eventually_le_const pos).exists
    refine ⟨_, .sum (s := .range k) fun i _ => (single (ψ i)).sup (single (-ψ i)), fun p => ?_⟩
    have := Divisors.majorant_pos p; have s := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (le · p) (sum.mul_right _)
    simp only [Finset.sum_apply, Pi.sup_apply, map_neg, ← abs_eq_max_neg, ← s.sum_add_tsum_nat_add k, add_sub_cancel_left]
    exact ⟨by positivity, (Summable.tsum_le_tsum (fun i => le (i + k) p) (s.comp_injective (add_left_injective k)) (((summable_nat_add_iff k).2 sum).mul_right _)).trans
      (by grw [tsum_mul_right, tail])⟩
  obtain ⟨k, A, units⟩ := T.places.dets.bound
  obtain ⟨o₁, large, first⟩ := ((eventually_bounds T.bases.two T.bases.K').and (eventually_ge_atTop k)).exists
  obtain ⟨o, later, u, _, tails, terms, C₁, C₁0, D₁, each⟩ := T.exists_regular full (o := o₁) (A := A) fun p g => by
    have := Divisors.majorant_pos p; have := g.gauge_nonneg k; grw [units, le_abs_self A, g.gauge_mono first]; exact le_of_eq (by ring)
  have more := first.trans later
  obtain ⟨m, cv, m0, top, near, least, l, C, C0, gauge⟩ : ∃ m : T.P → ℝ, IsConvex m ∧ (∀ p, 0 ≤ m p) ∧ (∀ p, m p ≤ majorant p / 2) ∧
      (∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ p, m p - Δ (B.val p) ∈ Set.Icc 0 (ε * majorant p)) ∧ (∀ p, ∀ x ≥ 0, BoundsTestsByGauge o x (T.place p).1.det → m p ≤ x) ∧
      ∃ l, ∃ C > 0, ∀ g p, |(T.place p).1.det.G g| ≤ g.gauge l * (C * m p) := by
    obtain ⟨l, -, ψ, ⟨Z, sum⟩, cube⟩ := Build.exists_cube (Graph.base n) o
    obtain ⟨⟨q, q0, small⟩, j, K, K0, exponent⟩ := And.intro (exists_pos_mul_lt one_pos (Z * (2 * |A| + 1))) (Build.exists_exponent (HasField.pos (Graph.base n)).ne' l)
    let f i : B.source.E := T.lowExp full (q • ψ i) 0
    have val p i : |B.val p (f i)| = q * |(T.place p).1.det.val (ψ i)| := by rw [show B.val p (f i) = _ from eq ..]; simp [abs_of_pos q0]
    have le {p x} (x0 : 0 ≤ x) (h : BoundsTestsByGauge o x (T.place p).1.det) i : |B.val p (f i)| ≤ Build.size o (ψ i) * (q * x) := by
      grw [val, Chain.val_apply, h _, show (ψ i).val.gauge o ≤ Build.size o (ψ i) from le_max_left .., mul_left_comm]
    have pos (p : T.P) := mul_nonneg (abs_nonneg A) (Divisors.majorant_pos p).le
    have all p : BoundsTestsByGauge o (|A| * majorant p) (T.place p).1.det := fun g => by
      have := Divisors.majorant_pos p; have := g.gauge_nonneg k; grw [units, le_abs_self A, g.gauge_mono more]; exact le_of_eq (by ring)
    have size i p : |B.val p (f i)| ≤ Build.size o (ψ i) * (q * |A|) * majorant p := (le (pos p) (all p) i).trans_eq (by ring)
    have s p := (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (le (pos p) (all p)) (sum.summable.mul_right _)).hasSum
    have Z0 := sum.nonneg fun i => (Test.gauge_nonneg ..).trans (Build.gauge_le_size ..)
    have key {p x} (x0 : 0 ≤ x) (h : BoundsTestsByGauge o x (T.place p).1.det) : (2 * |A| + 1) * ∑' i, |B.val p (f i)| ≤ x := by
      grw [hasSum_le (le x0 h) (s p) (sum.mul_right _)]; linarith [mul_le_mul_of_nonneg_right small.le x0]
    have m0 p := (s p).nonneg fun _ => abs_nonneg _
    refine ⟨_, (isLimit_series mem (sum.summable.mul_right _) size).1, m0,
      fun p => le_of_mul_le_mul_left ((key (pos p) (all p)).trans (by linarith [Divisors.majorant_pos p])) (by positivity), fun _ => inner (sum.summable.mul_right _) size,
      fun p x x0 h => (le_mul_of_one_le_left (m0 p) (by simp)).trans (key x0 h), j, K / q, by positivity, fun g p => ?_⟩
    obtain ⟨order, top⟩ := Build.hasOrder_and_majorant_le (k := l) (c := (T.place p).1.det) (M := (∑' i, |B.val p (f i)|) / q) fun φ h => let ⟨b, one, e⟩ := cube ⟨φ, h⟩
      le_of_abs_le ((e (T.place p).1.det).norm_le_of_bounded ((s p).div_const q) fun i => by
        rw [val, mul_div_cancel_left₀ _ q0.ne']; simpa using mul_le_of_le_one_left (abs_nonneg _) (one i))
    obtain ⟨φ, h, e⟩ := exponent g
    have := g.gauge_nonneg j
    grw [e, order.abs_le h, top]; exact le_of_eq (by ring)
  obtain ⟨m, cv, m0, top, near, least, ⟨C, C0, gauge⟩, tamed⟩ : ∃ m : T.P → ℝ, IsConvex m ∧ (∀ p, 0 ≤ m p) ∧ (∀ p, m p ≤ majorant p / 2) ∧
      (∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ p, m p - Δ (B.val p) ∈ Set.Icc 0 (ε * majorant p)) ∧ (∀ p, ∀ x ≥ 0, BoundsTestsByGauge o₁ x (T.place p).1.det → m p ≤ x) ∧
      (∃ C > 0, ∀ g p, |(T.place p).1.det.G g| ≤ g.gauge l * (C * m p)) ∧
      ∀ p, letI ν := ∑' i, (T.toBase full).val p (u i); |ν| ≤ 2 * m p ∧ (Graph.IsFinite (T.place p).1.det → m p ≤ (C₁ + 1) / 2 * ν) := by
    have pos p := (abs_nonneg _).trans (each p).2.2.1
    refine ⟨fun p => 2⁻¹ * (m p + ∑' i, |(T.toBase full).val p (u i)|), Divisors.smul_mem (by norm_num) (Divisors.add_mem cv (isLimit_series mem tails terms).1),
      fun p => by linarith only [m0 p, pos p], fun p => by linarith only [top p, (each p).1], fun ε z => ?_, fun p x x0 h => ?_, ⟨2 * C, by positivity, fun g p => (gauge g p).trans
        (mul_le_mul_of_nonneg_left (by linarith only [mul_nonneg C0.le (pos p)]) (g.gauge_nonneg l))⟩, fun p => ⟨by linarith only [m0 p, (each p).2.2.1], fun z => ?_⟩⟩
    · obtain ⟨⟨_, a, x⟩, _, b, y⟩ := And.intro (near _ z) (inner tails terms z)
      exact ⟨_, (a.add b).smul (q := 2⁻¹) (by norm_num), fun p => by
        have x := x p; have y := y p; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Rat.smul_def, Set.mem_Icc, B] at x y ⊢; push_cast; constructor <;> linarith only [x.1, x.2, y.1, y.2]⟩
    · linarith only [(each p).2.1 x x0 h, least p x x0 fun g => (h g).trans (mul_le_mul_of_nonneg_right (g.gauge_mono later) x0)]
    have low := (each p).2.2.2.1
    rw [z.1, z.2, add_zero, mul_zero, add_zero] at low
    linarith only [low, least p _ (mul_nonneg C₁0 ((pos p).trans low)) ((each p).2.2.2.2 z)]
  choose M M0 bound using fun i => (IsDivisor.of_unit (mem (T.lowExp full 0 (.single i 1)))).exists_le
  choose! D regular using fun i => id (α := ∃ C, ∀ p, 0 ≤ (T.place p).2 i + C * ((T.place p).1.det.z + (T.place p).1.det.mirror.z))
  obtain ⟨w, w0, weight⟩ : ∃ w : ℕ → ℝ, (∀ i, 0 < w i) ∧ ∀ i, w i * (M i + |D i|) = 1 / 4 * (1 / 2) ^ i :=
    ⟨fun i => 1 / 4 * (1 / 2) ^ i / (M i + |D i|), fun i => by have := M0 i; positivity, fun i => div_mul_cancel₀ _ (by have := M0 i; positivity)⟩
  let f i : B.source.E := T.lowExp full 0 (.single i (w i))
  have val p i t : B.val p (T.lowExp full 0 (.single i t)) = t * (T.place p).2 i := (eq ..).trans (by simp [Over.extra])
  have small i p : |B.val p (f i)| ≤ 1 / 4 * (1 / 2) ^ i * majorant p := by
    have := w0 i; have := Divisors.majorant_pos p
    grw [val, abs_mul, abs_of_pos (w0 i), ← one_mul ((T.place p).2 i), ← val, bound, ← weight, ← abs_nonneg, add_zero, mul_assoc]
  have series := hasSum_geometric_two.mul_left (1 / 4)
  have sum p := (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (small · p) (series.summable.mul_right _)).hasSum
  have sum0 p := (sum p).nonneg fun _ => abs_nonneg _
  have ball {o} (k : l ≤ o) g p : |(T.place p).1.det.G g| ≤ g.gauge o * (C * (m p + ∑' i, |B.val p (f i)|)) := by
    have := m0 p; have := sum0 p; have := g.gauge_nonneg l
    grw [gauge, ← g.gauge_mono k, ← sum0 p, add_zero]
  have below ε (z : 0 < ε) : ∃ Δ, IsPolytope Δ ∧ ∀ p, m p + ∑' i, |B.val p (f i)| - Δ (B.val p) ∈ Set.Icc 0 (ε * majorant p) :=
    let ⟨⟨_, a, x⟩, _, b, y⟩ := And.intro (near _ (half_pos z)) (inner series.summable small (half_pos z))
    ⟨_, a.add b, fun p => by rw [Pi.add_apply]; constructor <;> linarith [(x p).1, (x p).2, (y p).1, (y p).2]⟩
  have flat := T.flat_series full series.summable small
  have less p : |∑' i, B.val p (f i)| ≤ m p + ∑' i, |B.val p (f i)| := le_add_of_nonneg_of_le (m0 p) (tsum_of_norm_bounded (f := (B.val p <| f ·)) (sum p) fun _ => le_rfl)
  have poles (h : ∀ i, ∃ C, ∀ p, 0 ≤ (T.place p).2 i + C * ((T.place p).1.det.z + (T.place p).1.det.mirror.z)) p :
      ∑' i, |B.val p (f i)| ≤ ∑' i, B.val p (f i) + ((T.place p).1.det.z + (T.place p).1.det.mirror.z) := by
    have z := add_nonneg (T.place p).1.det.z_nonneg (T.place p).1.det.mirror.z_nonneg
    refine (hasSum_le (fun i => ?_) (sum p) ((sum p).summable.of_abs.hasSum.add (series.mul_right (2 * ((T.place p).1.det.z + (T.place p).1.det.mirror.z))))).trans_eq (by ring)
    have := w0 i; have := M0 i
    have low := mul_nonneg (w0 i).le ((regular i (h i) p).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left (M0 i).le)) z)))
    rw [val, ← weight]; exact abs_le'.2 ⟨le_add_of_nonneg_right (by positivity), by linarith only [low]⟩
  refine ⟨fun p => m p + ∑' i, |B.val p (f i)|, Divisors.add_mem cv (isLimit_series mem series.summable small).1, fun p => add_nonneg (m0 p) (sum0 p),
    fun p => (add_le_add (top p) (hasSum_le (small · p) (sum p) (series.mul_right _))).trans_eq (by ring),
    fun ε z => (below ε z).imp fun _ => .imp_right fun h p => (abs_of_nonneg (h p).1).trans_le ((h p).2.trans (mul_le_mul_of_nonneg_left (Meets.le_weak p) z.le)),
    fun ψ => ?_, ⟨C, C0.le, (eventually_ge_atTop l).mono fun _ => ball⟩, below,
    fun h => ⟨o₁, large, _, fun t _ => flat t, fun p => ⟨less p, fun x x0 all => (add_le_add (least p x x0 all) (poles h p)).trans (add_assoc ..).ge⟩⟩,
    fun h => ⟨_, _, fun t => List.forall_mem_cons.2 ⟨flat t, List.forall_mem_singleton.2 (T.flat_series full tails terms t)⟩, (C₁ + 1) / 2, 1 + (C₁ + 1) / 2 * D₁, fun p => ?_⟩⟩
  · obtain ⟨φ, χ, e⟩ := T.exists_lowExp full ψ
    refine ⟨φ.val.gauge l * C + ∑ i ∈ χ.support, |χ i| / w i, fun p => ?_⟩
    rw [e, add_mul, mul_assoc, Finset.sum_mul]
    refine (abs_add_le ..).trans (add_le_add (ball le_rfl _ p) (le_trans (b := |∑ i ∈ χ.support, χ i * (T.place p).2 i|) rfl.le ((Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun i _ => ?_))))
    have := w0 i
    grw [← m0 p, ← le_hasSum (sum p) i fun _ _ => abs_nonneg _, val, abs_mul, abs_mul, abs_of_pos this]; exact le_of_eq (by field_simp; ring)
  have a := poles h p; have b := sum0 p; have c := less p
  have low := mul_nonneg (show 0 ≤ (C₁ + 1) / 2 by positivity) ((abs_nonneg _).trans ((each p).2.2.1.trans (each p).2.2.2.1))
  simp only [B] at a b c
  exact ⟨List.forall_mem_cons.2 ⟨by linarith only [b, c, m0 p], List.forall_mem_singleton.2 (by linarith only [b, (tamed p).1])⟩, by linarith only [a, b, low],
    fun z => by linarith only [a, (tamed p).2 z, z.1, z.2]⟩

abbrev tameBase : T.counted.Base 1 := have h := (T.exists_tame full).choose_spec
  { T.toBase full with size := (T.exists_tame full).choose, convex := h.convex, nonneg := h.nonneg, le := h.le, limit := h.limit, bound := h.bound }

theorem isTame : T.IsTame full (T.tameBase full).size := (T.exists_tame full).choose_spec

theorem bound_tameBase : ∃ k C, ∀ f (p : (T.tameBase full).Place), |(T.place p.1).1.det.G f| ≤ C * f.gauge k * majorant p :=
  let ⟨C, _, h⟩ := (T.isTame full).ball; h.exists.imp fun _ h => ⟨C, fun f p => (h f p.1).trans_eq ((mul_left_comm ..).trans (mul_assoc ..).symm)⟩

end FormsAsCovers.Summit.Total
