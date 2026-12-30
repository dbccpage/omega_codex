import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Small
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Rays

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology Fraction
open Grand.Volume (Exact)
open Grand.Variety (late)
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {φ : Flow k} {t : ℚ} {S Z : ℕ → Sys Ω}

namespace Fraction

theorem exists_steps {c ε : ℝ} (p : 0 < c) (e : 0 < ε) : ∃ m : ℕ, ∃ δ > 0, (1 - c) ^ m + m * δ ≤ ε :=
  let ⟨m, a⟩ := exists_pow_lt_of_lt_one (half_pos e) (sub_lt_self 1 p)
  let ⟨δ, z, b⟩ := exists_pos_mul_lt (half_pos e) m
  ⟨m, δ, z, by linarith⟩

theorem bounded_of_half {𝓣 : Smallness φ} (r : k.Rich) (b : 𝓣.Bounded late S) (s : Systems k late S) (z : Systems k late Z)
    (h : ∀ ε > 0, ∀ᶠ n in late, ∀ C : Sys Ω, C.Over k ⊤ → ∀ Λ > 0, 1 / 2 * (Z n * C).hull k Λ + (1 - 1 / 2) * C.hull k Λ ≤ (S n * C).hull k Λ + ε * Λ) :
    𝓣.Bounded late Z := fun δ p => by
  obtain ⟨m, ε, e, l⟩ := exists_steps one_half_pos (half_pos p)
  have pow (m : ℕ) : 𝓣.Bounded late (S ^ m) := by
    induction m with
    | zero => simpa using Smallness.Negligible.one.bounded
    | succ m ih => simpa only [pow_succ] using ih.mul b
  filter_upwards [self_mem_nhdsWithin, pow m _ (half_pos p)] with t pos small
  filter_upwards [small, s, z, h ε e] with n small s z h
  have c := covers_pow (W := 1) r z s one_half_pos.le (by norm_num) e.le (by simpa only [one_mul, mul_one] using h) m
  exact 𝓣.covers small (φ.over_flow (Rat.cast_pos.2 pos) z) (φ.covers_flow (Rat.cast_pos.2 pos) (by simpa using c.mono l))

omit [Complete Ω] in
theorem hullIn_le_of {κ : ℕ → ℝ} {a b Λ : ℝ} (s : Systems k late S) (z : Systems k late Z) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ)
    (h : ∀ᶠ n in late, ∀ Λ > 0, (S n).hull k Λ ≤ a * (Z n).hull k Λ + b * Λ) : hullIn k late S κ Λ ≤ a * hullIn k late Z κ Λ + b * Λ := by
  obtain rfl | q := l.eq_or_lt
  · simp
  refine le_of_tendsto_of_tendsto (tendsto_hullIn s p l) (((tendsto_hullIn z p l).const_mul a).add_const _) (h.mono fun n h => ?_)
  have := p n
  dsimp only; grw [h _ (by positivity)]; field_simp; rfl

end Fraction

namespace Compositum
variable [Products Ω] [Exact k] {J : Type} [Fintype J] {𝓕 : J → Factor} (𝓚 : Compositum 𝓕 φ) (R : ∀ j, (𝓕 j).Ruler)

omit [Complete Ω] [Products Ω] [Exact k] in
theorem systems_ruler : Systems k late (𝓚.ruler R) := 𝓚.systems_family fun j => (R j).fills.systems

omit [Complete Ω] [Products Ω] [Exact k] in
theorem bounded_along (p : 0 < t) : 𝓚.smallness.Bounded late (φ.along t (𝓚.ruler R)) :=
  𝓚.along_family p _ ▸ 𝓚.bounded_family fun j => (R j).bounded.flow (𝓕 j).stable.scales (by positivity)

theorem ruler_part (s : 𝓚.smallness.Negligible late S) (p : 0 < t) :
    ∃ P, 𝓚.smallness.Negligible late P ∧ ∀ X, IsPart k late X (S * φ.along t (𝓚.ruler R)) → Under k late X (P * φ.along t (𝓚.ruler R)) := by
  have r := Exact.rich k
  have w := (𝓚.systems_ruler R).along (φ := φ) p
  obtain ⟨Z, z, ratio⟩ := 𝓚.exists_ratio fun j => (R j).inside p ((R j).fills t p) le_rfl
  simp only [← 𝓚.along_family p] at ratio
  generalize φ.along t (𝓚.ruler R) = W at *
  refine (Smallness.exists_above r (z.mul s).pow).imp fun P => .imp_right fun under X part ε e => ?_
  obtain ⟨c, pos, sub⟩ := id part
  obtain ⟨m, δ, q, l⟩ := exists_steps pos (half_pos e)
  filter_upwards [sub, part.systems (s.systems.mul w), s.systems, z.systems, w, ratio δ q, under m _ (half_pos e)] with n ⟨sub, share⟩ x s z w h under
  simp only [Pi.mul_apply, mul_comm (S n)] at sub share
  have rank := (w.mul s).pos
  have one := (div_le_one rank).2 sub.rank_le
  rw [← le_div_iff₀ rank] at share
  refine ((under.mul_right w).trans (covers_pow r x (z.mul s) (pos.le.trans share) one q.le
    (fun C v Λ l => (h.part s sub x v l).trans_eq (by rw [Pi.mul_apply]; congr 2; ac_rfl)) m)).mono ?_
  linarith [pow_le_pow_left₀ (sub_nonneg.2 one) (sub_le_sub_left share 1) m]

theorem ruler_quotient (z : 𝓚.smallness.Negligible late Z) (p : 0 < t) : ∃ P, 𝓚.smallness.Negligible late P ∧ ∀ (T : ℕ → Sys Ω) (κ : ℕ → ℝ) (θ : ℝ),
    𝓚.smallness.Bounded late T → Systems k late T → (∀ n, 0 < κ n) → θ ≤ 1 / 4 → hullIn k late (T * (P * φ.along (2 * t) (𝓚.ruler R))) κ 1 < θ →
      ∃ T', 𝓚.smallness.Bounded late T' ∧ Systems k late T' ∧ HasFewFunctionsInMean k late (T' * (Z * φ.along t (𝓚.ruler R))) κ 1 ∧
        ∀ C κ', Systems k late C → (∀ n, 0 < κ' n) → ∀ Λ ≥ 0,
          hullIn k late (T * C) κ' Λ ≤ hullIn k late (T' * C) κ' Λ + θ * Λ ∧ hullIn k late (T' * C) κ' Λ ≤ 2 * hullIn k late (T * C) κ' Λ := by
  have two : 0 < 2 * t := by positivity
  have w := 𝓚.systems_ruler R
  obtain ⟨X, x, under⟩ := 𝓚.exists_under z
  obtain ⟨P, neg, ratio⟩ : ∃ P, 𝓚.smallness.Negligible late P ∧
      ∀ ε > 0, ∀ᶠ n in late, Ratio k ε ((𝓚.family X * φ.along t (𝓚.ruler R)) n) ((P * φ.along (2 * t) (𝓚.ruler R)) n) := by
    obtain ⟨P, a, h⟩ := 𝓚.exists_ratio fun j => Factor.inside_one (x j)
    obtain ⟨Q, b, h'⟩ := 𝓚.exists_ratio fun j => (R j).inside two ((R j).holds p)
      (Volume.points_smul two (R j).Q ▸ Toric.points_mono (smul_le_smul_of_nonneg_right (Rat.cast_le.2 (by linarith)) (R j).nonneg))
    simp only [← 𝓚.along_family p, ← 𝓚.along_family two] at h'
    rw [show 𝓚.family (fun _ => 1) = 1 from funext fun _ => map_one 𝓚.prod, mul_one] at h
    exact ⟨_, a.mul b, fun ε e => ((h _ (half_pos e)).and (h' _ (half_pos e))).mono fun n h => by simpa only [add_halves, Pi.mul_apply, mul_assoc] using h.1.mul h.2⟩
  refine ⟨P, neg, fun T κ θ b o pos small few => ?_⟩
  obtain ⟨δ, -, ratio⟩ := exists_errors ratio
  have y := neg.systems.mul (w.along (φ := φ) two)
  replace b := (neg.bounded.mul (𝓚.bounded_along R two)).mul b
  replace x := (𝓚.negligible_family x).systems.mul (w.along (φ := φ) p)
  replace under := under.mul_right (w.along (φ := φ) p)
  generalize P * φ.along (2 * t) (𝓚.ruler R) = Y, 𝓚.family X * φ.along t (𝓚.ruler R) = N at *
  rw [mul_comm] at few
  choose! T' v hi all using fun n (h : (Ratio k (δ n) (N n) (Y n) ∧ (T n).Over k ⊤) ∧ (Y n * T n).hull k (κ n) < θ * κ n) =>
    h.1.1.quotient h.1.2 (pos n) (by linarith) h.2
  have good := (((ratio 1 one_pos).mono fun _ => And.right).and o).and <| ((tendsto_hullIn (y.mul o) pos zero_le_one).eventually_lt_const few).mono
    fun n h => show (Y n * T n).hull k (κ n) < θ * κ n by simpa [div_lt_iff₀ (pos n)] using h
  have o' : Systems k late T' := good.mono v
  refine ⟨T', bounded_of_half (Exact.rich k) b (y.mul o) o' fun ε e => (good.and (ratio ε e)).mono fun n h C c Λ l => (all n h.1 C c Λ l).2.2.trans (by grw [h.2.1]; rfl),
    o', fun Λ l => ((under.mul_left o').hullIn_le (o'.mul (z.systems.mul (w.along p))) (o'.mul x) pos l).trans ?_, fun C κ' c q Λ l => ⟨?_, ?_⟩⟩
  · refine (hullIn_mono (o'.mul x) pos l (le_add_of_nonneg_right zero_le_one)).trans (le_of_forall_pos_le_add fun ε e => ?_)
    obtain ⟨η, q, lt⟩ := exists_pos_mul_lt e (2 * (Λ + 1))
    refine hullIn_le_of_eventually (o'.mul x) pos (by positivity) ((good.and (ratio η q)).mono fun n h => ?_)
    have := pos n
    grw [Pi.mul_apply, hi n h.1 _ (by positivity), h.2.1]; linear_combination κ n * lt.le
  · simpa using hullIn_le_of (a := 1) (b := θ) (o.mul c) (o'.mul c) q l ((good.and c).mono fun n h Λ l => by simpa using (all n h.1 _ h.2 Λ l).1)
  · simpa using hullIn_le_of (a := 2) (b := 0) (o'.mul c) (o.mul c) q l ((good.and c).mono fun n h Λ l => by simpa using (all n h.1 _ h.2 Λ l).2.1)

theorem ruler_ray (z : 𝓚.smallness.Negligible late Z) : ∃ V μ, 𝓚.smallness.Bounded late V ∧ Systems k late V ∧ (∀ n, 0 < μ n) ∧ 15 / 16 ≤ hullIn k late V μ 1 ∧
    (∃ C > 0, hullIn k late (V * (Z * φ.along 2 (𝓚.ruler R))) μ C < C / 16) ∧ ∃ t > (0 : ℚ), ∃ A > (0 : ℝ), ∃ P, 𝓚.smallness.Negligible late P ∧
      ∀ C κ, Systems k late C → (∀ n, 0 < κ n) → ∀ Λ ≥ 0, hullIn k late (V * C) κ Λ ≤ A * hullIn k late (P * φ.along t (𝓚.ruler R) * C) κ Λ := by
  have r := Exact.rich k
  have w := 𝓚.systems_ruler R
  obtain ⟨X, x, under⟩ := 𝓚.exists_under z
  obtain ⟨δ, pos, move⟩ := 𝓚.exists_ratio_small (ε := 1 / 64) R one_pos (by norm_num)
  choose s bound using fun j => (x j).bounded.mul ((R j).bounded.flow (𝓕 j).stable.scales (Rat.cast_pos.2 two_pos))
  obtain ⟨s₀, le⟩ := Finite.exists_le s
  obtain ⟨T, T0, e, C, C0, ray⟩ := hasRays 𝓕 (1 / 64) (by norm_num) δ pos s₀
  replace under := under.mul_right (w.along (φ := φ) two_pos)
  have whole := (𝓚.negligible_family x).systems.mul (w.along (φ := φ) two_pos)
  obtain ⟨Y, y⟩ : ∃ Y : ℕ → Set.Ioi (0 : ℝ) × ∀ j, Sys (𝓕 j).F, ∀ᶠ n in late, (∀ j, (𝓕 j).H.Size ((Y n).2 j) δ) ∧
      (1 - 1 / 64) * (Y n).1 ≤ (𝓚.prod (Y n).2).hull k (Y n).1 ∧
        (𝓚.prod (Y n).2 * (𝓚.family X * φ.along 2 (𝓚.ruler R)) n).hull k (C * (Y n).1) ≤ 1 / 64 * (C * (Y n).1) := by
    refine Eventually.choice (r := fun n (Y : Set.Ioi (0 : ℝ) × ∀ j, Sys (𝓕 j).F) => (∀ j, (𝓕 j).H.Size (Y.2 j) δ) ∧ (1 - 1 / 64) * Y.1 ≤ (𝓚.prod Y.2).hull k Y.1 ∧
      (𝓚.prod Y.2 * (𝓚.family X * φ.along 2 (𝓚.ruler R)) n).hull k (C * Y.1) ≤ 1 / 64 * (C * Y.1)) ?_
    filter_upwards [eventually_all.2 fun j => (bound j T T0).mono (le j)] with n h
    obtain ⟨μ, μ1, L, V, ov, one, lo, size, hi⟩ := ray 𝓚 r _ h
    refine ⟨⟨⟨μ, one_pos.trans_le μ1⟩, _⟩, size, 𝓚.le_hull_ray r ov one (by positivity) lo, ?_⟩
    rw [𝓚.along_family two_pos, ← family_mul, mul_comm (𝓚.prod _), family, ← map_mul]; exact hi
  obtain ⟨P, neg, ratio⟩ := move (fun j n => (Y n).2 j) fun j => y.mono fun n h => ⟨(h.1 j).over, (h.1 j).le zero_le_one⟩
  choose! V v all using fun n (h : Ratio k (1 / 64) (𝓚.prod (Y n).2) ((P * φ.along 1 (𝓚.ruler R)) n)) => h.exists_inside (by norm_num)
  have o : Systems k late V := ratio.mono v
  have big := neg.systems.mul (w.along (φ := φ) one_pos)
  have μ n : 0 < (Y n).1.1 := (Y n).1.2
  refine ⟨V, _, bounded_of_half r (neg.bounded.mul (𝓚.bounded_along R one_pos)) big o fun ε e =>
    ratio.mono fun n h C c Λ l => (all n h C c Λ l).2.2.trans (le_add_of_nonneg_right (by positivity)), o, μ, ?_, ⟨C, C0, ?_⟩, 1, one_pos, 2, two_pos, P, neg, ?_⟩
  · refine le_hullIn_of_eventually o μ zero_le_one ((ratio.and y).mono fun n h => ?_)
    have := (all n h.1 1 .one _ (μ n)).1
    simp only [mul_one, one_mul] at this ⊢
    linarith [h.2.2.1, μ n]
  · refine ((under.mul_left o).hullIn_le (o.mul (z.systems.mul (w.along two_pos))) (o.mul whole) μ C0.le).trans_lt
      ((hullIn_le_of_eventually (c := 3 / 64 * C) (o.mul whole) μ C0.le ?_).trans_lt (by linarith))
    filter_upwards [ratio, y, whole] with n h y c
    exact (all n h _ c _ (mul_pos C0 (μ n))).2.1.trans (by linarith [y.2.2])
  · intro C κ c q Λ l
    simpa only [zero_mul, add_zero] using hullIn_le_of (a := 2) (b := 0) (o.mul c) (big.mul c) q l <| (ratio.and c).mono fun n h Λ l => by
      rw [Pi.mul_apply, Pi.mul_apply]; linarith [(all n h.1 _ h.2 Λ l).2.2, Sys.hull_nonneg (X := C n) (k := k) l.le]

theorem isRuler : 𝓚.smallness.IsRuler late (𝓚.ruler R) where
  rich := Exact.rich k
  systems := 𝓚.systems_ruler R
  bounded := 𝓚.bounded_family fun j => (R j).bounded
  big {ε t} e p := by
    obtain ⟨δ, pos, move⟩ := 𝓚.exists_ratio_small R p (half_pos e)
    refine ⟨min δ (ε / 2), by positivity, fun N small => ?_⟩
    choose! X x c using fun n (h : 𝓚.Tiny (min δ (ε / 2)) (N n)) => h.2
    exact (move (fun j n => X n j) fun j => Eventually.mono small fun n h => ⟨(x n h j).1, (x n h j).2.trans (by simp)⟩).imp fun P => .imp_right fun h =>
      (h.and small).mono fun n h => (h.1.covers.trans (c n h.2)).mono (by linarith [min_le_right δ (ε / 2)])
  add {s t} p q := by
    rw [𝓚.along_family p, 𝓚.along_family q, 𝓚.along_family (add_pos p q), ← family_mul]
    exact 𝓚.le_of_inside fun j => (R j).inside (add_pos p q) (((R j).fills.flow p).mul ((R j).fills.flow q)).holds ((Toric.convex_points _).add_smul p.le q.le).ge
  double := by
    choose B c o size h using fun j => (R j).exists_digits
    refine ⟨𝓚.family B, ∏ j, c j, 𝓚.systems_family o, .of_forall fun n => ?_, by rw [𝓚.along_family two_pos, ← family_mul]; exact 𝓚.le_of_inside h⟩
    simp only [family, prod_apply]
    induction (Finset.univ : Finset J) using Finset.cons_induction with
    | empty => simp
    | cons j s _ ih =>
      simp only [Finset.prod_cons, Sys.size_mul, Sys.rank_mul, size_sysMap, rank_sysMap]
      exact (mul_le_mul (size j n) ih (size_nonneg _) ((size_nonneg _).trans (size j n))).trans_eq (by ring)
  part := 𝓚.ruler_part R
  quotient := 𝓚.ruler_quotient R
  ray := 𝓚.ruler_ray R

end Compositum
end FormsAsCovers.Powers
