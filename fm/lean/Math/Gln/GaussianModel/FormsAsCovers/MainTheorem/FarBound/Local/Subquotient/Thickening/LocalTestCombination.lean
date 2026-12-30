import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.SaturatedQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.HilbertPolynomialTwists
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.TwistInvariantTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.TwoSidedTwist

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory RamanujanBound Transport Finset Filter FormsAsCovers.Summit.Far.Line
open Grand.Limit (Divisors)
open Grand.GradedComplexes (Kills)
open FormsAsCovers.Near (ThickOn)
open FormsAsCovers.Shear (tw)
open Diagonal.PartialClassEmbedding (value)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d₀ d : ℕ} [NeZero d₀] [NeZero d]

section
variable {P J : Type} [Divisors P] {X : Summit.Model P d} {h : (convex P).Convex} {𝒱 : FormsAsCovers.Bound.Flat.Values} {M : SecMod 𝒱.R X h} {g : J → Deg h} {K : ℕ} {e A m η : ℝ}
local notation "𝐡" => Tests.Space.polar h

theorem IsNearlyRegularOnWindow.isEven (r : IsNearlyRegularOnWindow M g (K + d + 1) e A fun _ => m) (pos : 0 ≤ h.1) (small : e ≤ m) (le : e ≤ η) : IsEven K 𝐡 (2 * m) η M := by
  have ahead {a} (l : a ∈ upTo (X.self.all.rich h) K 𝐡) {x : ℝ} (p : 0 ≤ x) (q : x ≤ d + 1) : Ahead (X.self.all.rich h) (K + d + 1) (a + x • 𝐡) :=
    have nef {x : ℝ} (p : 0 ≤ x) : x • 𝐡 ∈ (X.self.all.rich h).nef := PointedCone.smul_mem _ p (X.self.all.rich h).mem
    ⟨add_mem l.1 (nef p), by convert add_mem l.2 (nef (sub_nonneg.2 q)) using 1; change _ • 𝐡 - _ = _; module⟩
  refine ⟨.polar, pos, fun j l => (r.ray j (by omega)).trans (by linarith), fun 𝔹 _ eq a l => (r.flaw 𝔹 fun k lt => ?_).trans le,
    A, fun a l => ⟨r.len_le (by simpa using ahead l le_rfl (by positivity)), fun θ p => r.thin p.1.le (ahead l p.1.le (p.2.trans (by simp)))⟩⟩
  rw [eq, ← Nat.cast_smul_eq_nsmul ℝ]; exact ahead l k.cast_nonneg (mod_cast by omega)

theorem IsNearlyRegularOnWindow.ground {ℓ} (r : IsNearlyRegularOnWindow M g K e A ℓ) {y} (pos : 0 ≤ (g y).1) (a b) : M.ground.act a b (X.self.all.of (g y) 1) = 0 := by
  by_cases eq : b - a = g y
  · rw [GrMod.mk'_act (eq ▸ Tests.Filtration.of_mem ..), Tests.Filtration.value_of (X.self.all.one pos), map_one]
    exact r.kill y (congrArg Subtype.val (add_eq_of_eq_sub' eq.symm)).le
  exact M.ground.act_of_ne (Tests.Filtration.of_mem ..) fun e => eq (sub_eq_of_eq_add e.symm)

theorem thick_of_thickOn {T : Diagonal.PartialClassEmbedding.Test (X.self.all.axes h)} (plain : T.IsPlain) (γ : T.γ = 𝐡) (pos : 0 ≤ h.1) {R : Type} [Ring R] [Algebra ℚ R] [BigLength R]
    {E : (X.self.all.axes h).Mod R} (k : ThickOn (X.self.all.cox h) 𝐡 E) : Infinity.Thickness.Thick T.ξ E :=
  Tendsto.congr' (eventually_nhdsWithin_of_forall fun δ (p : 0 < δ) => by
    have deg : (T.ξ δ).g = δ • 𝐡 := γ ▸ T.powers.1 δ
    dsimp only
    rw [← size_polar, size_res, ← Tests.Filtration.of_value (T.ξ δ).mem, plain.2 δ p, deg]; rfl)
    ((thickOn_iff_loss .polar pos).2.1 ((thickOn_iff_loss .polar pos).1.1 k))

end

variable (z : Sizes d₀ d (Fintype.card ι)) (c N₀ o : ℕ) (c₀ : ℝ)

def HasCornerTestApproximation (N : ℕ) (C ε δ : ℝ) (K : ℕ) : Prop := ∀ {P₀ P I : Type} [Divisors P₀] [Divisors P] [Nonempty P₀] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d}
  {f : Product ι X₀ X} {H h 𝒱} {L : Levels f.lines H h} {M : SecMod (FormsAsCovers.Bound.Flat.Values.R 𝒱) X h} {g : I → Deg h} {T : Diagonal.PartialClassEmbedding.Test (X.self.all.axes h)} {e A m v x a B n n'}
  (t : ∀ (S : Type) [Ring S] [Algebra ℚ S] [BigLength S], (X.self.all.axes h).Mod S → ℝ), letI p := (convex P).polar h; letI k := Fintype.card ι
  L.IsOld → L.Late z n → 1 / 2 ^ n ≤ δ → n + d < n' → 0 ≤ h.1 → Dom (X.self.all.rich h) ((c : ℝ) • p) (L.wide n') → (L.pol n').1 ≤ (c : ℝ) • h.1 →
  (∀ y, 0 ≤ (g y).1 ∧ Dom (X.self.all.rich h) ((K : ℝ)⁻¹ • p) (g y)) → L.kill ⊆ .range ((X.self.all.cox h).form <| g ·) →
  IsNearlyRegularOnWindow M g (K + d + 1) e A (fun _ => m) → HasApproximateTest M T o N₀ c₀ e v → 0 ≤ m → e ≤ δ * m → T.IsPlain → T.γ = p → x ∈ Set.Icc (0 : ℝ) ((4 ^ n') ^ k) → 0 ≤ a → 0 < B →
  (∀ (S : Type) [Ring S] [Algebra ℚ S] [BigLength S], L.Bounds S (t S) B ∧ L.IsSteady S (t S) ∧
    ∀ F, L.Has F → (∀ y, Kills ((X.self.all.cox h).form (g y)) (𝟙 F.obj)) → |x * t S F - value T.t F| ≤ a * size p F) →
  letI e := (4 ^ n' : ℝ) • L.fits.ends
  ∃ (U : Fin (d + 1) → Ultrafilter (X.self.flat.Fn → X.self.Fn)) (S : ∀ j, Power 𝒱.R (U j)) (Q : ∀ j, (ι → Bool) → (X.self.all.axes h).Mod (S j).S) (w : _ → _ → ℝ),
    ∃ m' ∈ Set.Icc 0 (C * m), (∀ j s, L.IsRounded z n (((M.twist ((N + 1 + j.1) • p + N • e)).freeAt n n' L z s).map (S j).J) (2 * m') (ε * m') (Q j s) ∧
      |w j s| ≤ C) ∧ |v - ∑ j, ∑ s, w j s * ((4 ^ n) ^ k * t _ (Q j s))| ≤ C * (a + (B + 1) * ε) * m

set_option maxHeartbeats 800000 in
theorem exists_hasCornerTestApproximation (c1 : 1 ≤ c) (c0 : 0 ≤ c₀) : ∃ N, ∃ C > 0, ∀ᶠ K in atTop, ∀ ε > 0, ∃ δ > 0, HasCornerTestApproximation z c N₀ o c₀ N C ε δ K := by
  obtain ⟨N, -, C, C0, centres⟩ := exists_centres_ge (c := c) z c1 0
  obtain ⟨w, weights⟩ := exists_weights d (o + N + 1)
  let W := ∑ j : Fin (d + 1), |w j|; let k := Fintype.card ι
  obtain ⟨D, l₁, l₂, l₃⟩ := ((eventually_ge_atTop (2 * C)).and ((eventually_ge_atTop (W * (32 * (z.M : ℕ)) ^ k)).and (eventually_ge_atTop (2 * (c₀ + W * (1 + C + 2 ^ k * C)))))).exists
  refine ⟨N, D, by linarith, (centres N₀ 0).mono fun K centres ε ε0 => ?_⟩
  obtain ⟨δ, δ0, centres⟩ := centres ε ε0 ε ε0
  refine ⟨δ ⊓ (1 ⊓ ε), by positivity, fun {P₀ P I _ _ _ X₀ X f H h 𝒱 L M g T e A m v x a B n n'} t old late fine apart pos dom le killers sub ripe scores
    m0 small plain γ ⟨x0, x1⟩ a0 B0 test => ?_⟩
  simp only [min_mul_of_nonneg _ _ m0, le_inf_iff, one_mul] at small
  have form y : ((X.self.all.cox h).form (g y)).x = X.self.all.of (g y) 1 := ite_eq_left (killers y).1
  obtain ⟨E, rounding, each⟩ := centres old late (fine.trans inf_le_left) apart (ripe.isEven pos small.2.1 (by linarith [mul_nonneg δ0.le m0])) dom le (fun _ i => by
    obtain ⟨y, rfl⟩ := sub i; exact ⟨(killers y).2, (form y).symm ▸ ripe.ground (killers y).1⟩)
  simp only [pow_zero, one_pow, mul_one, Nat.add_zero] at each
  choose U S F Q joins mimics using fun j : Fin (d + 1) => each j j.is_le
  let p := (convex P).polar h; let y : ℝ := x / (4 ^ n' / 2) ^ k; have y0 : 0 ≤ y := by positivity
  have y1 : y ≤ 2 ^ k := by unfold y k; grw [x1, div_pow]; exact le_of_eq (by field_simp)
  refine ⟨U, S, Q, fun j s => w j * y * (∏ i, bif s i then -1 else 1) * (16 * (z.M : ℕ)) ^ k, C * (2 * m), ⟨by positivity, by grw [← l₁]; exact le_of_eq (by ring)⟩,
    fun j s => ⟨(joins j).rounded s, ?_⟩, ?_⟩
  · rw [abs_mul, abs_mul, abs_mul, abs_prod, prod_eq_one fun i _ => by cases s i <;> simp, abs_of_nonneg y0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _ ^ k), mul_one]
    grw [y1, single_le_sum (f := fun j : Fin (d + 1) => |w j|) (fun _ _ => abs_nonneg _) (mem_univ j), ← l₂, mul_assoc, ← mul_pow]; exact le_of_eq (by ring)
  have first : |value T.t ((tw _ _ (-(o • p))).obj E) - v| ≤ c₀ * (ε * (2 * m)) := by
    obtain ⟨Z, u, v, near⟩ := rounding.near
    refine scores u v (thick_of_thickOn plain γ pos ((thickOn_iff_loss .polar pos).1.2 ((thickOn_iff_loss .polar pos).2.2 rounding.thick))) _
      (by linarith [mul_nonneg ε0.le m0]) fun n i => ?_
    obtain ⟨_, l⟩ := near (n • p) ⟨nsmul_mem (X.self.all.rich h).mem n, Robustness.Ranks.nef_sub (X.self.all.rich h).mem (mem_Icc.1 i).2⟩
    rwa [isoError_of_isIso, zero_add]
  have sum : value T.t ((tw _ _ (-(o • p))).obj E) = ∑ j : Fin (d + 1), w j * value T.t ((tw _ _ ((N + 1 + j.1) • p)).obj E) := by
    have chi (g a) : ((tw _ _ g).obj E).obj.chi a = E.obj.chi (a + g) := by simp [Axes.Large.chi]
    simp only [Diagonal.PartialClassEmbedding.value, mul_sum, chi]; rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [weights (Robustness.Exact.diff_chi (h := p) (X.self.all.rich h).mem E), sum_range, mul_sum]
    exact sum_congr rfl fun j _ => by rw [mul_left_comm]; congr 3; module
  have second (j : Fin (d + 1)) : |value T.t ((tw _ _ ((N + 1 + j.1) • p)).obj E) - y * ∑ s : ι → Bool, (∏ i, bif s i then -1 else 1) * ((z.period n : ℕ) ^ k * t _ (Q j s))| ≤
      (ε + a * C + 2 ^ k * (B * ε * C)) * (2 * m) := by
    obtain ⟨bounds, steady, close⟩ := test (S j).S
    have one := (mimics j).same (t := ∑ a ∈ T.t.support, T.t a • .proj a) zero_le_one fun F k => by
      simpa [Diagonal.PartialClassEmbedding.value] using! (T.bound F (thick_of_thickOn plain γ pos k)).trans (size_polar F).ge
    replace one : |value T.t ((tw _ _ (-(N • (4 ^ n' : ℝ) • L.fits.ends))).obj (F j)) - value T.t ((tw _ _ ((N + 1 + j.1) • p)).obj E)| ≤ ε * (2 * m) := by simpa [Diagonal.PartialClassEmbedding.value] using one
    have two := (close _ ((joins j).has.tw _) fun y => (mimics j).kill (killers y).1 (killers y).2 (ripe.ground (killers y).1)).trans (mul_le_mul_of_nonneg_left (mimics j).small a0)
    rw [show t _ ((tw _ _ (-(N • (4 ^ n' : ℝ) • L.fits.ends))).obj (F j)) = t _ (F j) by
      convert steady (fun _ => -(N * 4 ^ n')) (joins j).has using 4; rw [Lines.Fits.offset, Lines.Fits.ends, ← smul_sum]; module] at two
    have three := mul_le_mul_of_nonneg_left ((joins j).sum bounds B0 steady) y0
    rw [← abs_of_nonneg y0, ← abs_mul, abs_of_nonneg y0, mul_sub, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at three
    have := mul_le_mul_of_nonneg_right y1 (show 0 ≤ B * ε * C * (2 * m) by positivity)
    rw [abs_le] at one two three ⊢; constructor <;> linarith
  have total := (abs_sum_le_sum_abs ..).trans (sum_le_sum (s := univ) fun (j : Fin (d + 1)) _ => (abs_mul (w j) _).trans_le (mul_le_mul_of_nonneg_left (second j) (abs_nonneg _)))
  simp only [mul_sub, sum_sub_distrib, ← sum, ← sum_mul] at total
  refine le_trans (le_of_eq (congrArg (|v - ·|) ?_)) (((abs_sub_le ..).trans (add_le_add ((abs_sub_comm ..).trans_le first) total)).trans ?_)
  · simp only [mul_sum, Sizes.period]; push_cast
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have Bε := (mul_pos B0 ε0).le
  grw [← l₃]; generalize eq : a + (B + 1) * ε = s
  grw [show B * ε ≤ s by linarith, show ε ≤ s by linarith, show a ≤ s by linarith]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Far.Subquotient₃
