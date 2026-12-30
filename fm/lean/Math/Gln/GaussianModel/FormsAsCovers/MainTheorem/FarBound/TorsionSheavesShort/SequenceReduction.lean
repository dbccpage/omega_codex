import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryContraction.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.PolarisationChoice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.CornerBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.SequencesToScales
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.ThickWalls
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.WeakLimitNorm

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Topology Main Fibres Joint
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open Transport (cost cost_twist_constant_pos)
open Subquotient₃ (IsNearlyRegularOnWindow HasApproximateTest)
open scoped NNReal

variable {G : Given} {C : Choices G} {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : FactorWithLines C.pr C.total X} {mid : P → P}

section
variable {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det} {H : (convex P).Convex} {Z V : P → ℝ} {D : Set (P → ℝ)} {K : ℝ} {N' : ℕ} {b : Scales.Band P}
  {g : Bool → P → ℝ} (h : IsApt R.toFooted H.1 Z V D N' b g) (E : Sequence X H.1 Z V D K) (deg : Z ∈ Deg H)

include h deg in
theorem IsApt.alike (i) : Alike H (E.h i) := ⟨h.mem_deg E i, E.eq i ▸ add_mem ((convex P).polar H).2 (Submodule.smul_mem _ _ deg)⟩

variable {h E} {k : List (Scales.LinePolynomialData d b)} {M a δ : ℝ} {m η size : ℝ≥0} {ω : ℝ → ℝ} (S : h.TestCoverData E k M a δ m η size ω)

def IsApt.TestCoverData.value (i : ℕ) : ℝ := ∑ a ∈ (S.T i).t.support, (S.T i).t a * (E.E i).obj.chi (a + (3 * d + 1 + 1 : ℝ) • (convex P).polar (E.h i))

theorem IsApt.above_at (h : IsApt R.toFooted H.1 Z V D N' b g) (i) : IsConvex ((E.h i).1 - b.U) ∧ IsConvex ((E.h i).1 - (4 ^ E.n i : ℝ) • b.Z) :=
  ⟨((h.above.1.add b.convex.1).add (h.convex_base E i)).congr fun _ => by simp [E.eq]; ring,
    (h.nef.add (h.above.2.const_mul (c := 4 ^ E.n i) (by positivity))).congr fun _ => by simp [E.eq]; ring⟩

theorem IsApt.TestCoverData.near (pos : 0 < M) (i) {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] {F : (Y.all.axes (E.h i)).Mod R} (thick : Scales.IsThickOnMajorant F) :
    |(4 ^ E.n i) ^ k.length * Scales.global k (E.h i) F.obj.chi - M * (S.T i).t.sum fun a t => t * F.obj.chi a| ≤ a * Transport.size ((convex P).polar (E.h i)) F := by
  rw [(S.computes i).eq, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ pos.ne', ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  exact (S.approximates i).le S.late.1 .polar (h.above_at i).1 (S.late.2 i) (h.above_at i).2 thick

theorem IsApt.TestCoverData.value_le (pos : 0 < M) (a0 : 0 ≤ a) (i) : |E.value k (3 * d + 1 + 1) i| ≤ M * |S.value i| + a * cost d (3 * d + 1 + 1) := by
  have near := S.near pos i (Scales.thick_on_majorant_of_thick ((E.fine i).thick.twist ((3 * d + 1 + 1 : ℝ) • (convex P).polar (E.h i))))
  have := cost_twist_constant_pos d (3 * d + 1 + 1)
  grw [Transport.size_tw (A := (E.Y i).all.rich (E.h i)) (K := 3 * d + 1 + 1) (h := (convex P).polar (E.h i)) (E.h i).2 (Diagonal.dom_polar (by positivity) le_rfl), (E.modulus i).size, mul_one,
    funext (Transport.Frame.chi_shift (E.E i) _)] at near
  exact (sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub ..).trans near)).trans_eq (by rw [abs_mul, abs_of_pos pos]; rfl)

variable (ι d d₀) in
structure Counts where
  z : Line.Sizes d₀ d (Fintype.card ι)
  (W N o : ℕ)
  c : ℝ
  far : W ≤ 2 * z.N
  nonneg : 0 ≤ c

def IsApt.TestCoverData.Tilts (u : Counts ι d d₀) (N K : ℕ) (x : Scales.Point b) {H₀} (L : Line.Levels R.along.lines H₀ H) (𝒦 : Set (Deg H)) (e σ η A ε : ℝ) (n n' i : ℕ) : Prop :=
  letI like := h.alike E deg i; letI q : R.along.lines.Fits H₀ (E.h i) := ⟨(L.fits.mid ⟨_, like.right⟩).2, like.mem_iff.1 L.fits.fst, (like.mem_iff.1 <| L.fits.mem ·)⟩
  ∃ (𝒱 : FormsAsCovers.Bound.Flat.Values) (B : Line.SecMod 𝒱.R X (E.h i)) (l v : ℝ), ∃ μ > 0,
    IsNearlyRegularOnWindow B (Sum.elim (h.killer E i) fun y : 𝒦 => like.deg y) (K + d + 1) (μ * e) l (fun _ => μ * size) ∧ HasApproximateTest B (S.T i) u.o u.N u.c (μ * e) v ∧ |v - μ * S.value i| ≤ μ * σ ∧
      ∀ j ≤ d, ∀ s, Tilted u.z k x L 𝒦 u.W n ((B.twist ((N + 1 + j) • (convex P).polar (E.h i) + N • (4 ^ n' : ℝ) • q.ends)).rows q (Line.Product.back q (Line.vertex (4 ^ n' / 2) s)))
        (μ * η) A (μ * ε)

end

structure Widens {b : Scales.Band P} (k : List (Scales.LinePolynomialData d b)) (x y : Scales.Point b) : Prop where
  core : ∃ c ≥ (0 : ℝ), ∀ p, 0 < x.core p → x.core p ≤ c * y.core p
  inner (p) : 0 < x.inner k p → x.inner k p ≤ y.inner k p
  error : y.error k = x.error k

variable (ι X₀ turn w mid) in
def TiltsAt (u : Counts ι d d₀) (U : (convex P).Convex) (N K N' : ℕ) (c : ℝ) (M : ℕ) (s : ℚ) (ρ : Rig w s) (pick : Pick w) (D : Set (P → ℝ)) (a : ℝ) : Prop :=
  ∀ ⦃x⦄, ρ.IsTrue x → ∀ ⦃A⦄, IsConvex A →
    ∃ R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det, R.Serves w ∧ middle R.along.toProduct = mid ∧ ∃ y, Widens (ρ.lineTestList pick) x y ∧
      ∃ B₀ ∈ R.map.base.cone, ∀ᶠ H in polars P, IsSlow mid (U.1 + ρ.b.U) A M (4 * M)⁻¹ H →
      ∀ ⦃Z t⦄, IsFast mid R (ρ.lineTestList pick) x (exp s) M Z t → (∃ ν > (0 : ℝ), Z - ν • B₀ ∈ R.map.base.cone) →
      ∀ τ > (0 : ℝ), (∀ v ∈ D, (convex P).Dominates ((M : ℝ)⁻¹ • H.1) (τ • v)) → ∀ (deg : Z ∈ Deg H)
        (h : IsApt R.toFooted H.1 Z (t • (x.core ⊓ x.inner (ρ.lineTestList pick))⁺) ((τ • ·) '' D) N' ρ.b fun j : Bool => t • (cond j x.core (x.inner (ρ.lineTestList pick)))⁺) (size : ℝ≥0),
      ∃ (H₀ : _) (L : Line.Levels R.along.lines H₀ H), L.h = (convex P).polar H ∧ ∀ γ ∈ Set.Ioc 0 (exp s), ∃ j₀, ∀ ε > 0, ∃ η₁ > 0, ∀ e > 0, ∃ η > 0,
        ∀ ⦃W⦄ ⦃E : Sequence X _ _ _ _ W⦄ ⦃B b δ m ω⦄, δ ∈ Set.Ioc 0 1 → ∀ (S : h.TestCoverData E (ρ.lineTestList pick) B b δ m η size ω), b / B ∈ Set.Ioc 0 1 → ∀ n' : ℕ → ℕ, (∀ i, 4 ^ n' i = γ * 4 ^ E.n i) →
          (∀ i, j₀ ≤ E.n i) → ∃ᶠ n in atTop, ∃ᶠ i in atTop, S.Tilts deg u N K y L {g | g.1 ∈ (τ • ·) '' D} e (e + c * (b / B * size)) η₁ (exp s ^ (ρ.lineTestList pick).length * a) ε n (n' i) i

variable (w mid) in
def Cases (U : (convex P).Convex) (p : ℕ) (Holds : (convex P).Convex → ∀ s : ℚ, Rig w s → Pick w → Set (P → ℝ) → ℝ → Prop) : Prop :=
  (∀ s ρ c, ∀ a > 0, ∀ δ > 0, ∃ S, Summit.Boundary.Covers X (pencils w) majorant δ S ∧ ∀ u ∈ S, ∃ Φ : (convex P).Convex, Contracts mid Φ.1 u ∧ Holds (U + Φ) s ρ c ∅ a) ∧
    ∀ᶠ s : ℚ in atTop, ∀ ρ c, Holds U s ρ c ∅ (s ^ p * primeClassSize w s)

variable (ι X₀ turn w mid) in
def HasTilts : Prop := ∃ (u : Counts ι d d₀) (U : (convex P).Convex) (p : ℕ), ∀ N, ∀ᶠ K in atTop, ∃ N' ≥ 1, ∃ c ≥ (0 : ℝ), ∀ᶠ M : ℕ in atTop,
  Cases w mid U p (TiltsAt ι X₀ turn w mid u · N K N' c M)

variable (mid) in
def Rig.Narrows {s} (ρ : Rig w s) (β : Budget P) (c : Pick w) (W : P → ℝ) (D : Set (P → ℝ)) (a : ℝ) : Prop :=
  ∀ L : (convex P).Convex, ∃ L' : (convex P).Convex, ∃ B ∈ X.lows (pencils w), ∀ ν > (0 : ℝ), ∃ H Z : (convex P).Convex, L.1 ∈ Deg H ∧ X.IsBig H.1 ∧ 0 ≤ Z.1 ∧
    IsConvex ((β.A : ℝ) • (β.U.1 + (ρ.b.U + ρ.b.U ∘ mid)) + B + ν • L'.1 - H.1) ∧ IsConvex ((β.A : ℝ) • ρ.b.Z + ν • B - Z.1) ∧
      ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∀ E : Sequence X H.1 Z.1 (x • W⁺) ((y • ·) '' D) β.K, ∀ ε > 0, ∃ i, |E.value (ρ.lineTestList c) β.o i| ≤ a + ε

variable (w mid) in
def HasParts : Prop := ∃ β : Budget P, Cases w mid β.U β.e fun U _ ρ c D a =>
  ∀ ⦃x⦄, ρ.IsTrue x → ρ.Narrows mid { β with U } c (x.core ⊓ x.inner (ρ.lineTestList c)) D (β.c * (a + error (ρ.lineTestList c).length x))

section
variable {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det} {H : (convex P).Convex} {Z A U : P → ℝ} {D : Set (P → ℝ)} {W r t ϰ : ℝ} {N' M : ℕ} {b : Scales.Band P}
  {k : List (Scales.LinePolynomialData d b)} {x x' : Scales.Point b} (widens : Widens k x x') (fast : IsFast (middle R.along.toProduct) R k x r M Z t) (slow : IsSlow (middle R.along.toProduct) U A M ϰ H)
  (each : ∀ v ∈ D, v ∘ middle R.along.toProduct = v ∧ (convex P).Dominates ((M : ℝ)⁻¹ • H.1) v)
  {h : IsApt R.toFooted H.1 Z (t • (x.core ⊓ x.inner k)⁺) D N' b fun j : Bool => t • (cond j x.core (x.inner k))⁺} {E : Sequence X H.1 Z (t • (x.core ⊓ x.inner k)⁺) D W} (deg : Z ∈ Deg H)
include widens fast slow each

variable (h E) in
theorem exists_exceeds {i n'} (le : 4 ^ n' ≤ r * 4 ^ E.n i) : ∃ B, Exceeds R.along.toProduct H (E.h i) B n' ∧
    letI 𝒦 : Set (Deg H) := {y | y.1 ∈ D}
    AreSmallAnnihilators R.along.toProduct (E.h i) k x' B 𝒦 (Sum.elim (h.killer E i) fun y : 𝒦 => (h.alike E deg i).deg y) M := by
  obtain ⟨B, mem, flat, less, dom⟩ := fast.flat
  have N0 : (0 : ℝ) < 4 ^ E.n i := by positivity
  have plus {u v} (m : u ∈ R.map.base.cone) (e : u = (E.h i).1 - H.1 - v) : IsConvex ((E.h i).1 - H.1 - v) ∧ v ≤ (E.h i).1 - H.1 :=
    ⟨R.map.base.convex (e ▸ m), sub_nonneg.1 (R.mem_cone.1 (e ▸ m)).2⟩
  refine ⟨(4 ^ E.n i : ℝ) • B, ⟨h.alike E deg i, h.large.nonneg, h.large, slow.middle, congrArg ((4 ^ E.n i : ℝ) • ·) flat, ⟨Divisors.smul_mem N0.le (R.map.base.convex mem), smul_nonneg N0.le (R.mem_cone.1 mem).2⟩,
    plus (R.map.base.cone.smul_mem N0.le less) (by rw [E.eq]; module),
    plus (add_mem (R.map.base.cone.smul_mem N0.le fast.ends) (R.map.base.cone.smul_mem (sub_nonneg.2 le) (ends_mem R))) (funext fun _ => by simp [E.eq]; ring)⟩,
    ?_, fun u m => ⟨⟨.inr ⟨u, m⟩, rfl⟩, each _ m⟩,
    ⟨_, widens.core, fast.core, .inl true, _, mul_pos N0 fast.pos, smul_smul .., smul_comm (4 ^ E.n i : ℝ) (M : ℝ)⁻¹ B ▸ dominates_smul dom N0.le⟩,
    _, widens.inner, .inl false, _, mul_pos N0 fast.pos, smul_smul ..⟩
  rintro (j | ⟨u, m⟩)
  · refine ⟨smul_nonneg N0.le (smul_nonneg fast.pos.le (posPart_nonneg _)), (dominates_smul ((fast.small (cond j x.core (x.inner k)) (by cases j <;> simp)).imp
      R.map.base.convex R.map.base.convex) N0.le).mono ((IsConvex.const_mul H.2 (inv_nonneg.2 M.cast_nonneg)).congr fun _ => by simp [E.eq]; ring)⟩
  exact ⟨(h.slow _ m).1, (each _ m).2.mono (((h.convex_base E i).const_mul (inv_nonneg.2 M.cast_nonneg)).congr fun _ => by simp [E.eq])⟩

set_option maxHeartbeats 1600000 in
theorem IsApt.TestCoverData.Tilts.le {B a δ m η size ω} {S : h.TestCoverData E k B a δ m η size ω} {u : Counts ι d d₀} {N K H₀} {L : Line.Levels R.along.lines H₀ H} {e σ η₁ a' ε' n n' i c ε γ}
    (tilts : S.Tilts deg u N K x' L {y | y.1 ∈ D} e σ η₁ (r ^ k.length * a') ε' n n' i) (sums : Subquotient₃.HasCornerTestApproximation u.z 3 u.N u.o u.c N c ε γ K)
    (pos : 0 < c ∧ 0 ≤ ε ∧ 0 < r ∧ 0 < B ∧ 0 ≤ a ∧ 0 ≤ a' ∧ 0 ≤ ε' ∧ 0 ≤ x'.error k) (eq : L.h = (convex P).polar H) (serves : Serves X H k x') (near : x'.IsClose k (E.h i))
    (card : k.length = Fintype.card ι) (lines : ∀ y ∈ k, ∃ i, r • R.along.υ i = y.υ) (low : IsConvex (b.U - b.Z)) (wide : K ∈ Set.Icc 1 M ∧ u.z.N + u.z.L ≤ M)
    (level : n ≠ 0 ∧ (∀ i, R.along.slope H.1 i ≤ 2 ^ n) ∧ 1 / 2 ^ n ≤ γ ∧ n + d < n') (broad : r * 4 ^ E.n i ∈ Set.Icc (4 ^ n') (4 * 4 ^ n')) (fine : e ≤ γ * size)
    (round : u.z.L * (ε * (c * size)) ≤ η₁) : B * |S.value i| ≤ B * σ + ((d + 1) * 2 ^ k.length * c * 4 ^ k.length * (a' * (cost d 1 * (u.z.L * (2 * (c * size)))) + ε' / r ^ k.length) +
      c * size * (x'.error k + a + (4 ^ k.length * (Scales.localNorm k * cost d 1) + 2 * B) * ε)) := by
  obtain ⟨⟨_, F, _, v, μ, μ0, ripe, scores, score, tilted⟩, _, exceeds, killers⟩ := And.intro tilts (exists_exceeds widens fast slow each h E deg broad.1)
  obtain ⟨c0, ε0, r0, B0, a0, a1, ε1, error⟩ := pos
  obtain ⟨τ, eτ⟩ : ∃ τ : ℝ, τ = (4 ^ E.n i / 4 ^ n') ^ k.length / B := ⟨_, rfl⟩
  have τ0 : 0 ≤ τ := eτ ▸ by positivity
  have small : τ ≤ (4 / r) ^ k.length / B := by
    rw [eτ]; gcongr ?_ ^ _ / _; exact (div_le_div_iff₀ (by positivity) r0).2 ((mul_comm ..).trans_le broad.2)
  have key := sums.abs_le c0 ε0 exceeds eq serves card r0 τ0 lines ((h.above.1.add b.convex.1).congr fun _ => by dsimp; ring) low killers ⟨wide.1, wide.2, u.far⟩ level
    (a := (x'.error k + a) / B) (a' := r ^ k.length * a') (ε' := μ * ε') ripe scores ⟨by positivity, by positivity, by positivity⟩ (by grw [fine]; exact (mul_left_comm ..).le)
    ⟨(S.computes i).plain, (S.computes i).γ⟩ (fun _ _ _ _ F thick inner => by
      have first := near Robustness.ExactTestTheory.ample_polar (h.above_at i).1 thick (by simpa using inner) _ (one_le_pow₀ (by simp)) (h.above_at i).2
      rw [div_mul_eq_mul_div, le_div_iff₀' B0, add_mul]
      rw [← abs_of_pos (a := ((4 : ℝ) ^ E.n i) ^ k.length) (by positivity), ← abs_mul] at first
      refine le_trans (le_trans (le_of_eq ?_) (abs_add_le ..)) (add_le_add first (S.near B0 i thick))
      rw [show ∀ y : ℝ, B * |y| = |B * y| from fun _ => by rw [abs_mul, abs_of_pos B0], eτ, div_pow]
      exact congrArg abs (by change _ * (_ - (S.T i).t.sum fun a t => t * F.obj.chi a) = _; field_simp; ring))
    fun j l s V J _ Q p q r _ f g iso near => tilted j l s V J Q p q r f g iso fun j m => (near j m).trans (by grw [← round]; exact le_of_eq (by ring))
  have := cost_twist_constant_pos d 1; have := Scales.localNorm_pos k
  grw [small] at key
  have last := (abs_sub_abs_le_abs_sub ..).trans ((abs_sub_comm ..).trans_le score)
  rw [abs_mul, abs_of_pos μ0] at last
  refine le_of_mul_le_mul_left ?_ μ0
  grw [mul_left_comm, sub_le_iff_le_add.1 last, key, div_pow]; exact le_of_eq (by field_simp; ring)

end

theorem concave_inner {b : Scales.Band P} (k : List (Scales.LinePolynomialData d b)) (x : Scales.Point b) : IsConvex (-x.inner k) := by
  have top : IsConvex (Scales.top k) := List.foldrRecOn k _ .zero fun _ c y _ => Divisors.sup_mem (Divisors.unit_mem y.unit) c
  obtain _ | ⟨C, _, _, holds⟩ := x
  · exact (b.concave.add top).congr fun _ => by simp [Scales.Point.inner, Scales.strict]; ring
  rw [Scales.Point.inner, Scales.inner, neg_inf, neg_sub, sub_eq_add_neg]
  exact Divisors.sup_mem holds.1 (Divisors.add_mem top (Divisors.unit_mem (neg_mem (Submodule.smul_mem _ _ b.unit))))

set_option maxHeartbeats 3200000 in
theorem HasTilts.hasParts (tilts : HasTilts ι X₀ turn w mid) (sound : IsSound w) (isMid : IsMiddle w mid) (idem : ∀ q, mid (mid q) = mid q) (inscribes : X.NearlyContainsPolytopes)
    (card : w.spare.length + w.l.length = Fintype.card ι) : HasParts w mid := by
  obtain ⟨u, U, p, tilts⟩ := tilts
  obtain ⟨N, c, c0, sums⟩ := Subquotient₃.exists_hasCornerTestApproximation u.z 3 u.N u.o u.c (by simp) u.nonneg
  obtain ⟨K, sums, K1, N', N1, c', c1, tilts⟩ := (sums.and ((eventually_ge_atTop 1).and (tilts N))).exists
  obtain ⟨size, size0, hosts⟩ := exists_averaging_hypotheses₂ (C := C) (turn := turn) X N'
  obtain ⟨⟨W, hosts⟩, M, tilts, l₁, l₂, l₃⟩ := And.intro hosts.exists (tilts.and ((eventually_ge_atTop K).and ((eventually_ge_atTop N').and (eventually_ge_atTop (u.z.N + u.z.L))))).exists
  have bound_nonneg₂_cost := cost_twist_constant_pos d 1
  obtain ⟨γ, γ₁, γ₂⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop ((d + 1) * 2 ^ Fintype.card ι * c * 4 ^ Fintype.card ι * (cost d 1 * (u.z.L * (2 * (c * size)))))).and
    (eventually_ge_atTop (c * size)))).exists
  have cm : IsConvex (majorant (P := P)) := Divisors.majorant_mem
  have both {u} (c : IsConvex u) := c.add (isMid.pulls c)
  have cU (U : (convex P).Convex) := both (IsConvex.add U.2 (cm.const_mul (c := 2 * M + 1) (by positivity)))
  refine ⟨⟨W, 3 * d + 1 + 1, 2 * Fintype.card ι + 2, γ, p, _, cU U⟩, ?_⟩
  suffices key : ∀ U s ρ pick (D : Set _), D.Finite → (∀ v ∈ D, 0 ≤ v ∧ v ∈ (convex P).Div ∧ v ∘ mid = v) → ∀ a ≥ (0 : ℝ), TiltsAt ι X₀ turn w mid u U N K N' c' M s ρ pick D a → ∀ ⦃x⦄, ρ.IsTrue x →
      ρ.Narrows mid ⟨W, 3 * d + 1 + 1, 2 * Fintype.card ι + 2, γ, p, _, cU U⟩ pick (x.core ⊓ x.inner (ρ.lineTestList pick)) D (γ * (a + error (ρ.lineTestList pick).length x)) from
    ⟨fun s ρ c a z δ o => (tilts.1 s ρ c a z δ o).imp fun _ => .imp_right fun h v m => by
      obtain ⟨Φ, k, h⟩ := h v m
      refine ⟨Φ + Φ, ⟨(Φ + Φ).2, add_nonneg k.nonneg k.nonneg, congrArg₂ (· + ·) k.flat k.flat, fun q o => by simp [k.apart q o]⟩, ?_⟩
      rw [← show (⟨_, cU (U + Φ)⟩ : (convex P).Convex) = ⟨_, cU U⟩ + (Φ + Φ) from Subtype.ext (funext fun q => by have := congrFun k.flat q; dsimp at this ⊢; linarith only [this])]
      exact key _ s ρ c ∅ Set.finite_empty nofun a z.le h,
      (tilts.2.and (eventually_ge_atTop 0)).mono fun s ⟨h, z⟩ ρ c => key U s ρ c ∅ Set.finite_empty nofun _ (by unfold primeClassSize; positivity) (h ρ c)⟩
  clear tilts
  intro U s ρ pick D few sub a a0 tilts x true L₀
  replace cU := cU U
  obtain ⟨A, cA, slow⟩ := exists_slow inscribes isMid.pulls idem (Divisors.add_mem U.2 ρ.b.convex.1) (K1.trans l₁)
  obtain ⟨R, serves, rfl, y, widens, _, given, tilts⟩ := tilts true cA
  have base := ρ.mem_cone serves; have comes := (R.mem_cone.1 base).1
  obtain ⟨⟨B, mem, above, fast⟩, T, T1, G₀, hosts⟩ := And.intro ((true.isLow serves pick isMid).exists_fast base (exp_pos s).le (K1.trans l₁) given)
    (hosts R.toFooted comes (ρ.settles sound serves comes pick))
  have dom {u} (c : IsConvex u) : ∀ᶠ H in polars P, u ∈ Deg H := polars_mem (Tests.Space.mem_div (Y := convex P) c)
  obtain ⟨G₁, cG, close⟩ := exists_polar (y.eventually_isClose (ρ.lineTestList pick))
  obtain ⟨L, cL, all⟩ := exists_polar ((tilts.and ((eventually_all_finite few).2 fun v m => polars_mem (sub v m).2.1)).and ((y.eventually_works (ρ.lineTestList pick) (ρ.areFat pick).plain ρ.above.1 ρ.above.2).and ((Scales.eventually_part_mem y.concave).and
    ((Scales.eventually_part_mem (concave_inner (ρ.lineTestList pick) y)).and (((dom L₀.2).and ((dom G₀.2).and (dom cG))).and ((dom ρ.b.convex.2).and ((dom (R.map.base.convex (ends_mem R))).and (dom (R.map.base.convex mem)))))))))
  refine (slow ⟨L, cL⟩).imp fun L' ⟨_, slow⟩ => ⟨B, serves.mem_lows_pencils sound mem, fun ν ν0 => ?_⟩
  obtain ⟨H, slow, large, less⟩ := slow ν ν0
  obtain ⟨⟨tilts, parts⟩, works, core, inside, ⟨d₀, d₁, d₂⟩, z₁, z₂, z₃⟩ := all H large
  replace fast := fast ν ν0
  obtain ⟨τ, τ0, tight⟩ : ∃ τ > (0 : ℝ), ∀ v ∈ D, (convex P).Dominates ((M : ℝ)⁻¹ • H.1) (τ • v) := by
    obtain ⟨t, (t0 : 0 < t), k⟩ := ((eventually_gt_atTop 0).and ((eventually_all_finite few).2 fun v m =>
      ((Transport.IsAmple.polar (A := X.self.all.rich H)).eventually ⟨v, parts v m⟩).mono fun t k => show (convex P).Dominates (t • H.1) v from ⟨k.1, k.2⟩)).exists
    have M0 : 0 < M := K1.trans l₁
    exact ⟨(M : ℝ)⁻¹ / t, by positivity, fun v m => by simpa only [smul_smul, div_mul_cancel₀ _ t0.ne'] using dominates_smul (t := (M : ℝ)⁻¹ / t) (k v m) (by positivity)⟩
  have apt := fast.isApt (D := (τ • ·) '' D) slow U.2 isMid.pulls (Set.forall_mem_image.2 fun v m =>
    ⟨smul_nonneg τ0.le (sub v m).1, by simpa using dominates_less (tight v m) H.2 ⟨le_rfl, K1.trans l₁⟩⟩) ⟨N1, l₂⟩
  have deg := add_mem (add_mem z₁ (Submodule.smul_mem _ (exp s) z₂)) (Submodule.smul_mem _ ν z₃)
  have len := (ρ.length_lineTestList pick).trans card
  refine ⟨H, ⟨_, R.map.base.convex fast.mem⟩, d₀, apt.large.isBig H.2 le_rfl, apt.nonneg, ?_, ?_, _, fast.pos, τ, τ0, fun E ε ε0 => ?_⟩
  · exact ((less.add (R.map.base.convex mem)).add ((cU.add (both ρ.b.convex.1)).const_mul (c := 2 * Fintype.card ι) (by positivity))).congr fun _ => by dsimp; push_cast; ring
  · have each (i) : IsConvex ((2 : ℝ) • ρ.b.Z - exp s • |R.along.υ i|) := by
      obtain ⟨y, -, e⟩ := List.mem_map.1 ((ρ.mem_lineTestList serves pick).2 ⟨i, rfl⟩)
      refine ((y.long.const_mul zero_le_two).add (.of_unit y.unit)).congr fun q => ?_
      change 2 * (ρ.b.Z q - max (y.υ q) 0) + y.υ q = 2 * ρ.b.Z q - exp s * |R.along.υ i q|
      rw [← abs_of_pos (exp_pos s), ← abs_mul, show exp s * R.along.υ i q = y.υ q from congrFun e.symm q]
      generalize y.υ q = a, ρ.b.Z q = b; clear * -; grind
    exact (ρ.b.convex.2.add ((convex P).Convex.sum_mem (t := .univ) fun i _ => each i)).congr fun _ => by simp [Finset.mul_sum]; ring
  have T0 : 0 < T := by linarith
  have := cost_twist_constant_pos d (3 * d + 1 + 1); have := Scales.localNorm_pos (ρ.lineTestList pick)
  have tiny (c : ℝ) := Hall.Angles.Ordinary.small_mul c (div_pos ε0 four_pos)
  obtain ⟨⟨b₀, pos, one, t₁⟩, q, far⟩ := And.intro ((eventually_le_nhds one_pos).and (tiny (cost d (3 * d + 1 + 1) + c' * size + c * size))).exists_gt (exists_mem_Ico_zpow (y := 4) (exp_pos s) (by simp))
  obtain ⟨H₀, L, eq, tilts⟩ := tilts slow fast ⟨ν, ν0, cone_congr (add_mem (add_mem base (R.map.base.cone.smul_mem (exp_pos s).le (ends_mem R))) (R.map.base.cone.smul_mem ν0.le above))⟩
    τ τ0 tight deg apt size
  obtain ⟨j₁, tilts⟩ := tilts _ ⟨by positivity, far.1⟩
  obtain ⟨j₀, early, later⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (-q)).and (eventually_ge_atTop j₁)).exists
  obtain ⟨b, ⟨b0, b1⟩, j, hosts⟩ := hosts b₀ pos
  obtain ⟨ω, -, hosts⟩ := hosts apt (E.drop j₀) d₁
  obtain ⟨ε', pε, t₂⟩ := (tiny ((d + 1) * 2 ^ Fintype.card ι * c * 4 ^ Fintype.card ι / exp s ^ Fintype.card ι)).exists_gt
  obtain ⟨η₁, pη, tilts⟩ := tilts ε' pε
  obtain ⟨θ, pθ, t₃, round⟩ := ((tiny (c * size * (4 ^ Fintype.card ι * (Scales.localNorm (ρ.lineTestList pick) * cost d 1) + 2 * T))).and
    (Hall.Angles.Ordinary.small_mul (u.z.L * (c * size)) pη)).exists_gt
  obtain ⟨δ, pδ, sums⟩ := sums θ pθ
  obtain ⟨e, pe, t₄, fine⟩ := ((tiny T).and (eventually_le_nhds (mul_pos pδ (NNReal.coe_pos.2 size0)))).exists_gt
  obtain ⟨η, η0, tilts⟩ := tilts e pe
  obtain ⟨_, _, narrow, ⟨S⟩⟩ := hosts η η0
  suffices ∃ i, |((E.drop j₀).drop j).value (ρ.lineTestList pick) (3 * d + 1 + 1) i| ≤ γ * (a + error (ρ.lineTestList pick).length x) + ε from this.elim fun i h => ⟨i + j + j₀, h⟩
  obtain ⟨n', broad⟩ : ∃ n' : ℕ → ℕ, ∀ i, (4 : ℝ) ^ n' i = 4 ^ q * 4 ^ ((E.drop j₀).drop j).n i := ⟨fun i => (q + E.n (i + j + j₀)).toNat, fun i => by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by have := E.late (i + j + j₀); clear * - this early; omega), zpow_add₀ four_ne_zero, zpow_natCast]; rfl⟩
  replace later (i) : j₁ ≤ ((E.drop j₀).drop j).n i := later.trans (le_add_self.trans (E.late _))
  generalize (E.drop j₀).drop j = E at S broad later ⊢
  have lower (i) : 4 ^ n' i ≤ exp s * 4 ^ E.n i := broad i ▸ mul_le_mul_of_nonneg_right far.1 (by positivity)
  have upper (i) : exp s * 4 ^ E.n i < 4 ^ (n' i + 1) := by
    rw [pow_succ, broad, mul_right_comm, ← zpow_add_one₀ four_ne_zero]; exact mul_lt_mul_of_pos_right far.2 (by positivity)
  have grows := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))
  obtain ⟨n, tilts, n0, slope, fraction⟩ := ((tilts narrow S ⟨by positivity, (div_le_one T0).2 (by linarith)⟩ n' broad later).and_eventually ((eventually_ne_atTop 0).and
    ((eventually_all.2 fun i => grows.eventually_ge_atTop (R.along.slope H.1 i)).and (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop grows).eventually_le_const pδ)))).exists
  obtain ⟨i, tilts, late⟩ := (tilts.and_eventually ((E.tendsto.const_mul_atTop (exp_pos s)).eventually_ge_atTop (4 ^ (n + d + 1)))).exists
  have same : error (ρ.lineTestList pick).length x = y.error (ρ.lineTestList pick) := .trans (by cases x <;> rfl) widens.error.symm
  have up : 0 ≤ y.error (ρ.lineTestList pick) := same ▸ error_nonneg _ x
  have key := tilts.le widens fast slow (Set.forall_mem_image.2 fun v m => ⟨congrArg (τ • ·) (sub v m).2.2, tight v m⟩)
    deg sums ⟨c0, pθ.le, exp_pos _, T0, b0.le, a0, pε.le, up⟩ eq ⟨fun V => works _ V.R, core, inside, 1, (convex P).polar H, .polar,
    (apt.above.1.add ρ.b.convex.1).congr fun q => by change _ = H.1 q - _; dsimp; ring, le_rfl,
    fun y _ => (((apt.above.1.add ρ.b.convex.1).add ρ.above.1).add y.long).congr fun q => by change _ = H.1 q - 1 * (y.υ ⊔ 0) q; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
    (close _ ((apt.alike E deg i).mem_iff.1 d₂)) len (fun y m => (ρ.mem_lineTestList serves pick).1 (List.mem_map_of_mem m)) ρ.above.1 ⟨⟨K1, l₁⟩, l₃⟩
    ⟨n0, slope, fraction, Nat.lt_of_succ_lt_succ ((pow_lt_pow_iff_right₀ (by simp)).1 (late.trans_lt (upper i)))⟩ ⟨lower i, (upper i).le.trans (pow_succ' ..).le⟩ fine (by linarith only [round])
  refine ⟨i, (S.value_le T0 b0.le i).trans ?_⟩
  rw [len, show T * (e + c' * (b / T * size)) = T * e + c' * size * b by field_simp] at key
  rw [same]
  have more := mul_le_mul_of_nonneg_left b1 (show 0 ≤ cost d (3 * d + 1 + 1) + c' * size + c * size by positivity)
  have main := mul_le_mul_of_nonneg_right γ₁ a0; have rest := mul_le_mul_of_nonneg_right γ₂ up
  simp only [div_eq_mul_inv _ (exp _ ^ _)] at key t₂
  linarith only [key, t₁, t₂, t₃, t₄, more, main, rest]

end FormsAsCovers.Summit.Far.Short
