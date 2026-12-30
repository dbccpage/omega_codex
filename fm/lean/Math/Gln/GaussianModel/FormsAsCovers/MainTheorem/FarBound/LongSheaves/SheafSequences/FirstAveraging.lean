import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.AveragingLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.SecondQuotientCorners
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.SecondEstimates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.Existence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.ShiftedTests

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal
open Subquotient₃ (ScaledKernel Spot)
open Second (native second)
open _root_.FormsAsCovers.Summit.Transport (cost cost_twist_constant_pos)
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _
local notation "𝐩" => Tests.Space.polar

section
variable {P I J : Type} [Divisors P] {d k N : ℕ} [NeZero d] {X : Summit.Model P d} {H h : (convex P).Convex} {B : Diagonal.Base X} {l : Filter I} {A : Native X} {δ δ' x t : ℝ}
  {m m' η η' ζ ζ' : ℝ≥0} {Γ Z : Deg h → A.Sub} {T : PartialClassEmbedding.Test (X.self.all.axes h)} {g : J → Deg h}

theorem vol_mono {u v : P → ℝ} (a : IsConvex u) (b : IsConvex v) (le : u ≤ v) : X.vol u ≤ X.vol v := (Model.Effective.of_nonneg (X := X) (sub_nonneg.2 le)).vol_le a b

theorem tame_worse (k : A.Tame T N δ m η Z x) (up : 0 ≤ h.1) (a : δ' ≤ δ) (b : m ≤ m') (c : η ≤ η') : A.Tame T N δ' m' η' Z x :=
  ⟨k.toLattice, k.fair.mono le_rfl c, k.has.mono le_rfl c, fun n o => (Gauge.mono_left _ (k.mono (smul_le_smul_of_nonneg_right (add_le_add le_rfl a) up))).trans
    ((k.margin n o).trans (ENNReal.coe_le_coe.2 c)), k.bounded.trans (ENNReal.coe_le_coe.2 b)⟩

theorem quotient_worse (k : A.Quotient T g N δ m η ζ Γ Z x) (up : 0 ≤ h.1) (a : δ' ≤ δ) (b : m ≤ m') (c : η ≤ η') (e : ζ ≤ ζ') : A.Quotient T g N δ' m' η' ζ' Γ Z x :=
  ⟨k.tame.imp fun _ => .imp (tame_worse · up a b c) (tame_worse · up a b c), k.le, k.kills, fun n o => (k.size n o).trans (ENNReal.coe_le_coe.2 e)⟩

theorem isShift_of_isPlain (plain : T.IsPlain ∧ T.γ = 𝐩 h) (n : ℕ) : Second.IsShift (T.forwardShiftedTest n) T (cost d n) n :=
  ⟨⟨{ plain.1 with }, plain.2⟩, plain, rfl, fun χ => by rw [(T.isShiftedMultiple_shift n).eq, mul_inv_cancel_left₀ (cost_twist_constant_pos ..).ne']; rfl⟩

theorem exists_mass [l.NeBot] {p : I → ℝ≥0 → Prop} (pos : 0 < m) (h : ∀ᶠ i in l, ∃ μ ∈ Set.Icc m m', p i μ) : ∃ a > 0, ∃ᶠ i in l, ∃ μ ∈ Set.Icc a (2 * a), p i μ := by
  obtain ⟨N, top⟩ := pow_unbounded_of_one_lt (m' / m) one_lt_two
  obtain ⟨n, -, k⟩ := (Finset.range N).frequently_exists.1 <| h.frequently.mono (q := fun i => ∃ n ∈ Finset.range N, ∃ μ ∈ Set.Icc (2 ^ n * m) (2 * (2 ^ n * m)), p i μ) fun i ⟨μ, o, k⟩ =>
    (exists_nat_pow_near ((one_le_div pos).2 o.1) one_lt_two).imp fun n ⟨a, b⟩ => ⟨Finset.mem_range.2 ((pow_lt_pow_iff_right₀ one_lt_two).1 (a.trans_lt (lt_of_le_of_lt (by grw [o.2]) top))),
      μ, ⟨(le_div_iff₀ pos).1 a, ((div_le_iff₀ pos).1 b.le).trans_eq (by ring)⟩, k⟩
  exact ⟨_, by positivity, k⟩

variable {S : Diagonal.Scales J B H.1 l} (Q : LatticeQuotientFamily S)

structure LatticeQuotientFamily.Free (n : ℕ) (m : ℝ≥0) where
  Γ (i : I) : (P → ℝ) → (Q.A i).Sub
  ρ : I → ℝ
  faithful (i : I) : Boxes.Faithful (Q.L i)
  free (i : I) : Boxes.IsFree (Q.A i) (Γ i) (ρ i)
  koszul (i : I) : Second.IsKoszul (Q.A i) (Γ i)
  size (i : I) : ρ i * X.vol (S.h i) ∈ Set.Icc 1 (m : ℝ)
  eq (i D) : Q.Γ i D = Γ i ↑(D + (n : ℝ) • 𝐩 (S.h i))

namespace LatticeQuotientFamily.Free
variable {Q} {n : ℕ} {U D : P → ℝ} (F : Q.Free n m) (large : IsLarge H.1)
include large

theorem large_at (i) {c : ℝ} (one : 1 ≤ c) : IsLarge (c • (S.h i).1) :=
  have le := (le_add_of_nonneg_right (S.up i)).trans (S.eq i).ge
  large.imp fun _ l => ⟨l.1, l.2.trans (smul_le_smul_of_nonneg_left (le.trans (le_smul_of_one_le_left (large.nonneg.trans le) one)) l.1.le)⟩

theorem areFree (late : d + 3 ≤ n) (cv : IsConvex U) : Second.AreFree S Q.L F.Γ F.ρ (fun i => (d + n : ℝ) • (S.h i).1) fun i => U + (2 * d : ℝ) • (S.E i).1 := by
  rify at late; have d0 := d.cast_nonneg (α := ℝ)
  have origin (i) : IsConvex (U + (2 * d : ℝ) • (S.E i).1) := Divisors.add_mem cv (Divisors.smul_mem (by positivity) (B.convex (S.E i).2))
  obtain ⟨c, c0, le⟩ := ((eventually_ge_atTop 0).and (large.eventually_le cv)).exists
  refine ⟨F.faithful, F.free, F.koszul, fun i => Boxes.isConvex_congr (Boxes.isConvex_smul (S.h i).2 (n - (d + 3)) (sub_nonneg.2 late)), fun i => large_at large i (by linarith), origin,
    fun k => ⟨(d + n + c + 2 * d + k : ℝ) ^ d * m, .of_forall fun i => ?_⟩⟩
  have := (F.free i).pos
  grw [← (F.size i).2, mul_left_comm, ← X.vol_smul (S.h i).2 (by positivity)]; gcongr
  refine vol_mono (Boxes.isConvex_add₂ (Boxes.isConvex_add₂ (Boxes.isConvex_smul (S.h i).2 _) (origin i)) (Boxes.isConvex_nsmul (S.h i).2 k)) (Boxes.isConvex_smul (S.h i).2 _) ?_
  grw [le]; exact (le_add_of_nonneg_right (add_nonneg (smul_nonneg c0 (S.up i)) (nsmul_nonneg large.nonneg (2 * d)))).trans_eq (by rw [S.eq]; module)

theorem eventually_traded {wide β F₀ 𝔅 a₀ α} {κ : Diagonal.Kernel B wide β F₀} {f : ScaledKernel κ t} (late : d + 3 ≤ n) (cv : IsConvex U) (sound : Second.IsSound a₀ f H) (spans : B.Spans 𝔅 wide)
    (nonneg : ∀ E ∈ B.cone, 0 ≤ E) (high : a₀ ≤ α) (pos : 0 < η) (o K : ℕ) : ∀ᶠ i in l, ∀ γ ∈ B.cone, (K : ℝ) • (S.E i).1 - γ ∈ B.cone →
      letI a i := (d + n : ℝ) • (S.h i).1; letI O i := U + (2 * d : ℝ) • (S.E i).1
      𝔤 (Second.cover f (Q.L i).host (t • α • H.1) ((Q.L i).hull (F.Γ i (a i)) ((o : ℝ) • (S.E i).1 + γ + O i)))
        (Second.cover f (Q.L i).host (t • α • H.1 + t • γ) (Second.lower o S Q.L F.Γ a O i ((1 : ℝ) • H.1))) ≤ η := by
  have k := F.areFree large late cv
  obtain ⟨M, bound⟩ := k.bound (o + K)
  filter_upwards [bound, S.deep.eventually (eventually_trades (Real.toNNReal M) sound spans nonneg one_pos high pos)] with i bound trades γ mem less
  have := F.faithful i; have same := k.closure_eq (o := o) large i (B.convex mem)
  have nef := Boxes.isConvex_add₂ (Boxes.isConvex_add₂ (Boxes.isConvex_smul (B.convex (S.E i).2) o) (B.convex mem)) (k.origin i); have first := Boxes.isConvex_smul (S.h i).2 (d + n)
  rw [Second.lower, ← add_assoc _ _ γ] at same
  refine (Gauge.triangle ..).trans ((add_le_add (Second.cover_null ((Gauge.le_closure_iff _).1 ((Gauge.le_closure ..).trans same.le))).le
    (trades (Q.L i) _ (Boxes.isConvex_congr (k.less i (2 * d + 1) le_rfl o) (by rw [S.eq]; module)) mem ?_).2.2).trans (zero_add _).le)
  rw [← Gauge.closure_left, ← same, Second.closure_hull (F.free i) _ first (k.large i) nef, Gauge.closure_left,
    Boxes.Faithful.size le_rfl ((F.free i).full _) ((F.free i).size (Boxes.isConvex_add₂ first nef) ▸ ENNReal.ofReal_ne_top), (F.free i).size (Boxes.isConvex_add₂ first nef)]
  exact ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_left (vol_mono (Boxes.isConvex_add₂ first nef) (Boxes.isConvex_add₂ (Boxes.isConvex_add₂ first (k.origin i))
    (Boxes.isConvex_nsmul (S.h i).2 _)) ((le_add_of_nonneg_right (add_nonneg (nonneg _ less) (nsmul_nonneg large.nonneg (o + K)))).trans_eq (by rw [S.eq]; module))) (F.free i).pos.le) bound)

omit large

theorem top (up : ∀ i j, 0 ≤ (S.g i j).1) (i D) : Q.W U true i D = (Q.L i).hull (F.Γ i ((d + n : ℝ) • (S.h i).1)) (D + (U + (2 * d : ℝ) • (S.E i).1)) :=
  (Second.lattice_self _ (up i) _).trans (by rw [F.eq]; congr 2; change d • (S.h i).1 + (n : ℝ) • (S.h i).1 = _; module)

include F in
theorem one_le (i) : 1 ≤ Native.lengths (Q.Γ i) 0 := by
  have d1 : (1 : ℝ) ≤ d := mod_cast NeZero.pos d
  rw [Native.lengths, F.eq, ← add_smul, Submodule.coe_smul, show (𝐩 (S.h i)).1 = S.h i from rfl, (F.free i).size (Boxes.isConvex_smul (S.h i).2 _), X.vol_smul (S.h i).2 (by positivity), mul_left_comm]
  exact Real.one_le_toNNReal.2 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by push_cast; linarith [n.cast_nonneg (α := ℝ)])) (F.size i).1)

end LatticeQuotientFamily.Free

variable {Q} {i : I} {c : Numbers P} {U : P → ℝ}

theorem behind_mem (nonneg : ∀ E ∈ B.cone, 0 ≤ E) (up : 0 ≤ H.1) {γ : Deg (S.h i)} (mem : γ.1 ∈ B.cone ∧ (N : ℝ) • (S.E i).1 - γ ∈ B.cone) (o : ℕ) : behind o γ ∈ window S (o + N) i := by
  have eq : (o + N) • (S.h i).1 - (behind o γ).1 = (o + N) • H.1 + ((N : ℝ) • (S.E i).1 - γ) := by rw [val_behind]; generalize γ.1 = u; rw [S.eq]; module
  exact ⟨⟨Set.mem_of_eq_of_mem (s := {u | IsConvex u}) (val_behind ..) (B.convex (add_mem (B.cone.smul_mem o.cast_nonneg (S.E i).2) mem.1)),
    Set.mem_of_eq_of_mem (s := {u | IsConvex u}) eq (Boxes.isConvex_add₂ (Boxes.isConvex_nsmul H.2 _) (B.convex mem.2))⟩, sub_nonneg.1 (eq ▸ add_nonneg (nsmul_nonneg up _) (nonneg _ mem.2))⟩

variable {wide : ℕ → Set (GaussianFoundations.Laurent.UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {f : ScaledKernel κ t}

theorem First.part_earlier (F : First i Q f) (s k : ℕ) (j D) : F.part (s + k) j (D - k • 𝐩 (S.h i)) = F.part s j D := by
  unfold First.part second Second.lattice
  rw [show D - k • 𝐩 (S.h i) + (s + k) • 𝐩 (S.h i) = D + s • 𝐩 (S.h i) by module]
  congr 2; change _ + t • (D.1 - k • (S.h i).1) = _; module

structure First.IsVeryRegularQuotient (F : First i Q f) (T : PartialClassEmbedding.Test (X.self.all.axes (S.h i))) (k N : ℕ) (δ : ℝ) (m η size : ℝ≥0) (x : ℝ) : Prop where
  quotient : (native f (Q.L i).host).Quotient T (S.g i) N δ m η size (F.part (d + 2 + k) true) (F.part (d + 2 + k) false) x
  early (j) : ∃ T x, T.IsPlain ∧ (native f (Q.L i).host).Tame T N δ m η (fun D => F.part (d + 2 + k) j (D - k • 𝐩 (S.h i))) x

end

set_option maxHeartbeats 1500000 in
theorem exists_firstBlur (d least : ℕ) [NeZero d] : ∃ o ≥ least, ∀ᶠ k : ℕ in atTop, ∀ k₂ N₂ : ℕ, ∀ᶠ K : ℕ in atTop, ∃ (N N₁ : ℕ) (C C₁ : ℝ≥0), 0 < N ∧
    ∀ {P : Type} (J α : Type) [Divisors P] [Nonempty P] [Fintype J] [Fintype α] {X : Summit.Model P d} {H : (convex P).Convex}, IsLarge H.1 →
    ∀ᶠ A : ℝ≥0 in atTop, ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ m, ∀ η > 0, ∀ η' ≥ C * η, ∀ y ≥ C * η', ∀ z ∈ Set.Ico (A * y) 1,
    ∀ᶠ δ₁ : ℝ in 𝓝[>] 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ ε > 0, ∀ {I : Type} [Countable I] {B : Diagonal.Base X} {l : Filter I} [l.NeBot] {wide β a} (S : Diagonal.Scales J B H.1 l),
    letI n := 3 * d + (d + 2 + k₂) + o; Suited wide β (S.forwardShiftedScales n) N ε 2 a K → (∀ E ∈ B.cone, 0 ≤ E) → ∃ U, IsConvex U ∧ (2 * d : ℝ) • H.1 ≤ U ∧
    ∀ (Q : LatticeQuotientFamily (S.forwardShiftedScales n)) {size s m'}, Q.AreVeryRegular k N δ m η size → Q.Free s m' → d + 3 ≤ s → ∃ 𝓣 : Finset ((P → ℝ) × ℝ), (∀ a ∈ 𝓣, IsConvex a.1 ∧ 0 < a.2) ∧
    ∀ {F₀} (κ : Diagonal.Kernel B wide β F₀), IsCell F₀ β → (∀ a ∈ 𝓣, κ.C.EventuallyExchanges a.1 a.2) → ∃ (μ₁ : ℝ≥0) (θ₁ ν₁ : ℝ) (U₁ : _),
    letI c : Numbers P := ⟨N₁, 8 * (o + K), C₁, m + 2 * y, η', μ₁, δ₁, θ₁, ν₁, U₁⟩; (∀ᶠ i in l, Q.Stand c U (o + K) m (C * η) i) ∧
    ∀ᶠ t in atTop, ∀ f : ScaledKernel κ t, Second.IsSound least f H → ∀ (γ : α → ∀ i, Deg (S.h i)) (Δ : α → ∀ i, (Q.L i).host.Sub),
      (∀ g i, (γ g i).1 ∈ B.cone ∧ (K : ℝ) • (S.E i).1 - γ g i ∈ B.cone) → ∃ μ > (0 : ℝ≥0), ∃ m₂, ∃ δ₂ ∈ Set.Ioc 0 1, ∃ᶠ i in l, ∃ F : First i Q f,
        (F.o = o ∧ F.K = K ∧ F.θ = θ ∧ F.m = m ∧ F.y = y ∧ F.e = μ * z ∧ F.U = U ∧ F.c = c ∧ F.𝒞 = .range (γ · i)) ∧ F.p.RuleLiesOnSites (.range GaussianFoundations.TestsBoundedBy.odd) ∧
        F.Z₀ = (Q.L i).hull (Q.Γ i ((1 - s : ℝ) • 𝐩 (S.h i))) ((d + s - 1 : ℝ) • (S.h i).1 + U + (2 * d + o : ℝ) • (S.E i).1) ∧
        (∀ g, c.IsTop (Q.L i) (dom S i) m y (Δ g i) → c.Gauges f (Q.L i) (dom S i) F.p y (Δ g i)) ∧ ∃ μ' ∈ Set.Icc μ (2 * μ), ∃ x,
          F.IsVeryRegularQuotient (S.T i) k₂ N₂ δ₂ m₂ (μ * (C * z)) (μ * (2 * size + 4)) x ∧ |x - μ' * (cost d n * Q.y i)| ≤ μ * (C * (z + a * size)) := by
  classical
  obtain ⟨N₀, o, c₀, ⟨c0, high⟩, gauged⟩ := exists_gauged d least id
  refine ⟨o, high, gauged.mono fun k gauged k₂ N₂ => ?_⟩
  obtain ⟨⟨R₁, A₁, main⟩, R₂, A₂, early⟩ := And.intro (Second.exists_second d N₂ N₀ (s := d + 2 + k₂) le_self_add) (Second.exists_second d N₂ N₀ (s := d + 2) le_rfl)
  generalize en : 3 * d + (d + 2 + k₂) + o = n
  filter_upwards [eventually_gt_atTop (N₀ + n + (R₁ + R₂))] with K far
  obtain ⟨N, N₁, C₀, C₁, pN, gauged⟩ := gauged K (by omega)
  have dear := cost_twist_constant_pos d n
  obtain ⟨C, ⟨l₀, l₁⟩, l₂⟩ := (((eventually_ge_atTop (C₀ + 1)).and (eventually_ge_atTop (2 * (A₁ + A₂)))).and
    ((NNReal.tendsto_coe_atTop.2 tendsto_id).eventually_ge_atTop (2 * A₁ * (1 + cost d n * c₀) + 4 * cost d n * C₀ : ℝ))).exists
  have more : C₀ ≤ C := le_self_add.trans l₀; have C1 : 1 ≤ C := le_add_self.trans l₀
  refine ⟨N, N₁, C, C₁, pN, fun {P} J α _ _ _ _ {X H} large => ?_⟩
  obtain ⟨count, ec⟩ : ∃ c : ℝ≥0, Fintype.card (Option (α × Fin (8 * K + 1) ⊕ Fin (K + 1)) × Option J) = c := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop (2 * (count + C₁ * (4 * C₁ + 3))), eventually_ge_atTop (6 * (6 + 9 * C₁) * (4 * C₁ + 2)), eventually_ge_atTop 1]
    with A a₁ a₂ a₃ δ pδ m η pη η' first y second z third
  have less := (le_mul_of_one_le_left' C1).trans second; have error := (mul_le_mul_left more η).trans first
  have tiny : η ≤ z := ((le_mul_of_one_le_left' C1).trans first).trans (less.trans ((le_mul_of_one_le_left' a₃).trans third.1))
  filter_upwards [gauged J (X := X) large δ pδ m η pη η' error y ((mul_le_mul_left more η').trans second), eventually_mem_nhdsWithin] with δ₁ gauged (p₁ : 0 < δ₁)
  filter_upwards [gauged, Ioc_mem_nhdsGT (show 0 < δ₁ / 16 / 8 by positivity), Ioc_mem_nhdsGT one_pos] with θ gauged pθ one
  refine gauged.imp fun ε => .imp_right fun gauged I _ B l _ wide β a S suited nonneg => (gauged _ suited).imp fun U ⟨cU, above, gauged⟩ => ⟨cU, above, fun Q size s m' late free shift => ?_⟩
  refine (gauged Q late).imp fun 𝓣 => .imp_right fun gauged F₀ κ cell trades => ?_
  obtain ⟨μ₁, θ₁, ν₁, U₁, half, stand, μ₀, pμ, gauged⟩ := gauged κ cell κ.plain.agree trades
  obtain ⟨ν, pν, gauged⟩ := gauged (α ⊕ α) 1 one_pos
  refine ⟨μ₁, θ₁, ν₁, U₁, stand.mono fun i k j _ u v => (k j u v).imp (·.weaken le_rfl (mul_le_mul_left more η)) (·.mono (mul_le_mul_left more η)), ?_⟩
  filter_upwards [gauged, eventually_gt_atTop 0, (tendsto_id.atTop_mul_const (half_pos pθ.1)).eventually (large.eventually_le X.isConvex_first)] with t gauged t0 long f sound γ Δ base
  obtain ⟨_, spans⟩ := suited.spans
  have areFree := free.areFree large shift cU; have top := free.top (U := U) (suited.killers · · |>.1)
  replace high (j : ℕ) : (least : ℝ) ≤ o + θ + j / 8 := by rify at high; linarith only [high, pθ.1, j.cast_nonneg (α := ℝ)]
  let x : α × Fin (8 * K + 1) ⊕ Fin (K + 1) → Spot ((S.forwardShiftedScales n).limit Q.L) K o θ := Sum.elim
    (fun g => slowSpot _ o large.nonneg pθ.1.le (div_eight_mem_Icc g.2.is_le) (γ g.1 · |>.1) fun i => ⟨(base g.1 i).1, (base g.1 i).2, sub_nonneg.1 (nonneg _ (base g.1 i).2)⟩)
    fun j => slowSpot _ o large.nonneg pθ.1.le ⟨j.1.cast_nonneg, Nat.cast_le.2 j.is_le⟩ (j.1 • S.E · |>.1) (Second.raySpot (δ := 0) o ((S.forwardShiftedScales n).limit Q.L) H.2 large.nonneg S.up ⟨le_rfl, o.cast_nonneg⟩ j.is_le).base
  have inside (j : ℝ) : t • (o + θ + j : ℝ) • H.1 ∈ Set.Icc ((t * (o + j + θ / 2)) • H.1) ((t * (o + j + θ)) • H.1) := by
    rw [smul_smul]; constructor <;> exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [pθ.1]) t0.le) large.nonneg
  let c : Numbers P := ⟨N₁, 8 * (o + K), C₁, m + 2 * y, η', μ₁, δ₁, θ₁, ν₁, U₁⟩
  have ray (j) (le : j ≤ K) : ∃ g, Second.IsOnRay j t (x g) :=
    ⟨.inr ⟨j, by omega⟩, Nat.cast_smul_eq_nsmul .., rfl, mem_degrees (up := large.nonneg) (pos := pθ.1.le) (le := ⟨j.cast_nonneg, Nat.cast_le.2 le⟩) long (inside j)⟩
  obtain ⟨_, r, -, odd, rules, gauged⟩ := gauged f x (Sum.elim (fun g i => Q.W U true i (behind (S := S.forwardShiftedScales n) o (γ g i))) Δ)
    fun g i => nonneg _ ((x g).base i).1
  obtain ⟨μ, pos, often⟩ := exists_mass (m' := μ₀⁻¹) pμ <| gauged.mono fun i k =>
    let ⟨gauges, μ, range, k⟩ := k .one (κ.C.mono pν.le le_rfl κ.C.empty); Exists.intro μ (And.intro range (And.intro gauges k))
  have pe := mul_pos pos (pη.trans_le tiny)
  obtain ⟨m₁, δ', pδ', main⟩ := main (J' := J) (W := Q.W U) x sound spans nonneg areFree top (by simpa using high 0) (by omega) (fun j _ => ray j (by omega)) pe
  obtain ⟨m₂, δ'', pδ'', early⟩ := early (J' := J) (W := Q.W U) x sound spans nonneg areFree top (by simpa using high 0) (by omega) (fun j _ => ray j (by omega)) pe
  refine ⟨μ, pos, m₁ + m₂, δ' ⊓ δ'', ⟨lt_min pδ'.1 pδ''.1, inf_le_left.trans pδ'.2⟩, often.mp ?_⟩
  filter_upwards [main, early, stand, (Set.finite_Iic (8 * K)).eventually_all.2 fun j _ => free.eventually_traded large shift cU sound spans nonneg (high j) pe o K]
    with i main early stand trade
  rintro ⟨μ', range, gauges, e, small, σ, close, compare, M, _, v, spots, ripe, scores, score⟩
  rw [ec] at small; replace small := small.trans (mul_le_mul_right (error.trans less) _)
  replace compare := compare.resolve_right fun k => third.2.not_ge (by grw [free.one_le i, k, small, ← third.1, ← a₁]; exact le_of_eq (by ring))
  have le : μ' * e ≤ μ * z := by grw [range.2, small, ← third.1, ← a₁, ← le_self_add (a := count)]; exact le_of_eq (by ring)
  have on := Pairing.Rule.RuleLiesOnSites.one.mul ((rules i).1.mono odd); have up := (Second.AreFree.polar (S := S) large i).nonneg; have killers (j) := (suited.killers i j).1
  obtain ⟨w, quotient, near⟩ := main on spots (ζ := μ' * size) ripe scores c0 killers ((congrArg (Second.IsShift ((S.T i).forwardShiftedTest n) (S.T i) (cost d n)) en).mpr (isShift_of_isPlain (S.plain i) n))
  obtain ⟨_, before, -⟩ := early on spots (ζ := μ' * size) ripe scores c0 killers (Second.isShift ((S.forwardShiftedScales n).T i) (3 * d + (d + 2) + o) ((S.forwardShiftedScales n).plain i)).1
  have worse {b} (l : b ≤ A₁ + A₂) : b * (μ' * e + μ * z) ≤ μ * (C * z) := by grw [l, le, ← l₁]; exact le_of_eq (by ring)
  let F : First i Q f := ⟨o, K, θ, m, y, μ * z, U, c, 1 * r i, M, Second.lower o (S.forwardShiftedScales n) Q.L free.Γ (fun i => (d + s : ℝ) • (S.h i).1) (fun i => U + (2 * d : ℝ) • (S.E i).1) i ((1 : ℝ) • H.1),
    .range (γ · i), ⟨t0.le, rfl, by change 2 * θ₁ ≤ θ; linarith only [half, pθ.1], (le_div_iff₀' (by simp)).1 pθ.2, by
      change _ * (μ₁ * _) ≤ _; grw [compare, range.2, ← third.1, ← a₂]; exact le_of_eq (by dsimp only [c]; ring)⟩,
    ⟨(late.quotient i).le, fun _ => by obtain ⟨_, L, rfl, -⟩ := spots.saturated; exact L.sub_le _ _⟩, fun j _ u v => (stand j u v).imp (·.weaken le_rfl (error.trans less)) (·.mono (error.trans less)),
    Set.forall_mem_range.2 fun g => have w := behind_mem (S := S.forwardShiftedScales n) nonneg large.nonneg (base g i) o; have k := stand true w.1 w.2
      ⟨w, gauges (.inl g) ⟨_, k.1.weaken le_rfl error, k.2.keeps, (k.2.mono (error.trans less)).under⟩⟩,
    fun j => Set.forall_mem_range.2 fun g k l => by
      have row := spots.row j (.inl (g, ⟨k, Nat.lt_succ_of_le l⟩)) ((k : ℝ) • fibre (S.forwardShiftedScales n) i + γ g i) (congrArg (· + (γ g i).1) (smul_smul (k : ℝ) 8⁻¹ H.1)) _
        (mem_degrees (up := large.nonneg) (pos := pθ.1.le) (le := div_eight_mem_Icc l) long (inside (k / 8)))
      rw [val_behind]; exact ⟨row.1, Wide.worse row.2 le⟩,
    Set.forall_mem_range.2 fun g j l => by rw [top, val_behind]; exact trade j l _ (base g i).1 (base g i).2⟩
  refine ⟨F, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, on, congrArg₂ (Q.L i).hull ((free.eq ..).trans
    (congrArg (free.Γ i) (show (1 - s : ℝ) • (S.h i).1 + (s : ℝ) • (S.h i).1 = (S.h i).1 by module))).symm (by dsimp only; module), (gauges <| .inr ·), μ', range, w,
    ⟨quotient_worse quotient up inf_le_left le_self_add (worse le_self_add) (by grw [le, range.2, third.2.le]; exact le_of_eq (by ring)), fun j => ?_⟩, ?_⟩
  · obtain ⟨_, u, v⟩ := (quotient_worse before up (inf_le_right (a := δ')) (le_add_self (b := m₁)) (worse le_add_self) le_rfl).tame
    simp only [F.part_earlier]
    cases j; exacts [⟨_, _, (Second.isShift ((S.forwardShiftedScales n).T i) (3 * d + (d + 2) + o) ((S.forwardShiftedScales n).plain i)).1.new.1, v⟩, ⟨_, _, (Second.isShift ((S.forwardShiftedScales n).T i) (3 * d + (d + 2) + o) ((S.forwardShiftedScales n).plain i)).1.new.1, u⟩]
  have a0 := suited.deep.1; have twice : (μ' : ℝ) ≤ 2 * μ := range.2; dsimp only [id] at l₂
  replace score : |v - μ' * Q.y i| ≤ 2 * μ * (2 * C₀ * (z + a * size)) := score.trans (by grw [close, twice, tiny])
  replace near : |w - cost d n * v| ≤ A₁ * (1 + cost d n * c₀) * (2 * (μ * (z + a * size))) := near.trans (by
    rw [abs_of_pos dear]; grw [le, ← le_add_of_nonneg_right (a := (z : ℝ)) (show 0 ≤ a * size by positivity)]; push_cast; rw [two_mul])
  grw [abs_sub_le _ (cost d n * v), near, mul_left_comm (μ' : ℝ), ← mul_sub, abs_mul, abs_of_pos dear, score, ← l₂]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Far.Slow
