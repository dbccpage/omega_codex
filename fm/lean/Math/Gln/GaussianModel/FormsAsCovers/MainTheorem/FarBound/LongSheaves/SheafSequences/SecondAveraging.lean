import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.RowCornerMeasure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.CornerLattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.AveragingLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.IteratedAveraging.NegligibleCovers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.Existence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.LowAndWideClasses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.CornerRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Tilts.PointCharts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Tilts.SequenceLevels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open Filter Topology GaussianFoundations GaussianFoundations.Laurent
open Grand.Limit (Divisors IsConvex majorant)
open Subquotient₃ (Script Sheet ScaledKernel)
open Boxes (isConvex_add₂ isConvex_smul isConvex_congr)
open FormsAsCovers.Bound.Flat (Values)
open GenericFibreTheory.Rational (Spaces)
open scoped NNReal

variable {G : Main.Given} {C : Main.Choices G} {P P₀ α ι I J : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : Fibres.FactorWithLines C.pr C.total X} {H₀ : (convex P₀).Convex} {H : (convex P).Convex}

def sheetAt {V : Type} [AddCommGroup V] {𝒱 : Values} [Module 𝒱.R V] {h} (π : Lined ι X₀ X) (M : Sheet V X h 𝒱) (k : π.lines.Fits H₀ h) (o : Deg h) : Sheet V X₀ H₀ 𝒱 :=
  { M.onCorner k o 0 with row := fun b => M.row (k.up b + o), sends := fun m => by simpa only [Sheet.onCorner, add_zero] using (M.onCorner k o 0).sends m }

theorem onCorner_zero {V : Type} [AddCommGroup V] {𝒱 : Values} [Module 𝒱.R V] {h} (π : Lined ι X₀ X) (M : Sheet V X h 𝒱) (k : π.lines.Fits H₀ h) (o) :
    M.onCorner k o 0 = sheetAt π M k o := by simp only [sheetAt, Sheet.onCorner, add_zero]

section
variable (R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det) (U : Line.Widths ι d₀ d) (k₂ : ℕ) (L : Line.Levels R.along.lines H₀ H) (n : ℕ)

set_option maxHeartbeats 1600000 in
def RoundingsHaveBoundedTest {cell} (T : R.Thin cell) {t : ℚ} (p : 0 < t) {β : Type} [Fintype β] [DecidableEq β] {list : Option β → _} (s : Script list R.lowering U.N ((t : ℝ) • L.fits.mid L.h) H.1)
    (row : ℤ → Fin (4 * U.N + 1)) (M : Diagonal.MatrixSequenceModule X) (Y : Subquotient₃.Block β → M.Sub) (Z Z' : M.Sub) (L₀ : Line.Levels R.along.lines H₀ H) (v : (Deg H → ℝ) → ℝ) (a A : ℝ) (m e : ℝ≥0) : Prop :=
  letI 𝓢 := (T.flowed p).scene M; letI g := L.fits.mid L.h; letI r := Wide.radius U.z
  ∀ ⦃rule M₀ M₁⦄ ⦃V : Type⦄ [AddCommGroup V] [Module (Subquotient₃.valuesOf 𝓢).R V] (S₀ S₁ : Sheet V X₀ H₀ (Subquotient₃.valuesOf 𝓢)), s.Finds 𝓢 rule (Y .main) Z e →
    Wide.IsMeasured (𝓢 := 𝓢) s (R.largeFlow p) Y Z' rule e M₀ row g (-(r + 2)) (2 * r + d₀ + 4) → (∀ ⦃x y⦄ (a : x ⟶ y), M₀.rank a = S₀.rank a) →
    (∀ (𝔹) [Transport.Same (X₀.self.all.axes H₀) 𝔹], 𝔹.h = g → ∀ j ∈ Finset.Icc 2 (2 * r + 2 : ℤ), Robustness.Ranks.koszulHomologyLength₃ 𝔹 S₀.mod.ground (j • g) ≤ e ∧ RamanujanBound.len (S₀.mod.obj (j • g)) ≤ m) →
    Wide.IsMeasured (𝓢 := 𝓢) s (R.largeFlow p) Y Z' rule e M₁ row (L.fits.mid L₀.h) 0 k₂ → (∀ ⦃x y⦄ (a : x ⟶ y), M₁.rank a = S₁.rank a) →
    ∀ {𝒰 : Ultrafilter (X.self.flat.Fn → X.self.Fn)} (F : Line.Power (Subquotient₃.valuesOf 𝓢).R 𝒰) ⦃Q x y⦄, L₀.IsRounded U.z n ((S₁.mod.free L₀.fits (U.z.period n)).map F.J) x y Q →
      U.z.L * y ≤ e → v Q.obj.chi ≤ a * m + A * e

set_option maxHeartbeats 1600000 in
def HasCornerTestBound (l : Filter I) {N : I → Diagonal.Native X} (M : ∀ i, (N i).Limit) (Y₀ Z₀ : ∀ i, (N i).Sub) (K : ∀ i, (M i).host.Sub) (L₀ : I → Line.Levels R.along.lines H₀ H)
    (v : I → (Deg H → ℝ) → ℝ) (a A : ℝ) : Prop := ∀ ⦃cell⦄ (T : R.Thin cell) ⦃t : ℚ⦄ (p : 0 < t) ⦃β : Type⦄ [Fintype β] [DecidableEq β] (list : Option β → _) (deg : ℝ), ∀ μ > (0 : ℝ), ∀ ε > 0,
  ∀ᶠ θ in 𝓝[>] 0, ∀ (s : Script list R.lowering U.N ((t : ℝ) • L.fits.mid L.h) H.1) ⦃O : ℝ⦄, d₀ + 1 ≤ O → (s.a = deg ∧ μ ≤ s.b.n * ‖s.b.e‖ ∧ ∀ v, μ ≤ ‖s.b.act v v 1‖) →
    s.Fits ((t : ℝ) • O • (L.fits.mid L.h).1) → s.IsTied (UltraPower.diag _) θ → ∃ (row : _) (Y : ∀ i, Subquotient₃.Block β → _) (Z' W : ∀ i, (M i).host.Sub),
      (∀ j : ℤ, |j| ≤ U.N → (row j : Fin _).1 = j + U.N) ∧ (∀ V ∈ [(Y · .main), (Y · .sub), W], Diagonal.Pairing.IsDeep (𝓢 := ((T.flowed p).scene <| M · |>.host)) l V) ∧
      ∀ᶠ i in l, (Y i .main = (M i).hull (Y₀ i) 0 ∧ (M i).host.Full (Y i .sub) ∧ (M i).lim (Z₀ i) ≤ Y i .sub ∧ Z' i ≤ W i ∧ Z' i ≤ K i) ∧ ∀ ⦃m e⦄, ε ≤ e → m / 2 ^ n ≤ e →
        RoundingsHaveBoundedTest R U k₂ L n T p s row (M i).host (Y i) ((M i).hull (Y₀ i) (0 + (s.a / t) • H.1)) (Z' i) (L₀ i) (v i) a A m e

end

structure LatticeQuotientFamily.IsRooted {B : Diagonal.Base X} {l : Filter I} {S : Diagonal.Scales J B H.1 l} (Q : LatticeQuotientFamily S) (c : Numbers P) (U : P → ℝ) (m y : ℝ≥0) (i : I) (𝒜 : Set (P → ℝ)) (b : P → ℝ)
    (Y₀ Z₀ : (Q.A i).Sub) (K Δ : (Q.L i).host.Sub) : Prop where
  top : c.IsTop (Q.L i) (dom S i) m y Δ
  estimated {wide β F₀ t θ z} {κ : Diagonal.Kernel B wide β F₀} {f : ScaledKernel κ t} {p} : c.Gauges f (Q.L i) (dom S i) p y Δ → c.loss y ≤ z → 0 ≤ t → θ ∈ Set.Icc (4 * c.θ) (c.δ / 16) →
    ∀ a ∈ 𝒜, ∀ n ≤ c.b, ∀ ⦃W⦄, (Q.L i).host.Full W → (Q.L i).lim Z₀ ≤ W → ∀ K' ≤ K, Estimated H θ f p z (Q.W U · i) a b n ((Q.L i).hull Y₀ 0) W K'

structure Angles {B : Diagonal.Base X} {l : Filter I} (S : Diagonal.Scales J B H.1 l) (π : Lined ι X₀ X) (H₀ : (convex P₀).Convex) (κ : Type) (least k K : ℕ) where
  u : κ → ℕ
  γ : κ → I → P → ℝ
  (A b : I → Deg H₀)
  off : κ → ∀ i, Deg (S.h i)
  range (g) : u g ∈ Set.Icc least K
  eq (g i) : (off g i).1 = (u g : ℝ) • H.1 + γ g i
  le (i) : ∀ j ≤ k, (j : ℝ) • (A i).1 ≤ (b i).1
  mem (g i) : ∀ a ∈ insert ((b i).1 ∘ π.fst) ((fun j : ℕ => (j : ℝ) • (A i).1 ∘ π.fst) '' .Iic k), γ g i + a ∈ B.cone ∧ (K : ℝ) • (S.E i).1 - (γ g i + a) ∈ B.cone

variable (X₀ turn w) in
set_option maxHeartbeats 2400000 in
theorem exists_secondBlur (U : Line.Widths ι d₀ d) {k₂} (short : 3 * Wide.radius U.z + d₀ + 6 ≤ U.N ∧ k₂ ≤ U.N) : ∃ (N₀ o : ℕ) (c₀ : ℝ), 0 ≤ c₀ ∧ ∀ᶠ late : ℕ in atTop, ∀ K₁, ∀ᶠ K in atTop,
    K₁ ≤ K ∧ ∃ (N' N₁ : ℕ) (C₀ : ℝ≥0), 0 < N' ∧ 1 ≤ C₀ ∧ ∀ (J κ : Type) [Fintype J] [Fintype κ], ∃ C₂ : ℝ≥0,
    ∀ {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det} {H₀ H} {L : Line.Levels R.along.lines H₀ H}, IsEighthOfPolarisation R.map.base H R.along.toLined (L.fits.mid L.h) →
    Diagonal.IsLarge (L.fits.mid L.h).1 → ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ m, ∀ η > 0, ∃ ε > 0, ∀ {I : Type} [Countable I] {l : Filter I} {cell b size} {n : ℕ} {a A : ℝ} {L₀ : I → Line.Levels R.along.lines H₀ H}
    {v : I → (Deg H → ℝ) → ℝ} {S : Diagonal.Scales J R.map.base H.1 l}
    (Q : LatticeQuotientFamily S) (x : Angles S R.along.toLined H₀ κ (U.N + d₀ + 1) U.N K₁) (q : ∀ i, R.along.lines.Fits H₀ (S.h i)), cell ∈ 𝓝 1 → Suited R.map.wide (R.cell cell) S N' ε 2 b →
    Q.AreVeryRegular late N' δ m η size → C₂ * η ≤ size → (∀ i, L.fits.mid (L₀ i).h = L.fits.mid L.h + x.A i) →
    (∀ ⦃c : Numbers P⦄ ⦃O y⦄, c.N = N₁ → c.b = 8 * (o + (K + d + 1)) → c.δ ∈ Set.Ioc 0 δ → m ≤ c.m → (2 ^ (d + 2) + 3) * (C₀ * η) ≤ c.η → (∀ᶠ i in l, c.Allow X (eighth H) (S.h i) y) →
      (∀ᶠ i in l, Q.Stand c O (o + (K + d + 1)) m (C₀ * η) i) → ∀ g, ∃ Y₀ Z₀ K' Δ, HasCornerTestBound R U k₂ L n l Q.L Y₀ Z₀ K' L₀ v a A ∧
        (∀ τ, ∃ m ω, Tendsto ω (𝓝 0) (𝓝 0) ∧ (S.limit Q.L).Rows R.map.wide τ m ω (Subquotient₃.family (S.limit Q.L) (fun i => (Q.L i).hull (Y₀ i)) 0)) ∧
        ∀ᶠ i in l, letI top u := (o : ℝ) • (S.E i).1 + (x.γ g i + u)
          Q.IsRooted c O m y i ((fun j : ℕ => top ((j : ℝ) • (x.A i).1 ∘ R.along.fst)) '' .Iic U.N) (top ((x.b i).1 ∘ R.along.fst)) (Y₀ i) (Z₀ i) (K' i) ((Δ : ∀ i, (Q.L i).host.Sub) i)) →
    ∀ᶠ i in l, ∃ (𝒱 : Values) (M : Line.SecMod 𝒱.R X (S.h i)) (s u : ℝ), ∃ μ > (0 : ℝ≥0), Subquotient₃.IsNearlyRegularOnWindow M (S.g i) (K + d + 1) (μ * (C₂ * η) : ℝ≥0) s (fun _ => μ * size) ∧
      Subquotient₃.HasApproximateTest M (S.T i) o N₀ c₀ (μ * (C₂ * η) : ℝ≥0) u ∧ |u - μ * Q.y i| ≤ μ * (C₂ * (η + b * size)) ∧
      ∀ g {𝒰 : Ultrafilter (X.self.flat.Fn → X.self.Fn)} (F : Line.Power 𝒱.R 𝒰) ⦃E y⦄ ⦃z : ℝ≥0⦄, (L₀ i).IsRounded U.z n (((M.rows (q i) (x.off g i)).free (L₀ i).fits (U.z.period n)).map F.J) y z E →
        v i E.obj.chi ≤ a * (C₀ * (μ * size) : ℝ≥0) + A * (μ * (C₂ * η) + C₀ * (μ * size) / 2 ^ n + U.z.L * z : ℝ≥0) := by
  classical
  have := Divisors.nonempty P
  obtain ⟨⟨N₀, o, c₀, ⟨c0, -⟩, gauged⟩, N₂, C₃, tiny⟩ := And.intro (exists_gauged d 0) (exists_small d)
  refine ⟨N₀, o, c₀, c0, gauged.mono fun late gauged K₁ => ?_⟩
  obtain ⟨C₄, fair⟩ := ((NNReal.tendsto_coe_atTop.2 tendsto_id).eventually (Global.exists_nearlyRegular_corner ι d₀ d (K₁ + U.N))).exists
  filter_upwards [fair, eventually_ge_atTop (N₀ + K₁ + U.N)] with K fair wide
  obtain ⟨N', N₁, C₅, C₁, pN, gauged⟩ := gauged (K + d + 1) (by omega)
  obtain ⟨C₀, ⟨l₄, l₅⟩, one⟩ := (((eventually_ge_atTop C₄).and (eventually_ge_atTop C₅)).and (eventually_ge_atTop 1)).exists
  refine ⟨by omega, N' + N₂, N₁, C₀, by omega, one, fun J κ _ _ => ?_⟩
  obtain ⟨E₁, e₁⟩ : ∃ c : ℝ≥0, Fintype.card (Option (κ × Bool × Fin (U.N + 1) × Bool) × Option J) * C₅ = c := ⟨_, rfl⟩
  obtain ⟨E₂, e₂⟩ : ∃ c : ℝ≥0, C₅ * ((2 ^ (d + 2) + 3) * C₀) = c := ⟨_, rfl⟩
  obtain ⟨E₃, ⟨a₁, a₂⟩, a₃⟩ := (((eventually_ge_atTop E₁).and (eventually_ge_atTop (3 * (6 + 9 * C₁) * (4 * C₁ + 2) * E₂))).and ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop (C₄ * E₁)).and (eventually_ge_atTop (2 * C₅ + C₃ * (2 * (E₁ + C₁ * (4 * C₁ + 3) * E₂) + 1)))))).exists
  refine ⟨32 * E₃, fun {R H₀ H L} h broad δ pδ m η pη => ?_⟩
  obtain ⟨δ₁, gauged, p₁⟩ := ((gauged J (X := X) h.large δ pδ m η pη ((2 ^ (d + 2) + 3) * (C₀ * η)) ((mul_le_mul_left l₅ η).trans (le_mul_of_one_le_left' (le_add_left (by simp))))
    (E₂ * η) (le_of_eq (by rw [← e₂]; ring))).and (Ioc_mem_nhdsGT pδ.1)).exists
  obtain ⟨θ, ⟨ε, ε0, gauged⟩, pθ⟩ := (gauged.and (Ioc_mem_nhdsGT (div_pos p₁.1 (show 0 < 16 by simp)))).exists
  refine ⟨ε, ε0, fun {I _ l cell b size n a A L₀ v S} Q x q near suited hosts less ray roots => ?_⟩
  have up (i) : 0 ≤ (S.h i).1 := S.eq i ▸ add_nonneg h.large.nonneg (S.up i)
  obtain ⟨O, -, -, gauged⟩ := gauged S (suited.mono pN le_self_add le_rfl)
  obtain ⟨𝓣, valid, gauged⟩ := gauged Q (size := size) ⟨fun i => (hosts.quotient i).shorten (up i) le_self_add, hosts.keeps,
    fun j i => (hosts.early j i).imp fun _ => .imp fun _ => .imp_right (·.shorten (up i) le_self_add)⟩
  obtain ⟨T, trades⟩ := R.exists_thin near (insert (X.first, 4⁻¹) (insert (majorant, 1) 𝓣))
    (by simp only [Finset.forall_mem_insert]; exact ⟨⟨X.isConvex_first, by simp⟩, ⟨Divisors.majorant_mem, one_pos⟩, valid⟩)
  simp only [Finset.forall_mem_insert] at trades
  obtain ⟨μ₁, θ₁, ν₁, U₁, half, stand, μ₀, pμ, gauged⟩ := gauged T.kernel (R.ready.isCell cell) T.kernel.plain.agree trades.2.2
  let c : Numbers P := ⟨N₁, 8 * (o + (K + d + 1)), C₁, m + 2 * (E₂ * η), (2 ^ (d + 2) + 3) * (C₀ * η), μ₁, δ₁, θ₁, ν₁, U₁⟩
  have rational {p : ℝ → Prop} (k : ∀ᶠ t in atTop, p t) : ∃ t : ℚ, 0 < t ∧ p t := ((eventually_gt_atTop (0 : ℚ)).and ((tendsto_ratCast_atTop_iff.2 tendsto_id).eventually k)).exists
  have allow : ∀ᶠ i in l, c.Allow X (eighth H) (S.h i) (E₂ * η) := by
    obtain ⟨ν, pν, k⟩ := gauged Unit 1 one_pos
    obtain ⟨t, t0, k⟩ := rational k
    obtain ⟨_, r, -, -, -, k⟩ := k (T.flowed t0) (ι := Empty) Empty.elim (fun _ _ => ⊥) (·.elim)
    filter_upwards [k, stand] with i k stand
    obtain ⟨regular, stand⟩ := stand true (a := 0) ⟨zero_mem _, by rw [sub_zero]; exact nsmul_mem (S := (convex P).Convex) (S.h i).2 _⟩ (nsmul_nonneg (up i) _)
    exact ((k .one (T.C.mono pν.le le_rfl T.C.empty)).1 () ⟨_, regular.weaken le_rfl ((mul_le_mul_left l₅ η).trans (le_mul_of_one_le_left' (le_add_left (by simp)))), stand.keeps,
      (stand.mono (mul_le_mul_left (e₂ ▸ le_mul_of_one_le_right' (one_le_mul (le_add_left (by simp)) one)) η)).under.mono bot_le⟩).toAllow
  choose Y₀ Z₀ K' Δ paid rows rooted using roots (c := c) rfl rfl p₁ le_self_add le_rfl allow
    (stand.mono fun i k j _ u v => (k j u v).imp (·.weaken le_rfl (mul_le_mul_left l₅ η)) (·.mono (mul_le_mul_left l₅ η)))
  clear roots stand allow
  have high (g) : (d₀ + 1 : ℝ) ≤ 8 * o + 8 * x.u g - U.N + θ / 2 := by
    have k := (x.range g).1; rify at k; linarith only [k, pθ.1, o.cast_nonneg (α := ℝ), (x.u g).cast_nonneg (α := ℝ)]
  have start (g) := (show (0 : ℝ) < d₀ + 1 by positivity).trans_le (high g); have least := mul_pos pμ pη
  obtain ⟨ζ, ζ0, finds⟩ := Subquotient₃.exists_findsEach (κ := T.kernel) (𝓓 := S.limit Q.L) (Z := fun g i => (Q.L i).hull (Y₀ g i)) (F := 0)
    (A := fun g => (8 * o + 8 * x.u g - U.N + θ / 2 : ℝ) • (L.fits.mid L.h).1) (n := U.N)
    (fun g => T.hasScripts U.N ⟨isConvex_smul h.nef.1 _ (start g).le, h.nef.1, H.2⟩ broad.nonneg (Second.large_smul (start g) broad) h.large trades.1 trades.2.1) H.2 h.large
    (fun g i _ _ s m => by simpa only [Second.lattice_self (g := Empty.elim) _ fun x => x.elim, add_zero] using
      (Q.L i).lattice_raise (g := Empty.elim) (O := 0) (Γ := Y₀ g i) (Z := Y₀ g i) m) rows least
  obtain ⟨ν, ν0, gauged⟩ := gauged κ ζ ζ0
  have long {D} (cv : IsConvex D) := (tendsto_id.atTop_mul_const (half_pos pθ.1)).eventually ((Second.large_smul (show 0 < 8⁻¹ by simp) h.large).eventually_le cv)
  obtain ⟨t, t0, ⟨gauged, finds⟩, first, second⟩ := rational ((gauged.and (finds ν ν0)).and ((long X.isConvex_first).and (long (R.along.hom.isPull.convex Divisors.majorant_mem))))
  have t1 : (0 : ℝ) ≤ t := Rat.cast_nonneg.2 t0.le; have nonneg {E} (m : E ∈ R.map.base.cone) := (R.mem_cone.1 m).2
  let slow (g) (low : Bool) := cond low (8 * x.u g) (8 * x.u g - (Wide.radius U.z + 2))
  have along (i) (low : Bool) {j : ℕ} (le : j ≤ U.N) : ∃ k ≤ U.N, (k : ℝ) • (x.A i).1 = (j : ℝ) • (cond low (x.A i) 0).1 := by cases low; exacts [⟨0, bot_le, by simp⟩, ⟨j, le, rfl⟩]
  choose spot lies using fun p : κ × Bool × Fin (U.N + 1) × Bool => h.exists_spot (𝓓 := S.limit Q.L) (N := K + d + 1) (o := o) (u := slow p.1 p.2.1) (j := p.2.2.1)
    (a := fun i => x.γ p.1 i + cond p.2.2.2 ((x.b i).1 ∘ R.along.fst) ((p.2.2.1 : ℝ) • (cond p.2.1 (x.A i) 0).1 ∘ R.along.fst)) pθ.1.le
    (by have := (x.range p.1).2; have := p.2.2.1.2; unfold slow; cases p.2.1 <;> dsimp only [cond] <;> omega) (fun i => by
      obtain ⟨u, v⟩ := x.mem p.1 i (cond p.2.2.2 ((x.b i).1 ∘ R.along.fst) ((p.2.2.1 : ℝ) • (cond p.2.1 (x.A i) 0).1 ∘ R.along.fst)) (by
        cases p.2.2.2; exacts [.inr ((along i p.2.1 p.2.2.1.is_le).imp fun _ => .imp_right (congrArg (· ∘ R.along.fst))), .inl rfl])
      replace v := add_mem v (R.map.base.cone.smul_mem (r := ((K + d + 1 : ℕ) - K₁ : ℝ)) (sub_nonneg.2 (Nat.cast_le.2 (by omega))) (S.E i).2)
      rw [sub_add_eq_add_sub, ← add_smul, add_sub_cancel] at v
      exact ⟨u, v, sub_nonneg.1 (nonneg v)⟩) t1 first
  obtain ⟨sites, r, count, odd, rules, gauged⟩ := gauged (T.flowed t0) spot Δ fun p i => nonneg ((spot p).base i).1
  obtain ⟨_, _, _, list, deg, μ, share, finds⟩ := finds (T.flowed t0) count
  obtain ⟨ϑ, ϑ0, paid⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun g => paid g T t0 (list g) (deg g) μ share _ least)).exists
  obtain ⟨s, p, aside, slight, finds⟩ := finds (fun _ => ϑ) fun _ => ϑ0
  choose row Y Z' W index deep paid using fun g => paid g (s g) (high g) (finds g).1 (finds g).2.1 (finds g).2.2.1
  have range (low : Bool) {j} (m : j ∈ Finset.Icc 1 (cond low k₂ (2 * Wide.radius U.z + d₀ + 4))) : j ≤ U.N := by cases low <;> simp only [cond, Finset.mem_Icc] at m <;> omega
  have cast (g) : (slow g false : ℝ) = 8 * x.u g - (Wide.radius U.z + 2) := by have := (x.range g).1; exact (Nat.cast_sub (by omega)).trans (by simp)
  have offset (g) (low : Bool) : (8 * o + slow g low - (cond low 0 (-(Wide.radius U.z + 2)) : ℤ) : ℝ) = 8 * o + 8 * x.u g := by
    cases low; exacts [by rw [cast, cond_false]; push_cast; ring, by simp [slow]]
  have measured (g) (low : Bool) := h.eventually_measured (κ := T.kernel) (f := T.flowed t0) (s := s g) (fl := R.largeFlow t0) (u := slow g low) (x := spot) (γ := x.γ g) (b := x.b)
    (k := cond low k₂ (2 * Wide.radius U.z + d₀ + 4)) (r := cond low 0 (-(Wide.radius U.z + 2))) (row := row g) (A := fun i => cond low (x.A i) 0) (Y := Y g) t1 pθ.1.le second
    (fun z => (QuaternionForms.map_move GaussianFoundations.TestsBoundedBy.even _ (map_smul R.along.link.fn) _).trans (congrArg Grand.Variety.ev (T.flowed_fn t0 z).symm))
    (by rw [offset]; exact (finds g).2.1)
    (fun j m => index g _ (by have := range low m; rw [abs_le]; cases low <;> dsimp only [cond] <;> omega))
    (fun j m => ⟨⟨_, lies (g, low, ⟨j, Nat.lt_succ_of_le (range low m)⟩, false)⟩, _, lies (g, low, ⟨j, Nat.lt_succ_of_le (range low m)⟩, true)⟩) (deep g) least
  filter_upwards [gauged, eventually_all.2 (finds · |>.2.2.2), eventually_all.2 paid, eventually_all.2 rooted, eventually_all.2 (eventually_all.2 <| measured ·)] with i gauged finds paid rooted measured
  obtain ⟨gauges, μ', ⟨above, -⟩, e, small, σ, close, compare, M, _, u, spots, ripe, scores, score⟩ := gauged aside slight
  rw [← mul_assoc, e₁] at small
  obtain ⟨μ, more, thrice, value⟩ : ∃ μ ≥ μ', μ₁ ≤ 3 * μ ∧ (μ - μ' : ℝ) * |Q.y i| ≤ μ * (C₃ * (2 * (E₁ + C₁ * (4 * C₁ + 3) * E₂) + 1) * η) := by
    refine compare.elim (fun k => ⟨μ', le_rfl, k, by rw [sub_self, zero_mul]; positivity⟩) fun k => ⟨μ' + μ₁, le_self_add, le_add_self.trans (le_mul_of_one_le_left' (by simp)), ?_⟩
    refine mul_le_mul (sub_le_self _ μ'.2) ((tiny ((hosts.quotient i).shorten (up i) le_add_self) (S.plain i).1 (up i)).trans ?_) (abs_nonneg _) (NNReal.coe_nonneg _)
    grw [k, small]; push_cast; exact le_of_eq (by ring)
  have part : μ' * e ≤ μ * (E₃ * η) := by grw [small, a₁, more.le]
  have whole : μ * (E₃ * η) ≤ μ * (32 * E₃ * η) := by gcongr; exact le_mul_of_one_le_left' (by simp)
  replace ripe : Subquotient₃.IsNearlyRegularOnWindow M.mod (S.g i) (K + d + 1) (μ' * e : ℝ≥0) _ fun _ => μ * size :=
    { ripe with ray := fun n l => (ripe.ray n l).trans (add_le_add (mul_le_mul_of_nonneg_right more size.2) le_rfl) }
  refine ⟨_, M.mod, _, u, μ, pμ.trans_le (above.trans more), ripe.mono (NNReal.coe_le_coe.2 (part.trans whole)),
    fun _ _ a b thick y l => scores a b thick y ((NNReal.coe_le_coe.2 (part.trans whole)).trans l), ?_, fun g 𝒰 F E _ z round => ?_⟩
  · have b0 := suited.deep.1; have gap := sub_nonneg.2 (NNReal.coe_le_coe.2 more)
    grw [abs_sub_le _ (μ' * Q.y i), score, abs_sub_comm, ← sub_mul, abs_mul, abs_of_nonneg gap, value, close, more.le, ← le_mul_of_one_le_left' (a := E₃) (show 1 ≤ 32 by simp), ← a₃.2.2]
    exact le_of_le_of_eq (le_add_of_nonneg_right (show (0 : ℝ) ≤ μ * (C₃ * (2 * (E₁ + C₁ * (4 * C₁ + 3) * E₂) + 1) * (b * size)) by positivity)) (by push_cast; ring)
  obtain ⟨y, eq⟩ : ∃ y : ℝ≥0, 32 * y = μ * (32 * E₃ * η) + C₀ * (μ * size) / 2 ^ n + U.z.L * z := ⟨_, mul_div_cancel₀ _ (by simp)⟩
  have enough : μ * (E₃ * η) ≤ y := le_of_mul_le_mul_left (le_of_eq_of_le (by ring) ((le_self_add.trans le_self_add).trans eq.ge)) (show 0 < 32 by simp)
  have floor : μ₀ * η ≤ y := (mul_le_mul' (above.trans more) (le_mul_of_one_le_left' a₃.1)).trans enough
  have times : y ≤ 32 * y := le_mul_of_one_le_left' (by simp)
  obtain ⟨⟨main, full, large, inside, under⟩, pays⟩ := paid g
  have each (low : Bool) {v : Deg (S.h i)} (sum : v.1 + (0 : Deg (S.h i)).1 = (slow g low / 8 : ℝ) • H.1 + x.γ g i) := measured g low (sup_le floor (part.trans enough)) spots
    ((aside.mono Set.sdiff_subset).mul ((rules i).1.mono odd)) inside (fun j m => by
      obtain ⟨k, le, same⟩ := along i low (range low m)
      refine ⟨same ▸ x.le i k le, main ▸ (rooted g).estimated (gauges g (rooted g).top) (le_trans ?_ enough) t1 ⟨half, pθ.2⟩ _ ⟨k, le, congr(_ + (_ + $same ∘ R.along.fst))⟩ _ ?_ full large _ under⟩
      · change (6 + 9 * C₁) * (μ₁ * ((4 * C₁ + 2) * (E₂ * η))) ≤ _; grw [thrice, ← a₂]; exact le_of_eq (by ring)
      have := (x.range g).2; have := range low m; change _ ≤ 8 * (o + (K + d + 1)); unfold slow; cases low <;> dsimp only [cond] <;> omega) (q i) sum
  obtain ⟨off, sum⟩ : ∃ v : Deg (S.h i), v.1 = (slow g false / 8 : ℝ) • H.1 + x.γ g i := ⟨x.off g i - (Wide.radius U.z + 2 : ℝ) • ⟨_, dom S i⟩, by
    change (x.off g i).1 - _ • (8⁻¹ : ℝ) • H.1 = _; rw [cast, x.eq]; module⟩
  obtain ⟨⟨M₀, narrow, ranks₀⟩, M₁, low, ranks₁⟩ := And.intro (each false ((add_zero _).trans sum)) (each true (v := x.off g i) (by simp [x.eq, slow]))
  rw [onCorner_zero] at ranks₀ ranks₁; rw [cond_false, add_zero] at narrow
  have window {a : Deg H₀} {j : ℝ} (e : a = j • L.fits.mid L.h) (j0 : 0 ≤ j) (le : j ≤ U.N) : (q i).up a + off ∈ Line.upTo (X.self.all.rich (S.h i)) (K₁ + U.N) ((convex P).polar _) := by
    obtain ⟨u, v⟩ := x.mem g i 0 (.inr ⟨0, Nat.zero_le _, by simp⟩)
    have val : ((q i).up a + off).1 = j • (L.fits.mid L.h).1 ∘ R.along.fst + off := e ▸ rfl
    have few : (slow g false : ℝ) ≤ 8 * K₁ := mod_cast (Nat.sub_le ..).trans (Nat.mul_le_mul_left 8 (x.range g).2)
    exact ⟨isConvex_congr (isConvex_add₂ (isConvex_add₂ (isConvex_smul (R.along.hom.isPull.convex h.nef.1) j) (isConvex_smul H.2 (slow g false / 8))) (R.map.base.convex u)) (val.trans (by rw [sum]; module)).symm,
      isConvex_congr (isConvex_add₂ (isConvex_add₂ (isConvex_add₂ (isConvex_smul h.nef.2 j) (isConvex_smul H.2 (K₁ + U.N - slow g false / 8 - j / 4) (by linarith only [few, le, j0]))) (R.map.base.convex v))
        (isConvex_smul (R.map.base.convex (S.E i).2) U.N)) (show _ = (K₁ + U.N) • (S.h i).1 - ((q i).up a + off).1 by rw [val, sum, S.eq]; module)⟩
  refine pays (m := C₀ * (μ * size)) (floor.trans times) ((le_add_self.trans le_self_add).trans eq.ge) _ _ (fun r τ undo => ?_) narrow ranks₀ (fun 𝔹 _ axis j mem => ?_) (ray i ▸ low) ranks₁ F round
    (mod_cast le_add_self.trans eq.ge) |>.trans_eq (by rw [eq])
  · rw [main]; exact (finds g _ (rules i).1 (rules i).2 r τ undo).imp_right (·.trans (mul_le_mul_right (ENNReal.coe_le_coe.2 (floor.trans times)) _))
  rw [Finset.mem_Icc] at mem
  obtain ⟨len, flaw⟩ := fair (q i) off (j • L.fits.mid L.h) (up i) ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 ((part.trans whole).trans (mul_le_mul_right less μ))⟩ ripe
  exact ⟨(flaw 𝔹 fun k _ => window (j := (j + k : ℤ)) (by rw [axis]; module) (mod_cast by omega) (mod_cast by omega)).trans
    (NNReal.coe_le_coe.2 (le_trans (by grw [small, more.le, ← a₃.2.1]; exact le_of_eq (by ring)) (enough.trans times) : C₄ * (μ' * e) ≤ _)),
    (len (window (j := j) (by module) (mod_cast by omega) (mod_cast by omega))).trans (NNReal.coe_le_coe.2 (mul_le_mul_left l₄ (μ * size)))⟩

end FormsAsCovers.Summit.Far.Slow
