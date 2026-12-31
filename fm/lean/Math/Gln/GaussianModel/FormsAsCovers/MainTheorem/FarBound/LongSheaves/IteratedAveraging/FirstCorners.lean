import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.FirstAveraging
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.FreeDoubledCover

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal LatticeTranslates
open Subquotient₃ (ScaledKernel Ahead)
open Second (native)
open Wide (worse)
open Boxes (isConvex_add₂ isConvex_smul isConvex_congr)
open _root_.FormsAsCovers.Summit.Transport (cost)
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _
local notation "𝐩" => Tests.Space.polar

section

variable {P I J : Type} [Divisors P] {d k N N' K : ℕ} [NeZero d] {X : Summit.Model P d} {H h : (convex P).Convex} {B : Diagonal.Base X} {l : Filter I} {S : Diagonal.Scales J B H.1 l} {Q : LatticeQuotientFamily S}
  {i : I} {δ δ' t x y : ℝ} {m m' η η' size : ℝ≥0} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {f : ScaledKernel κ t}

theorem IsRegular.narrow {A : Native X} {dom Z} (k : IsRegular (H := H) (h := h) (A := A) N δ m η dom Z) (up : 0 ≤ h.1) (le : δ' ≤ δ) : IsRegular N δ' m η dom Z :=
  { k with margin := fun n i => le_trans (Gauge.mono_left _ (k.mono (c := lift dom ((n : ℝ) • 𝐩 H) + δ • 𝐩 h) (add_le_add le_rfl (smul_le_smul_of_nonneg_right le up)))) (k.margin n i) }

theorem LatticeQuotientFamily.AreVeryRegular.mono (h : Q.AreVeryRegular k N δ m η size) (up : ∀ i, 0 ≤ (S.h i).1) (le : N' ≤ N) (more : m ≤ m') : Q.AreVeryRegular k N' δ m' η size :=
  ⟨fun i => quotient_worse ((h.1 i).shorten (up i) le) (up i) le_rfl more le_rfl le_rfl, h.2,
    fun j i => (h.3 j i).imp fun _ => .imp fun _ => .imp_right fun k => tame_worse (k.shorten (up i) le) (up i) le_rfl more le_rfl⟩

theorem First.IsVeryRegularQuotient.mono {F : First i Q f} {T} (h : F.IsVeryRegularQuotient T k N δ m η size x) (up : 0 ≤ (S.h i).1) (a : N' ≤ N) (b : δ' ≤ δ) (c : m ≤ m') (e : η ≤ η') : F.IsVeryRegularQuotient T k N' δ' m' η' size x :=
  ⟨quotient_worse (h.1.shorten up a) up b c e le_rfl, fun j => (h.2 j).imp fun _ => .imp fun _ => .imp_right fun k => tame_worse (k.shorten up a) up b c e⟩

theorem ahead_more {a : Deg (S.h i)} (k : Ahead (X.self.all.rich (S.h i)) K a) (p : 0 ≤ x) (q : 0 ≤ y) (le : K + (x / 8 + y) ≤ N) :
    Ahead (X.self.all.rich (S.h i)) N (a + (x • fibre S i + y • 𝐩 (S.h i))) := ahead_add k (isConvex_add₂ (isConvex_smul (eighth H).2 x) (isConvex_smul (S.h i).2 y))
  (isConvex_congr (isConvex_smul (B.convex (S.E i).2) (x / 8)) (show _ = _ - (x • (8⁻¹ : ℝ) • H.1 + y • (S.h i).1) by rw [S.eq]; module)) le

omit [NeZero d] in
theorem lasts_add {A : Native X} {Γ Z : Deg h → A.Sub} {G a b} (k : Double.Lasts Γ Z G (a + b) η) (top : 𝔤 (Γ (a + b)) (Γ a) ≤ η') (bot : 𝔤 (Z (a + b)) (Z a) ≤ η') (le : Γ a ≤ Γ (a + b)) :
    Double.Lasts Γ Z (G + b) a (η + (η' + η')) := by
  rw [Double.Lasts, Double.equationDefect, add_comm G, ← add_assoc a]
  exact (add_le_add ((Gauge.triangle ..).trans (add_le_add le_rfl (worse (Wide.via_sup top (Wide.via_le le_rfl)) (add_zero _).le)))
    ((Gauge.mono_left _ (inf_le_inf_right _ le)).trans ((Gauge.triangle ..).trans (add_le_add le_rfl bot)))).trans ((add_add_add_comm ..).trans_le (add_le_add k le_rfl))

variable (S i K) in
def based : Set (Deg (S.h i)) := {γ | γ.1 ∈ B.cone ∧ (K : ℝ) • (S.E i).1 - γ ∈ B.cone}

theorem behind_based {γ} (k : γ ∈ based K S i) (p : 0 ≤ x) (le : K + x ≤ N) : behind x γ ∈ based N S i := by
  rw [based, Set.mem_ofPred, val_behind]
  exact ⟨add_mem (B.cone.smul_mem p (S.E i).2) k.1, (congrArg (· ∈ B.cone) (by module)).mp (add_mem k.2 (B.cone.smul_mem (sub_nonneg.2 le) (S.E i).2))⟩

def First.Feeds (F : First i Q f) (θ : ℝ) (s K N : ℕ) (δ : ℝ) (m e w : ℝ≥0) (γ G : Deg (S.h i)) : Prop := ∀ ⦃c : Numbers P⦄ ⦃e'⦄, c.N = N → 3 * d ≤ N → c.δ ≤ δ → e' ∈ Set.Icc e c.η → m ≤ c.m →
  F.Serves s K c m e' w ∧ ((∀ j, IsRegular c.N c.δ m e' (dom S i) (corner (dom S i) 0 (F.part s j) γ)) → F.IsCorner θ s K c m e' γ G)

end

set_option maxHeartbeats 3000000 in
theorem exists_corners (d least : ℕ) [NeZero d] : ∃ o, ∀ᶠ k : ℕ in atTop, ∀ᶠ k₂ : ℕ in atTop, ∀ N₂ K₂ R : ℕ, letI s := d + 2 + k₂; letI n := 3 * d + s + o
    ∃ (K N : ℕ) (C : ℝ≥0), (n + K₂ + R < K ∧ 2 * (o + K) + 3 * d + 4 ≤ N) ∧
    ∀ {P : Type} (J α : Type) [Divisors P] [Nonempty P] [Fintype J] [Fintype α] {X : Summit.Model P d} {H : (convex P).Convex}, IsLarge H.1 → ∃ A > 0,
    ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ m, ∀ η > 0, A * η < 1 → ∀ᶠ θ' : ℝ in 𝓝[>] 0, ∃ θ > 0, ∃ ε > 0, ∀ {I : Type} [Countable I] {B : Diagonal.Base X} {l : Filter I} [l.NeBot] {wide β a}
    (S : Diagonal.Scales J B H.1 l), Suited wide β (S.forwardShiftedScales n) N ε 2 a K → (∀ E ∈ B.cone, 0 ≤ E) → ∀ (Q : LatticeQuotientFamily (S.forwardShiftedScales n)) {size u m'} {Γ' : ∀ i, _}, Q.AreVeryRegular k N δ m η size →
    Q.Free u m' → d + 3 ≤ u → (∀ i, Lifting (Q.L i) ∧ IsTwice (Q.Γ i) (Γ' i)) → ∃ 𝓣 : Finset ((P → ℝ) × ℝ), (∀ a ∈ 𝓣, IsConvex a.1 ∧ 0 < a.2) ∧
    ∀ {F₀} (κ : Diagonal.Kernel B wide β F₀), IsCell F₀ β → (∀ a ∈ 𝓣, κ.C.EventuallyExchanges a.1 a.2) → ∀ᶠ t in atTop, ∀ f : ScaledKernel κ t, Second.IsSound least f H →
    Second.IsSound least f (eighth H) → ∀ (γ : α → ∀ i, Deg (S.h i)) (G : ∀ i, Deg (S.h i)) (M : I → ℝ≥0), (∀ g i, γ g i ∈ based K₂ S i) → Tendsto (fun i => (M i, S.E i)) l (.curry ⊤ B.deep) →
    (∀ᶠ i in l, 0 ≤ (G i).1 ∧ 𝔤 (Q.Γ i ((N : ℝ) • 𝐩 (S.h i) + G i)) ⊥ ≤ M i ∧ ∀ b, Ahead (X.self.all.rich (S.h i)) N b → Double.Lasts (Q.Γ i) (Q.Z i) (G i) b η) →
    ∃ μ > (0 : ℝ≥0), ∃ w > 0, ∃ m₂, ∃ δ₂ ∈ Set.Ioc 0 1, ∃ᶠ i in l, ∃ F : First i Q f, (F.o = o ∧ F.K = K ∧ F.θ = θ ∧ 6 * η ≤ F.y ∧ 30 * F.e ≤ μ * (A * η)) ∧
      (∀ g, behind (S := S.forwardShiftedScales n) (3 * d + s) (γ g i) ∈ F.𝒞 ∧ F.Feeds θ' s (K₂ + R + 1) R δ₂ m₂ (μ * (A * η)) w (γ g i) (G i + (2 * θ') • 𝐩 (S.h i))) ∧ ∃ μ' ∈ Set.Icc μ (2 * μ), ∃ x,
        F.IsVeryRegularQuotient (S.T i) k₂ N₂ δ₂ m₂ (μ * (A * η)) (μ * (2 * size + 4)) x ∧ |x - μ' * (cost d n * Q.y i)| ≤ μ * (A * η + C * (a * size)) := by
  obtain ⟨o, high, first⟩ := exists_firstBlur d least
  refine ⟨o, (first.and (eventually_margin d)).mono fun k ⟨first, margin⟩ => (eventually_saturated d).mono fun k₂ saturated N₂ K₂ R => ?_⟩
  obtain ⟨C₂, saturated⟩ := saturated (K₂ + R + 1)
  obtain ⟨K, ⟨N, N₁, C, C₁, pN, first⟩, far⟩ := ((first k₂ (N₂ + C₂)).and (eventually_gt_atTop (3 * d + (d + 2 + k₂) + o + K₂ + R + 2 + PartialClassEmbedding.more d R))).exists
  obtain ⟨C₃, margin⟩ := margin (2 * (o + K) + 4)
  obtain ⟨N', range⟩ := (eventually_ge_atTop (N + C₃ + N₁ + 2 * (o + K) + 3 * d + 4)).exists
  refine ⟨K, N', C, by omega, fun {P} J α _ _ _ _ {X H} large => ?_⟩
  obtain ⟨A₀, first, A1⟩ := ((first J (Option α) (X := X) large).and (eventually_ge_atTop 1)).exists
  obtain ⟨Y, ⟨y₁, y₂⟩, y₃, y₄⟩ := (((eventually_ge_atTop (C * (2 * C))).and (eventually_ge_atTop (8 * C + 3 + 6 * C₃))).and ((eventually_ge_atTop (2 * C₃ : ℝ≥0)).and (eventually_ge_atTop 6))).exists
  obtain ⟨W, eW⟩ : ∃ W : ℝ≥0, W = (d + 1) * 9 + C₂ * C := ⟨_, rfl⟩
  obtain ⟨D, d₁, d₂, d₃⟩ := ((eventually_ge_atTop 30).and ((eventually_ge_atTop C).and (eventually_ge_atTop (4 * W + 4)))).exists
  have D1 : 1 ≤ D := d₁.trans' (by simp); have Y0 : 0 < Y := y₄.trans_lt' (by simp); have W0 : 0 < W := by rw [eW]; positivity
  refine ⟨D * (A₀ * Y), by positivity, fun δ pδ m η pη tiny => ?_⟩
  obtain ⟨z, ez⟩ : ∃ z, A₀ * (Y * η) = z := ⟨_, rfl⟩
  have total : D * (A₀ * Y) * η = D * z := by rw [← ez]; ring
  have z0 : 0 < z := by rw [← ez]; positivity
  obtain ⟨δ₁, first⟩ := (first δ pδ (m + m) η pη (C * η + C * η) le_self_add (Y * η) (le_of_eq_of_le (by ring) (mul_le_mul_left y₁ η)) z
    ⟨ez.le, (le_mul_of_one_le_left' D1).trans_lt (total ▸ tiny)⟩).exists
  obtain ⟨θ, ⟨ε, pε, first⟩, (pθ : 0 < θ)⟩ := (first.and eventually_mem_nhdsWithin).exists
  have small (c : ℝ) {ε} (p : 0 < ε) := (tendsto_nhdsWithin_of_tendsto_nhds (s := .Ioi 0) ((continuous_const_mul c).tendsto' 0 0 (mul_zero _))).eventually_le_const p
  filter_upwards [Ioc_mem_nhdsGT one_pos, small (2 * d * 2) one_pos, small (2 * d * m * 2) (NNReal.coe_pos.2 pη)] with θ' narrow little thin
  refine ⟨θ, pθ, ε, pε, fun {I _ B l _ wide β a} S suited nonneg Q size u m' Γ' late free shift twice => ?_⟩
  have big (i) := Second.AreFree.polar (S := S) large i; have up (i) := (big i).nonneg; have faithful := free.faithful; obtain ⟨_, spans⟩ := suited.spans
  obtain ⟨U, -, above, first⟩ := first S (suited.mono pN (by omega) le_rfl) nonneg
  refine (first Q (late.mono up (by omega) le_self_add) free shift).imp fun 𝓣 => .imp_right fun first F₀ κ cell trades => ?_
  obtain ⟨μ₁, θ₁, ν₁, U₁, stand, first⟩ := first κ cell trades
  refine first.mono fun t first f sound fine γ G M base fast long => ?_
  let S' := S.forwardShiftedScales (3 * d + (d + 2 + k₂) + o); let s := d + 2 + k₂
  let ray (i) : Deg (S'.h i) := behind (3 * d + s) (behind (K₂ + R + 1 + 1 : ℕ) 0)
  have inside (i) : ray i ∈ based K S' i := behind_based (K := K₂ + R + 1 + 1) (behind_based (K := 0) (by simp [based]) (by positivity) (by simp)) (by positivity) (by norm_cast; omega)
  obtain ⟨μ, pμ, m₂, δ₂, p₂, first⟩ := first f sound (fun g i => g.elim (ray i) fun g => behind (S := S') (3 * d + s) (γ g i))
    (fun _ i => (Q.L i).hull (Γ' i (d • 𝐩 (S.h i))) ((behind o (ray i)).1 + (U + (2 * d : ℝ) • (S.E i).1)))
    fun g i => g.rec (inside i) fun g => behind_based (S := S') (base g i) (by positivity) (by norm_cast; omega)
  have pe := mul_pos pμ z0; rify at high
  obtain ⟨m₃, blocks⟩ := exists_block (α := o + θ + lead d s / 8) m sound spans nonneg narrow.1 fine
    (add_le_add (le_add_of_le_of_nonneg high pθ.le) ((one_le_div (by simp)).2 (Nat.ofNat_le_cast.2 (by dsimp only [lead, s]; omega)))) R pe
  obtain ⟨δ₃, blocks, p₃⟩ := (blocks.and (Ioc_mem_nhdsGT p₂.1)).exists
  refine ⟨μ, pμ, W * (μ * z), by positivity, m₂ + m₃, δ₃, ⟨p₃.1, p₃.2.trans p₂.2⟩, first.mp ?_⟩
  filter_upwards [stand, long, S.deep.eventually blocks, fast.eventually (p := fun x => HullsTransferDivisors f H θ' (o + θ + (3 * d + 8 * (K₂ + R + 1 + 1) + lead d s : ℕ) / 8) (x.1 + x.1) (μ * z) (H.1 + x.2.1))
    (eventually_curry_iff.2 (.of_forall fun v => eventually_trades (v + v) sound spans nonneg narrow.1 (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg high pθ.le) (div_nonneg (Nat.cast_nonneg _) (Nat.ofNat_nonneg 8))) pe))]
    with i stand long blocks trades
  rintro ⟨F, ⟨eo, rfl, rfl, -, ey, ee, rfl, ec, corners⟩, on, -, gauges, μ', range', x, isLate, value⟩
  rw [← NNReal.coe_mul _ η, total]; rw [← ec] at stand gauges; rw [← ey] at gauges; rw [← ee, ← S.eq] at trades
  have cast : (o : ℝ) = F.o := congrArg _ eo.symm
  rw [cast] at trades blocks gauges; rw [show o + F.K = F.o + F.K by omega] at stand
  obtain ⟨eN, em, eη⟩ : F.c.N = N₁ ∧ F.c.m = m + m + 2 * (Y * η) ∧ F.c.η = C * η + C * η := by simp only [ec, and_self]
  have mem (g) : behind (S := S') (3 * d + s) (γ g i) ∈ F.𝒞 := corners.ge ⟨some g, rfl⟩
  have top : ray i ∈ F.𝒞 := corners.ge ⟨none, rfl⟩
  refine ⟨F, ⟨eo, rfl, rfl, (mul_le_mul_left y₄ η).trans ey.ge, by grw [ee, ← d₁, mul_left_comm]⟩, fun g => ⟨mem g, fun c e' eq rows le error bound => ?_⟩, μ', range', x,
    isLate.mono (up i) le_self_add p₃.2 le_self_add (by grw [d₂]), value.trans (by rw [mul_add (C : ℝ), NNReal.coe_mul]; gcongr)⟩
  subst eq
  refine ⟨⟨on, by dsimp only [lead]; omega, rows, by positivity, fun j V b lattice ahead near => ?_, le_trans (by grw [ee, ← d₃]; exact le_of_eq (by ring)) error.1, error.2, bound⟩, fun regular => ?_⟩
  · obtain ⟨_, _, -, tame⟩ := isLate.early j
    have := saturated tame le_add_self lattice ahead
    simp only [add_assoc (k₂ • _ : Deg _), add_sub_cancel_left] at this
    exact this.trans ((add_le_add (mul_le_mul_right near (d + 1 : ℝ≥0∞)) le_rfl).trans_eq (by rw [ee, eW]; push_cast; ring))
  obtain ⟨_, tame, tame'⟩ := (late.quotient i).tame
  have size {b : Deg (S.h i)} (y : ℕ) {c} (o : c ∈ F.𝒞) (le : b.1 ≤ (behind F.o c).1 + y • (S.h i).1) (short : y ≤ N₁ + 3 * d + 4 := by omega) : b.1 ≤ (N' : ℝ) • (S.h i).1 :=
    le.trans ((add_le_add (F.gauges c o).1.2 le_rfl).trans ((add_nsmul ..).ge.trans ((nsmul_le_nsmul_left (up i) (by omega)).trans (Nat.cast_smul_eq_nsmul ..).ge)))
  have double {b} {v : ℝ≥0} (l : 𝔤 (Q.Γ i b) ⊥ ≤ v) : 𝔤 (Γ' i b) ⊥ ≤ ↑(v + v) := let ⟨π, _, k⟩ := (twice i).2
    (k b).1 ▸ (Gauge.sup_le_add ..).trans (add_le_add l (le_trans (by simpa using Gauge.map_le 𝔤 π.1 (Q.Γ i b) ⊥) l))
  have killers (j) := (suited.killers i j).1; have allow := (F.gauges _ top).2.toAllow; have cv := B.convex (base g i).1
  obtain ⟨stands, isTop⟩ := stand.twice (F.gauges _ top).1 killers (twice i).2 (twice i).1 (double ((Gauge.mono_left _ (tame.mono (c := (N' : ℝ) • 𝐩 _) (size (N₁ + 3 * d) top (by
    change (F.c.N : ℝ) • (eighth H).1 - (3 * d : ℝ) • (eighth H).1 + _ + (3 * d : ℝ) • (S.h i).1 + 0 • (S.h i).1 ≤ _
    grw [sub_le_self _ (smul_nonneg (by positivity) allow.large.nonneg), allow.le, eN]; exact le_of_eq (by dsimp only [S']; module))))).trans tame.bounded)) ⟨le_self_add.trans em.ge, eη.ge⟩
  have rest : (behind (S := S') (K₂ + c.N + 1 + 1 : ℕ) (-γ g i)).1 ∈ B.cone := (congrArg (· ∈ B.cone) (by rw [val_behind, Submodule.coe_neg]; dsimp only [S']; module)).mp
    (add_mem (base g i).2 (nsmul_mem (S.E i).2 (c.N + 2)))
  replace margin (j) {b : Deg (S'.h i)} {y} (mem : b ∈ window S' (2 * (F.o + F.K) + 4) i) (u : y ∈ Set.Ioc 0 (2 * θ')) :
      𝔤 (Q.V j i (b + (3 * d : ℝ) • 𝐩 _)) (Q.V j i (b + (3 * d - y) • 𝐩 _)) ≤ ↑(C₃ * η) := by
    obtain ⟨_, _, -, early⟩ := late.early j i; rw [show F.o + F.K = o + F.K by omega] at mem
    exact margin early (by omega) (up i) mem.1 mem.2 u.1 (by grw [u.2, ← little, ← mul_assoc]) (by grw [u.2, ← thin]; exact le_of_eq (by ring))
  have within {b x y} (mem : b ∈ F.𝒞) (p : x ∈ Set.Icc 0 (8 * (F.o + F.K) + 8 : ℝ)) (q : y ∈ Set.Icc 0 (3 : ℝ)) : behind F.o b + (x • fibre S' i + y • 𝐩 _) ∈ window S' (2 * (F.o + F.K) + 4) i :=
    ⟨ahead_more (F.gauges _ mem).1.1 p.1 q.1 (by push_cast; linarith only [p.2, q.2]), (add_le_add (F.gauges _ mem).1.2 (add_le_add (smul_le_smul p.2 (smul_le_smul_of_nonneg_left
      ((le_add_of_nonneg_right (S.up i)).trans (S.eq i).ge) (by simp : (0 : ℝ) ≤ 8⁻¹)) p.1 (smul_nonneg (by simp) (up i))) (smul_le_smul_of_nonneg_right q.2 (up i)))).trans_eq (by dsimp only [S']; module)⟩
  have gap : 0 < 2 * θ' := mul_pos two_pos narrow.1
  have room : 3 * (C * η + C * η + (η + (C₃ * η + C₃ * η))) + F.c.η ≤ F.y := by grw [eη, ey, ← y₂]; exact le_of_eq (by ring)
  obtain ⟨peak, lattice⟩ := F.peak_of_free (s := s) (G := G i + (2 * θ') • 𝐩 _) (free.free i) (free.eq i) killers above (big i) ⟨narrow.1.le, narrow.2⟩ cv (by dsimp only [lead]; omega) ⟨top, rest⟩
    ⟨nonneg _ rest, add_nonneg long.1 (smul_nonneg gap.le (up i))⟩
    sound.pos.1 (twice i).1 (twice i).2 room ⟨tame.1, tame'.1⟩ trades (gauges none (isTop _ (le_self_add.trans ((le_mul_of_one_le_left' (by simp)).trans (le_self_add.trans room))))) rfl
    (stands.mono le_self_add) (fun n l x o => by
      have pos : 0 < F.c.δ := allow.small.trans_lt' (mul_pos (by positivity) allow.pos)
      replace o : x ∈ Set.Icc 0 1 := by obtain rfl | rfl := List.mem_pair.1 o; exacts [by simp, ⟨pos.le, allow.one⟩]
      rw [F.numbers.2.1] at l
      have mem := within (x := n) (y := x + 2 * θ') top ⟨n.cast_nonneg, by norm_cast; omega⟩ ⟨add_nonneg o.1 gap.le, by linarith only [o.2, narrow.2]⟩
      have each (j) : 𝔤 (Q.V j i ((n : ℝ) • fibre S' i + x • 𝐩 _ + F.first (ray i) + (2 * θ') • 𝐩 _)) (Q.V j i ((n : ℝ) • fibre S' i + x • 𝐩 _ + F.first (ray i))) ≤ ↑(C₃ * η) :=
        le_of_eq_of_le (congrArg₂ (fun u v => 𝔤 (Q.V j i u) (Q.V j i v)) (by simp only [First.first]; module) (by simp only [First.first]; module)) (margin j mem ⟨gap, le_rfl⟩)
      exact worse (lasts_add (long.2.2 _ ((congrArg (Ahead _ _) (by simp only [First.first]; module)).mp (ahead_more (x := 0) (y := 3 * d) mem.1 le_rfl (by positivity)
        (by rw [zero_div]; norm_cast; omega)))) (each true) (each false) (tame.mono (le_add_of_nonneg_right (smul_nonneg gap.le (up i))))) le_add_self)
    (double ((Gauge.mono_left _ (tame.mono (c := (N' : ℝ) • 𝐩 _ + G i) (le_of_eq_of_le ((add_assoc ..).symm.trans (add_right_comm ..)) (add_le_add
      (size (b := F.first (ray i) + 𝐩 _ + (2 * θ') • 𝐩 _) (3 * d + 3) top ((add_le_add le_rfl (smul_le_smul_of_nonneg_right (mul_le_of_le_one_right zero_le_two narrow.2) (up i))).trans_eq
        (show _ + (3 * d : ℝ) • (S.h i).1 + (S.h i).1 + _ = _ by module))) le_rfl)))).trans long.2.1))
  refine ⟨⟨mem g, by simpa using ahead_more (S := S) (x := 0) (y := 0) (N := K₂ + c.N + 1) (by simpa [behind] using (behind_mem nonneg large.nonneg (base g i) 0).1) le_rfl le_rfl (by simp [add_assoc]; positivity)⟩,
    smul_nonneg narrow.1.le (up i), ⟨_, _, _, peak⟩,
    by simpa only [Submodule.coe_zero, add_zero] using F.null_of_free (s := s) (a := 0) (free.free i) (free.eq i) killers above (big i) ⟨narrow.1.le, narrow.2⟩ cv convex_zero (add_zero _),
    fun j => ?_, regular, fun V sub => ((blocks (dom S' i) (Q.L i) V (S.eq i) ?_).narrow (up i) le).weaken le_add_self ((mul_le_mul_right (le_mul_of_one_le_left' D1) μ).trans error.1), lattice⟩
  · exact le_of_eq_of_le (congrArg₂ (fun u v => 𝔤 (Q.V j i u) (Q.V j i v)) (by simp only [First.first]; module) (by simp only [First.foot, First.first]; module))
      (worse (margin j (within (x := 0) (y := 0) (mem g) ⟨le_rfl, by positivity⟩ (by simp)) ⟨narrow.1, by linarith only [gap]⟩) (by grw [ey, ← y₃]; exact le_of_eq (by ring)))
  refine (Gauge.mono_left _ (((Q.L i).hull_mono sub).trans ((Q.L i).hull_le ((big i).isBig (S.h i).2 le_rfl) tame.1 _ ((2 * θ') • 𝐩 _) (show 0 < 2 - θ' by linarith only [narrow.2])))).trans
    ((Gauge.closure_left ..).trans_le (((Q.L i).gauge_bot _).trans ((Gauge.mono_left _ (tame.mono (c := (N' : ℝ) • 𝐩 _) (size (3 * d + 2) (mem g) (le_of_eq ?_)))).trans tame.bounded)))
  change (2 * θ') • (S.h i).1 + (_ + (3 * d : ℝ) • (S.h i).1 - θ' • (S.h i).1) + (2 - θ') • (S.h i).1 = _; module

end FormsAsCovers.Summit.Far.Slow
