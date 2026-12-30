import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.LatticeCornerComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.DivisorTransfer

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Diagonal Seeds PartialClassEmbedding Native Subquotient₃ LatticeTranslates
open GaussianFoundations.TestsBoundedBy (odd)
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _

section

variable {P I J ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)}
  {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {H h : (convex P).Convex} {l : Filter I} {t ε ε' ζ ν : ℝ} {N N' : ℕ} {S : Diagonal.Scales J B H.1 l} {A : Native X} {m y : ℝ≥0}

theorem Suited.mono {s a lag} (k : Suited wide β S N ε s a lag) (pos : 0 < N') (le : N' ≤ N) (more : ε ≤ ε') : Suited wide β S N' ε' s a lag :=
  have balls {D} (k : D ∈ ball X H ε) : D ∈ ball X H ε' := ⟨k.1, fun p => (k.2 p).imp_right (·.trans (mul_le_mul_of_nonneg_right more (X.weak_pos p).le))⟩
  { k with small := k.small.mono' pos le, steady := k.steady.imp fun _ => .imp fun _ => .imp balls (.imp_right (.imp_left fun k g m => (k g m).imp_right (.imp_right (.imp_left balls)))) }

omit [NeZero d] in
theorem AreNear.eighth : AreNear X β H ε → AreNear X β (eighth H) ε
  | ⟨_, mem, le, k⟩ =>
    have p : (0 : ℝ) ≤ 8⁻¹ := by simp
    have balls {D} (k : D ∈ ball X H ε) : (8⁻¹ : ℝ) • D ∈ ball X (Slow.eighth H) ε := ⟨Divisors.smul_mem p k.1, fun x => (k.2 x).imp (mul_nonneg p) (le_trans (by
      change |8⁻¹ * D x - 8⁻¹ * H.1 x| ≤ _; rw [← mul_sub, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (by norm_num)))⟩
    ⟨_, balls mem, smul_le_smul_of_nonneg_left le p, fun g o => by obtain ⟨ρ, a, b, c⟩ := k g o; exact ⟨ρ, a, (balls b :), (smul_le_smul_of_nonneg_left c p :)⟩⟩

variable (c : Numbers P)

def Numbers.IsTop (L : A.Limit) (dom : H.1 ∈ Deg h) (m y : ℝ≥0) (Δ : L.host.Sub) : Prop := ∃ Z, IsRegular c.N c.δ m c.η dom Z ∧ (∀ D, L.Keeps (Z D)) ∧ c.Under L dom y Z Δ

variable {c} {f : ScaledKernel κ t}

theorem Numbers.Measures.top {L : A.Limit} {dom : H.1 ∈ Deg h} (k : c.Measures f L dom ζ) (a : c.Allow X H h y) (t0 : 0 ≤ t) (pos : 0 ≤ ζ) (room : m + 2 * y ≤ c.m) (Δ) :
    Forced κ ζ fun p => p.RuleLiesOnSites (.range odd) → κ.C.Slight (c.ν - ζ) p.B → c.IsTop L dom m y Δ → c.Gauges f L dom p y Δ := fun T count => by
  by_cases top : c.IsTop L dom m y Δ; swap
  · exact ⟨1, .one, κ.C.mono pos le_rfl κ.C.empty, fun _ _ _ _ k => (top k).elim⟩
  obtain ⟨Z, regular, keeps, under⟩ := top
  have short : lengths (Z <| lift dom ·) (c.b + 3) ≤ m := ENNReal.toNNReal_mono ENNReal.coe_ne_top
    ((Gauge.mono_left _ (regular.mono (smul_le_smul_of_nonneg_right (show ((c.b + 3 : ℕ) + 3 * d : ℝ) ≤ c.N from mod_cast a.far) a.large.nonneg))).trans regular.bounded)
  exact (k.gauges a (regular.weaken (le_self_add.trans room) le_rfl) keeps t0 pos (le_add_right ((add_le_add short le_rfl).trans room)) under count).imp fun _ =>
    .imp_right (.imp_right fun k p a b c _ => k p a b c)

theorem HasRules.imp {R R' : I → κ.S.Rule → Prop} {ζ'} (k : HasRules κ ζ ν l R) (le : ζ ≤ ζ') (more : ∀ᶠ i in l, ∀ p, R i p → R' i p) : HasRules κ ζ' ν l R' :=
  let ⟨O, r, a, b, each, k⟩ := k; ⟨O, r, a, b, fun i => (each i).imp_right (κ.C.mono le le_rfl), (k.and more).mono fun _ k _ o s => k.2 _ (k.1 o s)⟩

def LatticeQuotientFamily.Stand (Q : LatticeQuotientFamily S) (c : Numbers P) (U : P → ℝ) (K : ℕ) (m e : ℝ≥0) (i : I) : Prop := ∀ j ⦃a⦄, Ahead (X.self.all.rich (S.h i)) K a → a.1 ≤ K • (S.h i).1 →
  IsRegular c.N c.δ m e (dom S i) (corner (dom S i) 0 (Q.V j i) a) ∧ c.Stands (Q.L i) (dom S i) e (corner (dom S i) 0 (Q.V j i) a) (Q.W U j i a)

end

set_option maxHeartbeats 2000000 in
theorem exists_gauged (d least : ℕ) [NeZero d] (lag : ℕ → ℕ := fun _ => 0) : ∃ (N o : ℕ) (c₀ : ℝ), (0 ≤ c₀ ∧ least ≤ o) ∧ ∀ᶠ k : ℕ in atTop, ∀ K ≥ N, ∃ (N' N₁ : ℕ) (C C₁ : ℝ≥0), 0 < N' ∧
    ∀ {P : Type} (J : Type) [Divisors P] [Nonempty P] [Fintype J] {X : Summit.Model P d} {H : (convex P).Convex}, IsLarge H.1 → ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ m, ∀ η > 0, ∀ η' ≥ C * η, ∀ y ≥ C * η',
    ∀ᶠ δ₁ : ℝ in 𝓝[>] 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ ε > 0, ∀ {I : Type} [Countable I] {B : Diagonal.Base X} {l : Filter I} {wide β s a} (S : Diagonal.Scales J B H.1 l), Suited wide β S N' ε s a (lag K) →
    ∃ U, IsConvex U ∧ (2 * d : ℝ) • H.1 ≤ U ∧ ∀ (Q : LatticeQuotientFamily S) {size}, Q.AreVeryRegular k N' δ m η size → ∃ 𝓣 : Finset ((P → ℝ) × ℝ), (∀ a ∈ 𝓣, IsConvex a.1 ∧ 0 < a.2) ∧
    ∀ {F₀} (κ : Diagonal.Kernel B wide β F₀), IsCell F₀ β → Agrees κ.S → (∀ a ∈ 𝓣, κ.C.EventuallyExchanges a.1 a.2) → ∃ (μ₁ : ℝ≥0) (θ₁ ν₁ : ℝ) (U₁ : _), 4 * θ₁ ≤ θ ∧
    letI c : Numbers P := ⟨N₁, 8 * (o + K), C₁, m + 2 * y, η', μ₁, δ₁, θ₁, ν₁, U₁⟩; (∀ᶠ i in l, Q.Stand c U (o + K) m (C * η) i) ∧ ∃ μ₀ > (0 : ℝ≥0), ∀ (α : Type) [Fintype α], ∀ ζ > 0, ∃ ν > 0,
    ∀ᶠ t in atTop, ∀ (f : ScaledKernel κ t) {ι : Type} [Fintype ι] (x : ι → Spot (S.limit Q.L) K o θ) (Δ : α → ∀ i, (Q.L i).host.Sub), (∀ k i, 0 ≤ (x k).c i) → HasRules κ ζ ν l fun i p =>
      (∀ g, c.IsTop (Q.L i) (dom S i) m y (Δ g i) → c.Gauges f (Q.L i) (dom S i) p y (Δ g i)) ∧ ∃ μ ∈ Set.Icc μ₀ μ₀⁻¹, ∃ e ≤ Fintype.card (Option ι × Option J) * (C * η), ∃ σ ≤ s * C * (η + a * size),
        (μ₁ ≤ 3 * μ ∨ lengths (Q.Γ i) 0 ≤ 2 * (e + C₁ * ((4 * C₁ + 2) * y + y))) ∧ Q.HasRowsAtPoints f U x N c₀ σ size μ (μ * e) i p := by
  classical
  obtain ⟨N, o, c₀, c0, sized⟩ := exists_sized d least lag
  refine ⟨N, o, c₀, c0, (eventually_stands d).mono fun k stands K long => ?_⟩
  obtain ⟨N₁, C₁, far, measures⟩ := exists_measures d (8 * (o + K))
  obtain ⟨n, N₂, C₂, stands⟩ := stands (o + K) N₁
  obtain ⟨N₃, C₃, C₄, -, pN, sized⟩ := sized K long n
  obtain ⟨C, ⟨l₁, l₂⟩, l₃, l₄⟩ := (((eventually_ge_atTop (((d + 2) ^ N₁ + 2) * more d N₁ + 1 : ℝ≥0)).and (eventually_ge_atTop (C₂ + (d + 1) * C₃))).and
    ((eventually_ge_atTop C₃).and (eventually_ge_atTop C₄))).exists
  refine ⟨N₂ + N₃, N₁, C, C₁, by omega, fun {P} J _ _ _ {X H} large δ pδ m η pη η' first y second => ?_⟩
  have C1 : 1 ≤ C := le_add_self.trans l₁
  have cost : C₂ * η + (d + 1) * (C₃ * η) ≤ C * η := le_of_eq_of_le (by ring) (mul_le_mul_left l₂ η)
  have tiny (c : ℝ) {ε} (p : 0 < ε) := (tendsto_nhdsWithin_of_tendsto_nhds (s := .Ioi 0) ((continuous_const_mul c).tendsto' 0 0 (mul_zero _))).eventually_le_const p
  filter_upwards [Ioc_mem_nhdsGT one_pos, tiny (2 * d) one_pos, tiny (2 * d * m) (NNReal.coe_pos.2 pη)] with δ₁ mem small thin
  refine ((sized J (X := X) large δ pδ m η pη).and eventually_mem_nhdsWithin).mono ?_; rintro θ ⟨⟨ε₁, p₁, sized⟩, pθ⟩
  have large' : IsLarge (eighth H).1 := Second.large_smul (by simp) large
  have less : (eighth H).1 ≤ H.1 := smul_le_of_le_one_left large.nonneg (by norm_num)
  obtain ⟨θ₁, ⟨ε₂, p₂, measures⟩, (pos : 0 < θ₁), half, narrow⟩ := ((measures (X := X) large' δ₁ mem (m + 2 * y) η' (pη.trans_le ((le_mul_of_one_le_left' C1).trans first))).and
    (eventually_mem_nhdsWithin.and ((tiny 4 pθ).and (tiny (4 * N₁ + 32) mem.1)))).exists
  refine ⟨min ε₁ ε₂, lt_min p₁ p₂, fun {I _ B l wide β s a} S suited => (sized S (suited.mono pN le_add_self (min_le_left ..))).imp fun U => .imp_right fun ⟨above, sized⟩ => ⟨above, fun Q size late => ?_⟩⟩
  have le (i) : H.1 ≤ (S.h i).1 := (le_add_of_nonneg_right (S.up i)).trans (S.eq i).ge; have up (i) := large.nonneg.trans (le i)
  obtain ⟨sizes, 𝓣, valid, sized⟩ := sized Q fun i => ⟨(late.quotient i).shorten (up i) le_add_self, late.keeps i⟩
  obtain ⟨𝓣', valid', measures⟩ := measures (I := I) (B := B)
  refine ⟨𝓣 ∪ 𝓣', Finset.forall_mem_union.2 ⟨valid, valid'⟩, fun {F₀} κ cell agrees trades => ?_⟩
  rw [Finset.forall_mem_union] at trades; obtain ⟨_, spans⟩ := suited.spans
  obtain ⟨U₁, -, above₁, shrinks, measures⟩ := measures spans (suited.mono pN le_add_self (min_le_right ..)).steady.areNear.eighth
  obtain ⟨μ₁, -, ν₁, pν, measures⟩ := measures κ cell agrees trades.2; obtain ⟨μ₀, pμ, sized⟩ := sized κ cell trades.1
  let c : Numbers P := ⟨N₁, 8 * (o + K), C₁, m + 2 * y, η', μ₁, δ₁, θ₁, ν₁, U₁⟩
  have allow (i) : c.Allow X (eighth H) (S.h i) y := ⟨less.trans (le i), large', above₁, shrinks, pos, narrow, mem.2, far, (mul_le_mul_left l₁ η').trans second⟩
  have third : C * η ≤ y := first.trans ((le_mul_of_one_le_left' C1).trans second)
  have stand : ∀ᶠ i in l, Q.Stand c U (o + K) m (C * η) i := sizes.mono fun i sizes j b ahead under => by
    obtain ⟨_, _, plain, early⟩ := late.early j i
    obtain ⟨_, tame⟩ : ∃ x, (Q.A i).Tame (S.T i) (N₂ + N₃) δ m η (Q.V j i) x := (late.quotient i).tame.elim fun _ k => j.rec ⟨_, k.2⟩ ⟨_, k.1⟩
    have wide ⦃D E⦄ (s) (m : s ∈ X.self.wideSec (E - D)) : Q.W U j i D ≤ (Q.W U j i E).comap ((Q.L i).w s) := (Q.L i).lattice_keeps m
    have sub : Q.W U j i (n • (S.h i).1) ≤ Q.W U j i ((n + θ) • (S.h i).1) := fun _ m => by
      simpa using wide (D := n • (S.h i).1) (E := (n + θ) • (S.h i).1) 1 (X.self.wide.one ((smul_nonneg (Set.mem_Ioi.1 pθ).le (up i)).trans_eq (by module))) m
    exact (stands (dom S i) (Q.L i) (c := c) (early.shorten (up i) le_self_add) plain (tame.shorten (up i) le_self_add) (j.rec ((late.quotient i).keeps _ (late.keeps i)) (late.keeps i)) pδ.1 pη
      (allow i) rfl (Boxes.isConvex_congr (Boxes.isConvex_add₂ (Boxes.isConvex_smul H.2 (7 / 8)) (B.convex (S.E i).2)) (by rw [S.eq, val_eighth]; module))
      small ((mul_right_comm ..).trans_le thin) le_self_add ((le_self_add.trans cost).trans first) (cost.trans third) wide
      (fun D => le_iSup_of_le .none (spanned_mono (le_of_eq_of_le (by rw [S.eq]; dsimp only [Option.elim]; module) (add_le_add le_rfl (add_le_add above le_rfl)))))
      ((Gauge.mono_left _ sub).trans (sizes j)) ahead under).imp (·.weaken le_rfl (le_self_add.trans cost)) (·.mono cost)
  refine ⟨μ₁, θ₁, ν₁, U₁, half, stand, μ₀, pμ, fun α _ ζ pζ => ?_⟩
  obtain ⟨ν, pν', sized⟩ := sized (min (ζ / 2) (ν₁ / 3)) (by positivity)
  have pos' : 0 < min ν (min (ζ / 2) (ν₁ / 3)) := by positivity
  obtain ⟨ξ, pξ, lt⟩ := exists_pos_mul_lt pos' (Finset.univ (α := Option α)).card
  have once : ξ ≤ (Finset.univ (α := Option α)).card * ξ := le_mul_of_one_le_left pξ.le (Nat.one_le_cast.2 Finset.univ_nonempty.card_pos)
  obtain ⟨b₁, b₂, b₃⟩ := And.intro (min_le_right ν (min (ζ / 2) (ν₁ / 3))) (And.intro (min_le_left (ζ / 2) (ν₁ / 3)) (min_le_right (ζ / 2) (ν₁ / 3)))
  refine ⟨_, sub_pos.2 lt, ((sized.and (measures ξ ⟨pξ, by linarith only [once, lt, b₁, b₃, pν]⟩)).and (eventually_ge_atTop 0)).mono ?_⟩
  rintro t ⟨⟨sized, measures⟩, t0⟩ f ι _ x Δ nonneg
  refine (((sized f x nonneg).mono (min_le_left ..)).and (pξ.le.trans once) ((measures f (dom S) Q.L (fun i => ⟨(add_le_add less le_rfl).trans (S.eq i).ge, S.up i⟩) S.deep).mono fun i k =>
    Forced.all (.univ : Finset (Option α)) fun g _ => Numbers.Measures.top (c := c) (m := m) k (allow i) t0 pξ.le le_rfl (g.elim ⊥ (Δ · i)))).imp (by linarith only [lt, b₁, b₂]) (stand.mono ?_)
  rintro i stand p ⟨⟨μ, big, size, ripe⟩, gauges, on, slight⟩
  replace gauges (g) := gauges g (Finset.mem_univ _) on (κ.C.mono (show _ ≤ ν₁ - ξ by linarith only [once, lt, b₁, b₃]) le_rfl slight)
  obtain ⟨regular, stand⟩ := stand true (a := 0) ⟨zero_mem _, by rw [sub_zero]; exact nsmul_mem (S := (convex P).Convex) (S.h i).2 _⟩ (nsmul_nonneg (up i) _)
  replace stand := stand.mono third; rw [mul_left_comm] at size ripe
  refine ⟨(gauges <| some ·), μ, big, _, mul_le_mul_right (mul_le_mul_left l₄ η) _, _, ?_,
    (gauges none ⟨_, regular.weaken le_rfl first, stand.keeps, stand.under.mono bot_le⟩).compare stand t0 (show 2 * θ₁ ≤ θ by linarith only [half, pos])
      ((row_le f (A := (Q.L i).host) le_rfl (smul_le_smul_of_nonneg_left less (mul_nonneg t0 (Set.mem_Ioi.1 pθ).le)) le_rfl).trans size), ripe⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 l₃) (zero_le_one.trans suited.one)) (add_nonneg η.2 (mul_nonneg suited.deep.1.le (NNReal.coe_nonneg _)))

end FormsAsCovers.Summit.Far.Slow
