import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.RowLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.RegularLattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.GeneratedLattice

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Diagonal Seeds PartialClassEmbedding PartialClassEmbedding.Test Native Subquotient₃
open GaussianFoundations.TestsBoundedBy (odd)
open LatticeTranslates
open Pairing (Product.prod_mono Product.whole_mono)
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _
local notation "𝐩" => Tests.Space.polar

variable {P I : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H h : (convex P).Convex} {A : Native X} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ} {l : Filter I}

theorem eventually_each {α : I → Type} [∀ i, Nonempty (α i)] {p : ∀ i, α i → Prop} (h : ∀ γ : ∀ i, α i, ∀ᶠ i in l, p i (γ i)) : ∀ᶠ i in l, ∀ a, p i a :=
  (h fun i => Classical.epsilon (¬ p i ·)).mono fun i k a => by_contra fun n => Classical.epsilon_spec (p := (¬ p i ·)) ⟨a, n⟩ k

theorem spanned_gap (L : A.Limit) {Γ D E} {x : ℝ} {m : ℝ≥0} (cv : IsConvex D) (pos : 0 < x) (le : E ∈ Set.Icc D (D + x • D)) (size : 𝔤 (spanned X.self.wide L.w Γ E) ⊥ ≤ m) :
    𝔤 (spanned X.self.wide L.w Γ E) (spanned X.self.wide L.w Γ D) ≤ .ofReal (2 * d * x) * m := by
  obtain big | small := le_total 1 (2 * d * x)
  · exact ((Gauge.anti_right _ bot_le).trans size).trans (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 big))
  let h : (convex P).Convex := ⟨D, cv⟩
  have eq (a : Deg h) : spanned X.self.wide L.w Γ a = gen (X.self.wide.deg h) (IsAction.of (sec := fun g : Deg h => X.self.wide.sec g) L.w).hom Γ 0 a :=
    (spanned_le fun s m _ k => IsAction.hom_of (.of (sec := fun g : Deg h => X.self.wide.sec g) L.w) (g := a) m ▸ mem_gen (by rw [sub_zero]; exact Tests.Filtration.of_mem ..) k).antisymm <|
      gen_le fun x m v k => by rw [sub_zero] at m; rw [IsAction.hom_eq _ m]; exact mem_spanned (Tests.Filtration.value_mem m) k
  have growth : 𝔤 (spanned X.self.wide L.w Γ (𝐩 h + x • 𝐩 h).1) ⊥ ≤ .ofReal (1 + 2 * d * x) * 𝔤 (spanned X.self.wide L.w Γ (𝐩 h).1) ⊥ := by
    rw [eq, eq]; exact gen_growth (X.self.wide.rich h) pos small (by rw [sub_zero]; exact Set.mem_of_eq_of_mem (sub_self _) (zero_mem _))
  replace size := (Gauge.mono_left _ (spanned_mono le.1)).trans size
  refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (by simp) size) ((Gauge.add_of_le _ (spanned_mono le.1) bot_le).trans_le
    (((Gauge.mono_left _ (spanned_mono le.2)).trans growth).trans ?_))
  grw [ENNReal.ofReal_add_le, ENNReal.ofReal_one, one_add_mul, add_comm, ← size]; rfl

variable (P) in
structure Numbers where
  (N b : ℕ)
  (C m η μ : ℝ≥0)
  (δ θ ν : ℝ)
  U : P → ℝ

variable (c : Numbers P) (f : ScaledKernel κ t) (L : A.Limit) (dom : H.1 ∈ Deg h)

variable (H h) in
def Numbers.size (Γ : L.host.Sub) (n : ℕ) : ℝ≥0∞ := 𝔤 (spanned X.self.wide L.w Γ ((n : ℝ) • H.1 + (c.δ / 8) • h.1)) ⊥

structure Numbers.Measures (ζ : ℝ) : Prop where
  low ⦃p : κ.S.Rule⦄ ⦃Z Γ n⦄ ⦃y : ℝ≥0⦄ : p.RuleLiesOnSites (.range odd) → κ.C.Slight c.ν p.B → IsRegular c.N c.δ c.m c.η dom Z → (∀ D, L.Keeps (Z D)) → L.host.Full Γ →
    Γ ≤ L.hull (Z (lift dom (d • 𝐩 H))) (c.U + (c.δ / 8) • h.1) → lengths (Z <| lift dom ·) 0 ≤ 𝔤 Γ ⊥ + y → n ≤ c.b →
      ↑(c.μ * lengths (Z <| lift dom ·) n) ≤ 𝔤 (f.row L.host p ((t * (n + 2 * c.θ)) • H.1) Γ) ⊥ + ↑(c.μ * (c.C * (c.η + y)))
  high ⦃Γ⦄ ⦃T : Set Site⦄ : c.size H h L Γ (c.b + 3) ≤ c.m + c.η → T.Countable → ∃ r : κ.S.Rule, r.RuleLiesOnSites (.range odd \ T) ∧ κ.C.Slight ζ r.B ∧
    ∀ n ≤ c.b, 𝔤 (f.row L.host r ((t * (n + c.δ / 16)) • H.1) Γ) ⊥ ≤ c.μ * (c.size H h L Γ n + ↑(c.C * c.η))

variable {c f L dom}

theorem size_hull (V D n) : c.size H h L (L.hull V (D + (c.δ / 8) • h.1)) n ≤ 𝔤 (L.hull V (D + ((n : ℝ) • H.1 + (c.δ / 4) • h.1))) ⊥ :=
  Gauge.mono_left _ (spanned_le fun _ m => spanned_keeps (Summit.Model.Over.wideSec_mono (le_of_eq (by module)) m))

set_option maxHeartbeats 600000 in
theorem Numbers.Measures.sub {ζ} (k : c.Measures f L dom ζ) {p : κ.S.Rule} (odds : p.RuleLiesOnSites (.range odd)) (slight : κ.C.Slight (c.ν - ζ) p.B) {Γ Δ n} {y : ℝ≥0∞} (le : Γ ≤ Δ) (low : n ≤ c.b)
    (bound : c.size H h L Γ (c.b + 3) ≤ c.m + c.η) : letI len (p Γ) := 𝔤 (f.row L.host p ((t * (n + c.δ / 16)) • H.1) Γ) ⊥
    len p Δ ≠ ∞ → (∀ ⦃q : κ.S.Rule⦄, q.RuleLiesOnSites (.range odd) → κ.C.Slight c.ν q.B → len p Δ ≤ len q Δ + y) → len p Γ ≤ c.μ * (c.size H h L Γ n + ↑(c.C * c.η)) + y := fun fin firm => by
  obtain ⟨O, count, on⟩ := p.exists_on; obtain ⟨r, fresh, thin, short⟩ := k.high bound count
  have ker := sup_le_iff.1 (ker_le_mul κ.free fresh on)
  replace firm := firm ((fresh.mono Set.sdiff_subset).mul odds) (κ.C.mono (add_sub_cancel ζ c.ν).le subset_rfl (κ.C.union thin slight))
  replace short := short n low
  generalize (t * (n + c.δ / 16)) • H.1 = D at *
  exact (row_sub f (A := L.host) ker.2 le fin firm).trans (add_le_add ((row_le f (A := L.host) (D := D) (Γ := Γ) ker.1 le_rfl le_rfl).trans short) le_rfl)

variable {E : P → ℝ} {K : ℕ} {e ζ M : ℝ} {C : ℝ≥0}

variable (c L H h E) in
def Numbers.family (Γ : L.host.Sub) (a : ℝ × ℝ) : L.host.Sub := spanned X.self.wide L.w Γ ((c.δ / 16) • h.1 + (a.1 • H.1 + a.2 • c.θ • E))

theorem wide_family (Γ) : L.Wide H (c.θ • E) (c.family H h L E Γ) := fun _ _ _ k => spanned_keeps (Summit.Model.Over.wideSec_mono (le_of_eq (by module)) k)

variable (c d H h E) in
structure Numbers.Suit : Prop where
  large : IsLarge H.1
  sum : H + E ≤ h.1
  up : 0 ≤ E
  pos : 0 < c.θ
  small : (16 * c.N + 16) * c.θ ≤ c.δ
  one : c.δ ≤ 1
  far : c.b + 3 + 3 * d ≤ c.N

namespace Numbers.Suit

variable (s : c.Suit d H h E)
include s

omit [NeZero d] in
theorem le : H.1 ≤ h.1 := (le_add_of_nonneg_right s.up).trans s.sum

omit [NeZero d] in
theorem narrow : c.θ ≤ c.δ / 16 := by linarith only [s.small, mul_nonneg c.N.cast_nonneg s.pos.le]

theorem size (Γ) (n : ℕ) (o : n ≤ c.b + 3) {a : ℝ × ℝ} (u : a ≤ (n + c.δ / 16, n + c.δ / 16)) : 𝔤 (c.family H h L E Γ a) ⊥ ≤ c.size H h L Γ n := by
  refine Gauge.mono_left _ (((wide_family Γ).mono s.large.nonneg (smul_nonneg s.pos.le s.up) u).trans (spanned_mono ?_))
  have : (n + c.δ / 16) * c.θ ≤ c.δ / 16 := by
    linarith only [s.small, mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.2 ((le_add_right o).trans s.far)) (show c.δ / 16 ≤ 1 by linarith only [s.one])) s.pos.le]
  exact (add_le_add le_rfl (add_le_add le_rfl ((smul_smul _ c.θ E).trans_le (smul_le_smul_of_nonneg_right this s.up)))).trans
    (le_of_eq_of_le (by module) ((add_le_add (le_refl ((c.δ / 16) • h.1 + (n : ℝ) • H.1)) (smul_le_smul_of_nonneg_left s.sum (s.pos.le.trans s.narrow))).trans_eq (by module)))

theorem gap (cv : IsConvex E) {Γ a x} {m : ℝ≥0} (o : 0 ≤ a) (p : 0 < x) (bound : 𝔤 (c.family H h L E Γ (a + (x, x))) ⊥ ≤ m) :
    𝔤 (c.family H h L E Γ (a + (x, x))) (c.family H h L E Γ a) ≤ .ofReal (2 * d * (m / (c.δ / 16)) * x) := by
  have up := s.large.nonneg; have F0 := smul_nonneg s.pos.le s.up; have pδ := s.pos.trans_le s.narrow
  have rest : 0 ≤ a.1 • H.1 + a.2 • c.θ • E := add_nonneg (smul_nonneg o.1 up) (smul_nonneg o.2 F0)
  have step : x • (H.1 + c.θ • E) ≤ (x / (c.δ / 16)) • ((c.δ / 16) • h.1 + (a.1 • H.1 + a.2 • c.θ • E)) := by
    grw [← rest, add_zero, smul_smul, div_mul_cancel₀ _ pδ.ne', ← s.sum]
    exact smul_le_smul_of_nonneg_left (add_le_add le_rfl (smul_le_of_le_one_left s.up (by linarith only [s.narrow, s.one]))) p.le
  refine (spanned_gap L (x := x / (c.δ / 16)) (Divisors.add_mem (Divisors.smul_mem pδ.le h.2) (Divisors.add_mem (Divisors.smul_mem o.1 H.2)
    (Divisors.smul_mem o.2 (Divisors.smul_mem s.pos.le cv)))) (div_pos p pδ) ⟨(le_add_of_nonneg_right (smul_nonneg p.le (add_nonneg up F0))).trans_eq (by dsimp; module),
      le_of_eq_of_le (by dsimp; module) (add_le_add le_rfl step)⟩ bound).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul' m.coe_nonneg]; exact le_of_eq (congrArg _ (by ring))

set_option maxHeartbeats 800000 in
theorem measures (main : ∀ Γ, c.size H h L Γ (c.b + 3) ≤ c.m + c.η → Holds f L.host H c.b K e ζ c.ν c.θ (c.δ / 16) M c.μ (C * c.η) (c.family H h L E Γ))
    (calm : ∀ ⦃Z⦄, IsRegular c.N c.δ c.m c.η dom Z → (∀ D, L.Keeps (Z D)) → ∃ (T : PartialClassEmbedding.Test (X.self.all.axes H)) (a : _), T.IsPlain ∧
      L.host.TranslatesApproximateTest T H β K c.θ (c.m / c.η) (C * c.η) (L.hull (Z (lift dom (d • 𝐩 H))) c.U) (lengths (Z <| lift dom ·)) a)
    (shrinks : Shrinks X c.U ((2 * d + c.θ) • H.1) c.θ) (late : e ∈ Set.Icc 0 (t * c.θ)) (more : c.m ≤ M) (C1 : 1 ≤ C) (cost : c.C = (2 * K + 1) * C) : c.Measures f L dom ζ := by
  have up := s.large.nonneg; have pδ : 0 < c.δ := by linarith only [s.pos, s.narrow]
  have first (Γ) : Γ ≤ c.family H h L E Γ 0 := le_spanned L (add_nonneg (smul_nonneg (s.pos.le.trans s.narrow) (up.trans s.le)) (by simp))
  refine ⟨fun p Z Γ n y on slight k keeps full sub most low => ?_, fun Γ T bound count => ((main Γ bound).high count).imp fun r => .imp_right (.imp_right fun k n low => ?_)⟩; swap
  · exact ((row_le f (A := L.host) le_rfl (le_add_of_nonneg_left (smul_nonneg late.1 up)) (first Γ)).trans (k n low)).trans
      (mul_le_mul_right (add_le_add (s.size Γ n (le_add_right low) le_rfl) (ENNReal.coe_le_coe.2 (mul_le_mul_left ((le_mul_of_one_le_left' le_add_self).trans cost.ge) _))) _)
  have fat (n) (o : n ≤ c.b + 3) := (size_hull (c := c) _ c.U n).trans (k.size_le (n := n) s.le L s.large shrinks s.pos
    (by linarith only [s.small, s.pos, mul_nonneg c.N.cast_nonneg s.pos.le]) s.one ((add_le_add o le_rfl).trans s.far))
  have short (n) (o : n ≤ c.b + 3) : lengths (Z <| lift dom ·) n ≤ c.m := ENNReal.toNNReal_mono ENNReal.coe_ne_top
    ((Gauge.mono_left _ (k.mono (smul_le_smul_of_nonneg_right (show (n + 3 * d : ℝ) ≤ c.N from mod_cast (add_le_add o le_rfl).trans s.far) up))).trans k.bounded)
  obtain ⟨T, a, plain, calm⟩ := calm k keeps
  have inside : L.hull (Z (lift dom (d • 𝐩 H))) c.U ≤ L.hull (Z (lift dom (d • 𝐩 H))) (c.U + (c.δ / 8) • h.1) :=
    spanned_mono (le_add_of_nonneg_right (smul_nonneg (div_nonneg pδ.le (by simp)) (up.trans s.le)))
  generalize L.hull (Z (lift dom (d • 𝐩 H))) (c.U + (c.δ / 8) • h.1) = Δ at fat sub inside
  have := (main Δ ((fat _ le_rfl).trans (add_le_add (ENNReal.coe_le_coe.2 (short _ le_rfl)) le_rfl))).low on slight Γ (sub.trans (first _)) n low plain full
    (fun g o => (calm g o).imp fun _ => .imp_right (.imp_right fun k s j => (k s j).trans (Submodule.comap_mono (inside.trans (first _)))))
    (((s.size Δ 0 (by simp) (a := (c.θ, c.θ)) (by simpa using s.narrow)).trans (fat 0 (by simp))).trans (add_le_add le_rfl (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' C1))))
    ((NNReal.coe_le_coe.2 (short n (le_add_right low))).trans more) most
  refine this.trans (add_le_add (row_le f (A := L.host) le_rfl ?_ le_rfl) (ENNReal.coe_le_coe.2 ?_))
  · rw [← add_smul]; exact smul_le_smul_of_nonneg_right (by linarith only [late.2]) up
  nth_grw 1 [le_mul_of_one_le_left' (a := y) C1]; exact le_of_eq (by rw [cost]; ring)

end Numbers.Suit

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_measures (b : ℕ) : ∃ (N : ℕ) (C : ℝ≥0), b + 3 + 3 * d ≤ N ∧ ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H : (convex P).Convex},
    IsLarge H.1 → ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ m, ∀ η > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ ε > 0, ∀ {I : Type} {B : Diagonal.Base X}, ∃ 𝓣 : Finset ((P → ℝ) × ℝ), (∀ a ∈ 𝓣, IsConvex a.1 ∧ 0 < a.2) ∧
    ∀ {𝔅 wide β}, B.Spans 𝔅 wide → AreNear X β H ε → ∃ U, IsConvex U ∧ (2 * d : ℝ) • H.1 ≤ U ∧ Shrinks X U ((2 * d + θ) • H.1) θ ∧
    ∀ {F₀} (κ : Diagonal.Kernel B wide β F₀), IsCell F₀ β → Agrees κ.S → (∀ a ∈ 𝓣, κ.C.EventuallyExchanges a.1 a.2) → ∃ μ > 0, ∃ ν > 0, ∀ ζ ∈ Set.Ioc 0 ν, ∀ᶠ t in atTop,
    ∀ (f : ScaledKernel κ t) {l : Filter I} {E : I → B.cone} {h : I → (convex P).Convex} (dom : ∀ i, H.1 ∈ Deg (h i)) {A : I → Native X} (L : ∀ i, (A i).Limit),
      (∀ i, H + (E i).1 ≤ (h i).1 ∧ 0 ≤ (E i).1) → Tendsto E l B.deep → ∀ᶠ i in l, Numbers.Measures ⟨N, b, C, m, η, μ, δ, θ, ν, U⟩ f (L i) (dom i) ζ := by
  obtain ⟨K, main⟩ := exists_lengths d b
  obtain ⟨N, ⟨C, C1, calm⟩, far⟩ := ((exists_le_and_shrinks d K).and (eventually_ge_atTop (b + 3 + 3 * d))).exists
  refine ⟨N, (2 * K + 1) * C, far, fun {P _ X H} large δ ⟨pδ, one⟩ m η pos => ?_⟩
  filter_upwards [calm (X := X) large m η pos, Ioc_mem_nhdsGT (by positivity : 0 < δ / (16 * N + 16))] with θ ⟨ε, pε, calm⟩ ⟨pθ, small⟩
  rw [le_div_iff₀' (by positivity)] at small
  have zero : (0 : ℝ) ≤ N * θ := by positivity
  have narrow : θ ≤ δ / 16 := by linarith only [small, zero]
  obtain ⟨M, eM⟩ : ∃ M : ℝ≥0, M = (m + η : ℝ≥0) / (δ / 16) := ⟨⟨_, by positivity⟩, rfl⟩
  have more : ((m + η : ℝ≥0) : ℝ) ≤ M := eM ▸ le_div_self (by positivity) (by positivity) (by linarith only [one])
  refine ⟨ε, pε, fun {I B} => ?_⟩
  obtain ⟨𝓣, fit, main⟩ := main (I := I) (B := B) (τ := b + 2) (ω := (2 * d * M * ·)) (η := C * η) large M.coe_nonneg ((continuous_const_mul _).tendsto' 0 0 (mul_zero _)) pθ
    narrow (by linarith only [one]) (by positivity)
  refine ⟨𝓣, fit, fun {𝔅 wide β} spans near => (calm near).imp fun U ⟨cv, above, shrinks, calm⟩ => ⟨cv, above, shrinks, fun κ cell agrees trades => ?_⟩⟩
  obtain ⟨μ, pμ, ν, pν, main⟩ := main κ cell agrees trades; obtain ⟨e, main, e0⟩ := (main.and (eventually_ge_atTop 0)).exists
  refine ⟨μ, pμ, ν, pν, fun ζ mem => ?_⟩
  filter_upwards [main ζ mem, (tendsto_id.atTop_mul_const pθ).eventually_ge_atTop e] with t main (late : e ≤ t * θ) f l E h dom A L eq deep
  let c : Numbers P := ⟨N, b, (2 * K + 1) * C, m, η, μ, δ, θ, ν, U⟩
  have up := large.nonneg; have s (i) : c.Suit d H (h i) (E i) := ⟨large, (eq i).1, (eq i).2, pθ, small, one, far⟩
  let F (i) : B.cone := ⟨θ • (E i).1, B.cone.smul_mem pθ.le (E i).2⟩
  have F0 (i) : 0 ≤ (F i).1 := smul_nonneg pθ.le (eq i).2
  choose T plain using fun i => exists_plain X (H := ⟨_, Divisors.add_mem H.2 (B.convex (F i).2)⟩) (add_nonneg up (F0 i))
  let S : Diagonal.Scales Empty B H l := ⟨F, _, fun _ => rfl, tendsto_atTop.2 fun G => deep.eventually (B.eventually_le G pθ), F0, T, (plain · |>.symm), fun _ => Empty.elim⟩
  let α (i) := {Γ // c.size H (h i) (L i) Γ (b + 3) ≤ m + η}
  have some (i) : Nonempty (α i) := ⟨⊥, (Gauge.eq_zero _ (spanned_le (by simp))).trans_le zero_le⟩
  have rows (Γ : ∀ i, α i) : (S.limit L).Rows wide (b + 2) M (2 * d * M * ·) fun a i => c.family H (h i) (L i) (E i) (Γ i).1 a := by
    have bound (i) {a : ℝ × ℝ} (u : a ≤ ((b : ℝ) + 2 + 1, (b : ℝ) + 2 + 1)) : 𝔤 (c.family H (h i) (L i) (E i) (Γ i).1 a) ⊥ ≤ ↑(m + η) :=
      have : (b + 2 + 1 : ℝ) ≤ (b + 3 : ℕ) + δ / 16 := by push_cast; linarith only [pδ]
      ((s i).size _ _ le_rfl (u.trans ⟨this, this⟩)).trans (Γ i).2
    refine spans.rows S large (W := fun i => c.family H (h i) (L i) (E i) (Γ i).1) (fun i => wide_family (c := c) _)
      (.of_forall fun i => (bound i le_rfl).trans (ENNReal.ofReal_coe_nnreal.ge.trans (ENNReal.ofReal_le_ofReal more))) fun a o x p small => .of_forall fun i => ?_
    have x1 : x ≤ 1 := (le_mul_of_one_le_left p.le (one_le_mul_of_one_le_of_one_le one_le_two (Nat.one_le_cast.2 (NeZero.pos d)))).trans small
    rw [eM]; exact (s i).gap (B.convex (E i).2) o.1 p (bound i (add_le_add o.2 (Prod.mk_le_mk.2 ⟨x1, x1⟩)))
  filter_upwards [eventually_each (p := fun i (Γ : α i) => Holds f (L i).host H b K e ζ ν θ (δ / 16) M μ (C * η) (c.family H (h i) (L i) (E i) Γ.1))
    fun Γ => main f (S.limit L) (rows Γ)] with i main
  exact (s i).measures (fun Γ k => main ⟨Γ, k⟩) (fun _ k => calm (L i) k (s i).le pδ) shrinks ⟨e0, late⟩ ((NNReal.coe_le_coe.2 le_self_add).trans more) C1 rfl

end FormsAsCovers.Summit.Far.Slow
