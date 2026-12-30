import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.RegularLatticeScales
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.LatticeNorms

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Diagonal Seeds PartialClassEmbedding PartialClassEmbedding.Test Native LatticeTranslates
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H h : (convex P).Convex} {A : Native X} {N n : ℕ} {δ θ : ℝ} {m η : ℝ≥0} {U R : P → ℝ}

local notation "𝐇" => Tests.Space.polar H
local notation "𝐡" => Tests.Space.polar h

variable (X) in
theorem exists_plain (up : 0 ≤ H.1) : ∃ T : PartialClassEmbedding.Test (X.self.all.axes H), T.γ = 𝐇 ∧ T.IsPlain := ⟨{
  rich := X.self.all.rich H
  t := 0
  γ := 𝐇
  ξ t := eqn X.self.all (t • 𝐇)
  powers := ⟨fun _ => rfl, by rw [zero_smul]; exact Tests.Filtration.of_one, fun x y => (congrArg _ (one_mul 1).symm).trans
    (Tests.Filtration.of_mul (X.self.all.one (smul_nonneg y up)) (X.self.all.one (smul_nonneg x up)) (by module))⟩
  bound E _ := by simpa [PartialClassEmbedding.value] using E.norm_nonneg
  z := eqn X.self.all 𝐇
  irrelevant := (X.self.all.rich H).irrelevant 1 one_pos _ (by rw [one_smul]; exact Tests.Filtration.of_mem ..) },
    rfl, Tests.Filtration.value_of (X.self.all.one up), fun _ p => Tests.Filtration.value_of (X.self.all.one (smul_nonneg p.le up))⟩

theorem le_spanned (L : A.Limit) {Γ : L.host.Sub} (up : 0 ≤ U) : Γ ≤ spanned X.self.wide L.w Γ U := fun _ m => by simpa using mem_spanned (w := L.w) (X.self.wide.one up) m

variable (dom : H.1 ∈ Deg h) {Z : Deg h → A.Sub}

abbrev lift : Deg H →ₗ[ℝ] Deg h := IsPull.deg (pull := id) ⟨fun p => .inl ⟨p, fun _ => rfl⟩, id⟩ dom

variable (N δ m η Z) in
structure IsRegular : Prop extends A.Lattice Z where
  fair : IsNearlyRegularLattice (X.self.all.axes H) (A.action H).hom N (Z <| lift dom ·) η
  later : IsNearlyRegularLattice (X.self.all.axes H) (A.action H).hom (more d N) (fun D => Z (lift dom (D + (3 * d : ℝ) • 𝐇))) η
  margin : ∀ n ∈ Finset.Icc 1 N, 𝔤 (Z (lift dom ((n : ℝ) • 𝐇) + δ • 𝐡)) (Z (lift dom ((n : ℝ) • 𝐇))) ≤ η
  bounded : 𝔤 (Z (lift dom ((N : ℝ) • 𝐇))) ⊥ ≤ m

variable {dom}

namespace IsRegular

variable (k : IsRegular N δ m η dom Z) (le : H.1 ≤ h.1)
include k le

theorem exists_tame (pos : 0 ≤ δ) {T : PartialClassEmbedding.Test (X.self.all.axes H)} (plain : T.IsPlain) : ∃ x, A.Tame T N δ m (more d N * η) (Z <| lift dom ·) x :=
  have lattice : A.Lattice (Z <| lift dom ·) := ⟨fun a b => @k.maps (lift dom a) (lift dom b), fun _ => k.finite _⟩
  have one : η ≤ more d N * η := le_mul_of_one_le_left' (Nat.one_le_cast.2 lt_more.pos)
  ((acts_of_plain plain (A.action H)).exists_has (lattice.twist _).keeps k.later).imp fun _ has => ⟨lattice, k.fair.mono le_rfl one, has, fun n i =>
    (Gauge.mono_left _ (k.mono ((add_smul (n : ℝ) δ H.1).trans_le (add_le_add le_rfl (smul_le_smul_of_nonneg_left le pos))))).trans ((k.margin n i).trans (ENNReal.coe_le_coe.2 one)), k.bounded⟩

variable (L : A.Limit) (large : IsLarge H.1) (shrinks : Shrinks X U ((2 * d + θ) • H.1) θ) (pθ : 0 < θ) (small : (4 * N + 6) * θ ≤ δ) (one : δ ≤ 1) (far : n + 3 * d ≤ N)
include large shrinks pθ small one far

theorem size_le : 𝔤 (L.hull (Z (lift dom (d • 𝐇))) (U + ((n : ℝ) • H.1 + (δ / 4) • h.1))) ⊥ ≤ lengths (Z <| lift dom ·) n + η := by
  have pδ : 0 < δ := small.trans_lt' (by positivity); have up := large.nonneg
  obtain ⟨u, unit, into⟩ := shrinks (R := (n : ℝ) • H.1 + (δ / 4) • h.1) (Divisors.add_mem (Divisors.smul_mem n.cast_nonneg H.2) (Divisors.smul_mem (by positivity) h.2))
    (add_nonneg (smul_nonneg n.cast_nonneg up) (smul_nonneg (by positivity) (up.trans le)))
  rw [← Gauge.map_eq _ ((Module.End.isUnit_iff _).1 (unit.map L.w)).1, Submodule.map_bot, lengths, ENNReal.coe_toNNReal (k.finite _), add_comm _ (η : ℝ≥0∞)]
  refine (Gauge.mono_left _ ((Submodule.map_le_iff_le_comap.2 (spanned_mul into)).trans ((spanned_mono fun p => ?_).trans
    (L.hull_le (large.isBig h.2 le) k.toLattice (lift dom (d • 𝐇)) (lift dom ((n + 2 * d : ℝ) • 𝐇) + (δ - θ) • 𝐡) pθ)))).trans ?_
  · change (1 + θ) * ((2 * d + θ) * H.1 p + (n * H.1 p + δ / 4 * h.1 p)) ≤ (n + 2 * d) * H.1 p + (δ - θ) * h.1 p
    have a : 0 ≤ H.1 p := up p; have b := le p; have far : (n + 3 * d : ℝ) ≤ N := mod_cast far
    have first : θ * (n + 2 * d + 1 + θ) + (1 + θ) * (δ / 4) ≤ δ - θ := by
      have : (0 : ℝ) ≤ N * θ ∧ 0 ≤ d * θ := ⟨by positivity, by positivity⟩
      clear * - this pθ small one far; nlinarith
    linarith only [mul_le_mul_of_nonneg_right first (a.trans b), mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ θ * (n + 2 * d + 1 + θ))]
  rw [Gauge.closure_left]; refine (L.gauge_bot _).trans ?_
  have := k.margin (n + 3 * d) (Finset.mem_Icc.2 ⟨by have := NeZero.pos d; omega, far⟩); push_cast at this
  exact (Gauge.triangle ..).trans (add_le_add ((Gauge.mono_left _ (congrArg Z (by simp only [map_smul, map_nsmul]; module)).le).trans this) le_rfl)

theorem gap_le (keeps : ∀ D, L.Keeps (Z D)) (above : (2 * d : ℝ) • H.1 ≤ U) : 𝔤 (L.hull (Z (lift dom (d • 𝐇))) (U + ((n : ℝ) • H.1 + (δ / 4) • h.1)))
    (L.lim (Z (lift dom ((n + 3 * d : ℝ) • 𝐇)))) ≤ ↑((((d + 2) ^ N + 2) * more d N + 1) * η) := by
  have pδ : 0 < δ := small.trans_lt' (by positivity); have big : X.IsBig H := large.isBig H.2 le_rfl
  obtain ⟨T, -, plain⟩ := exists_plain X large.nonneg; obtain ⟨x, tame⟩ := k.exists_tame le pδ.le plain
  have size := k.size_le le L large shrinks pθ small one far
  have sub : L.hull (Z (lift dom (d • 𝐇))) ((n + 2 * d : ℝ) • H.1) ≤ L.hull _ (U + ((n : ℝ) • H.1 + (δ / 4) • h.1)) :=
    spanned_mono (le_of_eq_of_le (by module) (add_le_add above (le_add_of_nonneg_right (smul_nonneg (by positivity) (large.nonneg.trans le)))))
  have fin := ne_top_of_le_ne_top (by finiteness) ((Gauge.mono_left _ sub).trans size)
  grw [lengths, ENNReal.coe_toNNReal (k.finite _), tame.len_le L big (fun _ => keeps _) pδ.le far, ← Gauge.add_of_le _ sub bot_le, add_right_comm] at size
  have last := tame.margin (n + 3 * d) (Finset.mem_Icc.2 ⟨by have := NeZero.pos d; omega, far⟩); push_cast at last
  refine (Gauge.triangle ..).trans ((add_le_add (ENNReal.le_of_add_le_add_right fin size) (le_trans ?_ ((L.gauge ..).trans last))).trans_eq (by push_cast; ring))
  exact (Gauge.mono_left _ (by simpa using tame.hull_le L big (t := n + 2 * d) (θ := n + 3 * d + δ) 0 (by linarith only [pδ]))).trans_eq (Gauge.closure_left ..)

end IsRegular

variable (X) in
def AreNear (β : Set (X.self.Fn →ₒ X.self.Fn)) (H : P → ℝ) (ε : ℝ) : Prop := ∃ W ∈ ball X H ε, H ≤ W ∧ ∀ g ∈ β, ∃ ρ, LatticeTranslates.Moves (X := X) g ρ ∧ H ∘ ρ ∈ ball X H ε ∧ H ∘ ρ ≤ W

theorem _root_.FormsAsCovers.Summit.Diagonal.Scales.IsSteady.areNear {I κ : Type} {B : Diagonal.Base X} {H} {l : Filter I} {S : Scales κ B H l} {β ε s a lag} : S.IsSteady β ε s a lag → AreNear X β H ε
  | ⟨ρ, W, mem, le, k, _⟩ => ⟨W, mem, le, fun g m => ⟨ρ g, (k g m).1, (k g m).2.2⟩⟩

set_option maxHeartbeats 1200000 in
variable (d) in
theorem exists_le_and_shrinks (K : ℕ) : ∀ᶠ N : ℕ in atTop, ∃ C ≥ (1 : ℝ≥0), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H : (convex P).Convex}, IsLarge H.1 → ∀ m, ∀ η > 0,
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ ε > 0, ∀ ⦃β⦄, AreNear X β H ε → ∃ U, IsConvex U ∧ (2 * d : ℝ) • H.1 ≤ U ∧ Shrinks X U ((2 * d + θ) • H.1) θ ∧
      ∀ ⦃h dom δ⦄ ⦃A : Native X⦄ ⦃Z : Deg h → A.Sub⦄ (L : A.Limit), IsRegular (H := H) N δ m η dom Z → H.1 ≤ h.1 → 0 < δ → (∀ D, L.Keeps (Z D)) →
        ∃ (T : PartialClassEmbedding.Test (X.self.all.axes H)) (a : _), T.IsPlain ∧ L.host.TranslatesApproximateTest T H β K θ (m / η) (C * η) (L.hull (Z (lift dom (d • (convex P).polar H))) U) (lengths (Z <| lift dom ·)) a := by
  obtain ⟨J, more', calm⟩ := exists_translates d K
  filter_upwards [eventually_ge_atTop (after d 3 J + next d J + J + 3 * d + 2)] with N far
  refine ⟨(J * latticeLimitConstantCost d N J + ((d + 2) ^ N + 1)) * more d N + 1, le_add_self, fun {P _ X H} large m η pos => ?_⟩
  have tiny (c : ℝ) {ε} (p : 0 < ε) := (tendsto_nhdsWithin_of_tendsto_nhds (s := .Ioi 0) ((continuous_const_mul c).tendsto' 0 0 (mul_zero _))).eventually_le_const p
  have one : η ≤ more d N * η := le_mul_of_one_le_left' (Nat.one_le_cast.2 lt_more.pos)
  filter_upwards [Ioc_mem_nhdsGT one_pos, tiny (8 * d) one_pos, tiny (8 * d * m) (NNReal.coe_pos.2 (pos.trans_le one))] with θ mem small thin
  have big : X.IsBig H := large.isBig H.2 le_rfl; have up := large.nonneg; have pθ := mem.1
  obtain ⟨ε₁, p₁, calm⟩ := calm big up _ le_rfl θ mem (m / η); obtain ⟨ε₂, p₂, near⟩ := exists_nearby big pθ
  have balls {D} (k : D ∈ ball X H (min ε₁ ε₂)) : D ∈ ball X H ε₁ ∧ D ∈ ball X H ε₂ := by
    constructor <;> exact ⟨k.1, fun p => (k.2 p).imp_right (·.trans (mul_le_mul_of_nonneg_right (by simp) (X.weak_pos p).le))⟩
  refine ⟨_, lt_min p₁ p₂, fun β ⟨W, mem, above, labels⟩ => ⟨(2 * d + θ) • W, Divisors.smul_mem (by positivity) mem.1, smul_le_smul (le_add_of_nonneg_right pθ.le) above (by positivity) (up.trans above),
    Nearby.shrinks near ⟨H.2, fun p => ⟨up p, by simpa using (mul_pos p₂ (X.weak_pos p)).le⟩⟩ (balls mem).2 (by positivity), fun h dom δ A Z L k le pδ keeps => ?_⟩⟩
  obtain ⟨T, -, plain⟩ := exists_plain X up; obtain ⟨x, tame⟩ := k.exists_tame le pδ.le plain
  generalize eq : more d N * η = e at *
  have cost : e ≤ latticeLimitConstantCost d N J * e := le_mul_of_one_le_left' (le_add_self.trans (latticeLimitConstantCost_def d N J).ge)
  replace calm := (calm (h := H) convex_zero le_rfl (add_zero _).symm (tame.margins (θ := 2 * θ) (K := J) (m' := m / η) (e := latticeLimitConstantCost d N J * e) L big (by positivity) (by linarith only [small]) (by omega)
    ((div_mul_cancel₀ _ pos.ne').ge.trans (mul_le_mul_right (one.trans cost) _)) (le_trans (by linarith only [thin]) (NNReal.coe_le_coe.2 cost)))).2 plain
      ((tame.has_hull (b := J) L big (fun _ => keeps _) plain pδ (by omega)).mono le_rfl ((le_self_add (b := e)).trans_eq (by rw [latticeLimitConstantCost_def]; ring)))
  have : Nonempty (P → P) := ⟨id⟩
  choose! ρ moves inside under using labels
  have fits (g) (o : g ∈ β) : ∃ b, letI Λ := L.hull (Z (lift dom (d • (convex P).polar H))); Fits T K θ (m / η) (J * (latticeLimitConstantCost d N J * e)) (moved g L.w)
      (fun D => Λ ((D.1 + (2 * d : ℝ) • H.1) ∘ ρ g)) (fun n => (𝔤 (Λ ((n + 2 * d : ℝ) • H.1)) ⊥).toNNReal) b := by
    obtain ⟨_, _, _, _, _, k⟩ := calm (moves g o) (Pi.zero_comp _) (balls (inside g o)).1; exact ⟨_, k⟩
  choose! b fits using fits
  exact ⟨T, b, plain, tame.limit_translate_bound L big (fun _ => keeps _) pδ.le (by omega) ((le_self_add (b := η)).trans_eq (by rw [← eq]; ring))
    (fun g o => by grw [under g o, above]; exact le_of_eq (by module)) fits⟩

end FormsAsCovers.Summit.Far.Slow
