import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.ShrinkingWidth
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.Main
import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.FrameMeasures
import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary
open Filter Topology Grand Grand.Limit Grand.Cusp RamanujanBound.Cusp RamanujanBound.Change Boundary.Whittaker
open Bars (Whole Long)
open scoped Matrix
variable {P : Type} {n j : ℕ} [HasField n] [Divisors P] {S : Support P n} {E : Type*} [Values E] [Values.IsComplete E] {t : AdelicVector n} {c : P → Chain n} {τ : P → ℝ}

def width (i : ℕ) : ℝ := 1 / (i + 1)

theorem width_pos (i) : 0 < width i := Nat.one_div_pos_of_nat

variable (S t) in
structure LiesOn : Prop where
  units : HasUnits S.chain
  fixed (p) : (S.chain p).IsFixed
  cells : ∀ᶠ i in atTop, Bars.OnHorocycle S (width i) t

def Degree.lattices (I : Degree S E) (h : LiesOn S t) (e : j + 1 = frank n) (i : ℕ) : (GA (frank n) (Fld n) → ℝ) → E :=
  (I.measures (.second h.units h.fixed (width_pos i))).group e

structure Degree.Ignores (I : Degree S E) (h : LiesOn S t) (e : j + 1 = frank n) (f : GA (frank n) (Fld n) → ℂ) (r : ℝ) : Prop where
  le {A C W ε} : (∀ V, SumsTo (r + 1) A 0 1 V → ∀ᶠ i in atTop, |I.lattices h e i V| ≤ C) → SumsTo r A (fun g => (f g).re) ε W → 0 < ε →
    ∀ᶠ i in atTop, |I.lattices h e i W| ≤ (2 * ε) • C
  eq_zero {A C} (L : (GA (frank n) (Fld n) → ℝ) →ₗ[ℝ] E) : (∀ F, IsLow (r + 1) A 1 F → |L F| ≤ C) →
    (∀ W, Continuous W → HasCompactSupport W → (∀ g, W g ≠ 0 → |detPos g| ≤ r + 1) →
      ∀ᶠ i in atTop, I.lattices h e i W = L fun g => ∑' γ, W (RamanujanBound.Cusp.global γ * g)) → L (fun g => (f g).re) = 0

universe u in
variable (c τ t) in
def Vanishes (Ω : Set P) : Prop := ∀ {P' : Type} [Divisors P'] (ι : P' → P) (S : Support P' n), (∀ p, ι p ∈ Ω) → S.chain = c ∘ ι → S.band = τ ∘ ι →
  ∀ {E : Type u} [Values E] [Values.IsComplete E] (I : Degree S E) (h : LiesOn S t) {j} (e : j + 1 = frank n) f r, IsCusp f → Cusp.Decays f → (∀ g, f g ≠ 0 → |detPos g| ≤ r) →
    I.Ignores h e f r

theorem exists_vanishes (𝒜 : Filter P) [CountableInterFilter 𝒜] (units : HasUnits c) (fixed : ∀ p, (c p).IsFixed) (whole : ∀ᶠ p in 𝒜, Whole (c p))
    {m : GL (Fin n) ℚ} (diag : ∀ i j, Bars.block i ≠ Bars.block j → m i j = 0)
    (lower : ∀ g, ∃ ε > 0, ∃ N ≠ 0, ∃ R Z, Small c Z ∧ ∀ᶠ p in 𝒜, ∀ ρ, Long ((𝔸.ratGL m * resGL n g) • c p) ε N ρ → ρ ≤ R * τ p + Z p) (nz : t ≠ 0) :
    ∃ Ω ∈ 𝒜, Vanishes t c τ Ω := by
  obtain ⟨j, e⟩ := Nat.exists_add_one_eq.2 (HasField.fieldRank_pos n)
  choose ε pos N ne R Z small lower using lower
  let U (i g) := {Λ | ∀ {P' : Type} [Divisors P'] (ι : P' → P) (S : Support P' n), S.chain = c ∘ ι → (∀ p, Whole (S.chain p)) →
    (∀ φ, S.IsDiv (earlyHalf S.chain (width i) φ)) → Bars.OnHorocycle S (width i) t → Bars.BarsLE S (𝔸.ratGL m * resGL n g) (ε g) (N g) →
      Good (earlyHalf S.chain (width i)) (mirrorHalf S.chain (width i)) S j 0 Λ}
  choose T _ count cover using fun i => TopologicalSpace.countable_cover_nhdsWithin (s := {g | U i g ∈ 𝓝 (Fin.tail (rows e g))})
    (f := fun g => (fun x => Fin.tail (rows e x)) ⁻¹' U i g) fun g h => nhdsWithin_le_nhds ((continuous_rows e).finTail.tendsto g h)
  refine ⟨_, whole.and (eventually_countable_forall.2 fun i => (eventually_countable_ball (count i)).2 fun g _ => lower g), ?_⟩
  intro P' _ ι S mem chain band E _ _ I h j' e' f r cusp decays det
  obtain rfl : j = j' := by omega
  replace whole (p) : Whole (S.chain p) := chain ▸ (mem p).1
  have horo : ∀ᶠ i in atTop, Horocycle S (earlyHalf S.chain (width i)) (mirrorHalf S.chain (width i)) t := h.cells.mono fun i cells =>
    have leg := Leg.second h.units h.fixed (width_pos i)
    ⟨.of_apart h.units h.fixed leg.pos fun _ => Bars.apart h.units h.fixed whole leg.pos, spans_half leg.units leg.fixed leg.pos (fun _ _ => rfl) leg.small,
      fun b => (cells _ b).imp fun _ x => ⟨x.1, 0, .zero, by simpa using x.2.2⟩⟩
  have good (K) (k : IsCompact K) : ∀ᶠ i in atTop, ∀ g ∈ K, g.1 *ᵥ t = Pi.single 0 1 →
      Good (earlyHalf S.chain (width i)) (mirrorHalf S.chain (width i)) S j 0 (Fin.tail (rows e g)) := by
    filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall width_pos⟩).eventually
      (Bars.eventually_good units fixed diag k e), h.cells] with i near cells g m q
    obtain ⟨g', m', u⟩ := Set.mem_iUnion₂.1 (cover i (near g m t (q.trans (by ext1; simp [Pi.single_apply])) _ (pos g) _ (ne g)))
    obtain ⟨M, z, C, p, le⟩ := small g'
    exact u ι S chain whole (isDiv_earlyHalf h.units h.fixed (width_pos i)) cells
      ⟨R g', Z g' ∘ ι, ⟨M, z, C, p, chain ▸ fun p => le (ι p)⟩, chain ▸ band ▸ fun p => (mem p).2 i g' m'⟩
  exact ⟨eventually_group_le horo nz good _ cusp decays det, fun L a b => eq_zero_of_group horo nz good _ cusp decays det L a b⟩

open FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders
variable [NeZero n] [IsGauss (Fld n)] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))]

def thetaProfileOrder (p : Pair n) : ℝ := max (p.det.val (thetaUnit (base n) 0)) 0

theorem graph_le_thetaProfileOrder (p : Pair n) (σ) : graph p.det σ * profile (base n) σ ≤ thetaProfileOrder p := by
  by_cases z : graph p.det σ = 0
  · simp [z, thetaProfileOrder]
  simpa using le_max_of_le_left (c := 0) (le_hasSum (hasSum_thetaUnit p.det_fixed (isFinite_of_graph p.det_fixed z) 0) σ
    fun _ _ => mul_nonneg (graph_nonneg ..) (profile_pos (le_two (base n)) _).le) |>.trans_eq (c := thetaProfileOrder p) rfl

variable (P : Type) [PairPlaces n P]

theorem isProfile_thetaProfileOrder : Lower.IsProfile fun p : P => thetaProfileOrder (pair p) where
  flat := (FlatOn.of_unit ((PairPlaces.dets P).unit (thetaUnit (base n) 0).1)).congr fun p z => .symm <| max_eq_left <|
    (hasSum_thetaUnit (pair p).det_fixed ((pair p).isFinite_det.2 z) 0).nonneg fun _ => mul_nonneg (graph_nonneg ..) (profile_pos (le_two (base n)) _).le
  nonneg _ := le_max_right ..
  le R :=
    let b : ContDiffBump (0 : ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by simp⟩
    have ⟨K, pK, le⟩ := exists_le_profile (d := base n) (le_two (base n)) b.continuous b.hasCompactSupport
    ⟨K, by positivity, fun σ l p => by
      have e : b σ = 1 := b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (l.le.trans ((le_abs_self R).trans (lt_add_one _).le)))
      grw [← graph_le_thetaProfileOrder _ σ, mul_left_comm]
      exact le_mul_of_one_le_right (graph_nonneg ..) (by simpa [e] using le σ)⟩

variable (two : 2 ≤ frank n) (whole : ∀ᶠ p in almost P, Whole (pair p).chain) (nz : t ≠ 0)
include two whole nz

theorem exists_vanishes_finite : ∃ Ω ∈ almost P ⊓ 𝓟 {p | (pair p).chain.z = 0}, Vanishes t (fun p => (pair p).chain) (fun p => thetaProfileOrder (pair p)) Ω :=
  have h := PairPlaces.chains P
  have ⟨ε, p, _, R, low⟩ := (isProfile_thetaProfileOrder P).finite two whole
  exists_vanishes _ ⟨h.unit, h.bound⟩ h.fixed (whole.filter_mono inf_le_left) (Lower.squares n).block (fun g => ⟨ε, p, 2, two_ne_zero, R (resGL n g), 0, .zero,
    eventually_inf_principal.2 (low.mono fun _ le z => by simpa using le z _ (restrictScalarsGL_mem n g))⟩) nz

theorem exists_vanishes_of_leaf (leaf : Lower.OnLeaf fun p : P => thetaProfileOrder (pair p)) :
    ∃ Ω ∈ almost P, Vanishes t (fun p => (pair p).chain) (fun p => thetaProfileOrder (pair p)) Ω :=
  have h := PairPlaces.chains P
  exists_vanishes _ ⟨h.unit, h.bound⟩ h.fixed whole (Lower.squares n).block ((isProfile_thetaProfileOrder P).lower two whole leaf) nz

end FormsAsCovers.Boundary
