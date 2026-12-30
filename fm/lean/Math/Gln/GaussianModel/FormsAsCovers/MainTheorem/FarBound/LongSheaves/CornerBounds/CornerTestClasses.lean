import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.PairedTopParts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.Widths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.LowAndWideClasses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.AxisIndependence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Far.End
open GaussianFoundations GaussianFoundations.Laurent Filter Topology NumberField _root_.FormsAsCovers.Summit.Far.Line
open GaussianFoundations.TestsBoundedBy (even)
open Grand.Limit (Divisors)
open Grand.Variety (ev emb)
open Cone (steps)
open Wild.Base (surface Fn ConstantUltraPower)
open Lift (huge)
open Lift.Worlds (ruleOf weight projections)
open scoped NNReal FormsAsCovers.Summit.Far.Cone

variable {P P' P₀ ι E α : Type} [Divisors P] [Divisors P'] [Graph.Meets 1 P₀] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' o N dim : ℕ} [NeZero d] [NeZero d'] [AddCommGroup E] [Module ℚ E]
  [Countable E] {X₀ : Summit.Model P₀ 2} {Y : X₀.Over} [Algebra ℚ (Fn Y)] {b : Far.Scales.Band P'} {τ : Far.Torus E X₀} {p : Bool → Far.Scales.Point b} [Grand.HasField o]
  [IsPrincipalIdealRing (𝓞 (Grand.Fld o))] [NeZero o] [NeZero N] [Graph.IsGauss (Grand.Fld o)] {G : Tests.Hecke.Good o N} {pr : P' → Graph.Pair o} {guides : Finset (Option ℝ)}
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Line.Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {U : Line.Widths ι d d'} {L : Levels f.lines H H'}
  [Fintype α] [DecidableEq α] {list : Option α → Subquotient₃.Terms X X'} {S : Diagonal.Pairing X'} {π : Far.Lined ι X X'} {Λ₀ Λ Λ' : Degrees (ConstantUltraPower Y) (Fn Y)} {δ : π.link.Lowering S Λ₀} {t : ℝ} {V : P' → ℝ}
  {s : Subquotient₃.Script list δ U.N (t • L.fits.mid L.h) V} {fl : Subquotient₃.Flow X Λ t} {u : ∀ c, ∃ (d : ℕ) (s : (Fn Y)ˣ), ∀ x ∈ Λ₀.sec c, s.1 * x ∈ Λ.sec d}
  {u' : ∀ c, ∃ (d : ℕ) (s : (Fn Y)ˣ), ∀ x ∈ Λ.sec c, s.1 * x ∈ Λ'.sec d} {σ : Scalars f E (s.frame u fl u').act} {r : PrimeToPointPath Y σ.Ω σ.ord τ.ord p} (c : r.Classes U L σ)
  (ρ : Ray U.N (centred U.N (L.fits.mid L.h)) (L.fits.mid L.h) (s.frame u fl u')) (ν : r.Node G pr guides) {lineTestList : List (Far.Scales.LinePolynomialData d' b)} (W : Global.Walls f lineTestList)
  {T : Far.Steady.Strip σ.Ω} (st : Stairs T τ Y dim) (μ : Far.Torus E X) (γ : X.k →ₒ ConstantUltraPower Y) (κ : ℝ≥0) (a tilt : ℝ)

local notation "𝐀" => X'.self.all.rich H'

variable {c ρ ν W st μ γ κ a tilt} {n w k wall i k₁ k₂ N' : ℕ} {height : ℚ} {e R B C₁ C₂ : ℝ} {G' : ℝ≥0} {top : Far.Steady.Top U.N n wall height e R B W σ T L}

variable (U k₁ k₂ N' C₁ C₂ G') in
structure Counts : Prop where
  lifts : Subquotient₃.HasLifts d' k₁ C₁
  twins : Double.HasAgreeingTests d' k₂ C₂
  rounds : HasRounds ι d d' N' U.N G'
  range : ∀ a ∈ [k₁, k₂], (d' < a ∧ a < U.z.N) ∧ a ≤ U.N
  long : 3 * Wide.radius U.z + d + 6 ≤ U.N ∧ k₁ < N'
  big : huge d' ≤ U.z.N

variable (ι d d') in
theorem exists_counts (least : ℕ) : ∃ (U : Line.Widths ι d d') (k₁ k₂ N' C₁ C₂ G' : _), Counts U k₁ k₂ N' C₁ C₂ G' ∧ U.IsWide ∧ huge d' ≤ U.z.N ∧ least ≤ U.z.N := by
  obtain ⟨⟨k₁, l₁, C₁, -, lifts⟩, k₂, l₂, C₂, -, twins⟩ := And.intro (Subquotient₃.exists_lifts d') (Double.exists_hasAgreeingActions d')
  have order := (Lift.numbers d').wide
  obtain ⟨⟨e, e0, rounds⟩, a, a1, lands⟩ := And.intro (eventually_rounds ι d d' (L := (Lift.numbers d').N + 1) (by rw [Finset.mem_Icc]; omega)) (eventually_lands ι d d')
  obtain ⟨G, G0, more⟩ := eventually_rounds ι d d' (L := k₁ + (Lift.numbers d').N + 1) (by rw [Finset.mem_Icc]; omega)
  obtain ⟨N, all⟩ := eventually_atTop.1 (rounds.and (lands.and more))
  obtain ⟨z, le⟩ := exists_sizes d d' (Fintype.card ι) (least + k₁ + k₂ + ⌈huge d'⌉₊ + (Lift.numbers d').N + N + 1)
  obtain ⟨M, eq⟩ : ∃ M : ℕ+, (M : ℕ) = z.M + 6 * z.N + 7 * d + 12 := ⟨⟨_, Nat.succ_pos _⟩, rfl⟩
  obtain ⟨rounds, lands, more⟩ := all (4 * M) (by omega)
  exact ⟨⟨_, 4 * M, { z with M, le := z.le.trans (by omega) }, ⟨e, e0, rounds.pencils⟩, ⟨a, a1, lands⟩, Nat.lt_succ_self _, by omega, by dsimp only; omega⟩, k₁, k₂, _, C₁, C₂, ⟨G, G0⟩,
    ⟨lifts, twins, more, by simp; omega, by dsimp only [Wide.radius]; omega, Nat.ceil_le.1 (show _ ≤ z.N by omega)⟩,
    ⟨⟨e, e0, rounds⟩, Nat.ceil_le.1 (show _ ≤ 4 * (M : ℕ) by omega)⟩, Nat.ceil_le.1 (show _ ≤ z.N by omega), show _ ≤ z.N by omega⟩

variable {𝓑 : Diagonal.Base X'} {cone : (P' → ℝ) → ℝ → 𝓑.cone} {𝓢 : S.Scene cone} [Algebra ℚ 𝓢.R] [RamanujanBound.BigLength 𝓢.R] {φ : Fn Y →+* Module.End 𝓢.R 𝓢.N}
  {χ : Fn Y →+* Module.End (Subquotient₃.valuesOf 𝓢).R (Subquotient₃.Block α → 𝓢.N)} {blocks : Subquotient₃.Block α → Submodule 𝓢.R 𝓢.N} {Y' Z Z' : Submodule 𝓢.R 𝓢.N} {ε ζ m η θ : ℝ≥0} {rule : S.Rule}
  {L₀ : Levels f.lines H H'} {width : ℕ} {V₀ V₁ V₂ : Wide.Widths (Fn Y)}

variable (n k L₀ st) in
structure IsKept {Λ₁ : Degrees (ConstantUltraPower Y) (Fn Y)} {v} (x : Wide.Piece (Λ' := Λ₁) ε s fl u v φ χ V₀ V₁ V₂ blocks Y' Z') : Prop where
  scalar (ψ : σ.Ω) : ∃ z ∈ Subring.center X.self.Fn, Wide.IsScalar s fl u v φ z (σ.χ ψ)
  keeps : ∀ y ∈ Cone.contracted (surface Y ⊤) (st.foot.R (st.j n)), x.hi ≤ x.hi.comap (χ y) ∧ .pi .univ x.lo ≤ (Submodule.pi .univ x.lo).comap (χ y)
  kills (j : ℕ) : ∀ y ∈ (surface Y ⊤).sec (k • st.foot.R (st.j n) + j • (st.foot.R (st.j n))⁺), x.hi ≤ (Submodule.pi .univ x.lo).comap (χ y)
  low : ∀ y ∈ L₀.kill, ∃ (g : Deg H') (ψ : σ.Ω), (X'.self.all.cox H').form g = y ∧ 0 ≤ g.1 ∧ σ.ord ψ ∘ f.lines.zero ≤ g.1 ∘ f.lines.zero ∧
    (σ.χ ψ).1 ∈ Cone.contracted (surface Y ⊤) (st.foot.R (st.j n)) ∧ x.hi ≤ (Submodule.pi .univ x.lo).comap (χ (σ.χ ψ))

namespace Setting
variable (h : Setting (lineTestList := lineTestList) c ρ ν st μ γ κ a tilt) (crowns : TopClassFitsWindow st a tilt w k top)
include h crowns

theorem widen {e' m' j : ℕ} {C : Deg H} (le : j ≤ W.depth n ∧ (T.core σ.ord j)⁻ ∈ Deg H') : C.1 ∈ Set.Icc 0 ((e' • b.z + m' • (T.core σ.ord j)⁻) ∘ f.lines.zero) →
    Wide.Widens (F := s.frame u fl (h.chart n)) C (widths e' m' j μ h.leads.cuts) { ρ with } :=
  widens (st := st) h.grounded h.leads.onto h.suits.sec (s.frame u fl (h.chart n)).isRing.tame ⟨top.mem.1, le.2⟩ (le.1.trans crowns.depth.ge)

theorem top_le (D₀ : (surface Y ⊤).Excess) : (L.fits.mid top.g).1 ∈ Set.Icc 0 ((⌈e⌉₊ • b.z + top.exists_le.choose • (T.core σ.ord (W.depth n))⁻) ∘ f.lines.zero) :=
  (letters_eq top h.grounded (h.follows crowns D₀) (s.frame u fl (h.chart n)).isRing.tame h.leads.cuts (U.z.period n) U.le.1.2 (h.low n).choose_spec.1).1

theorem ring_eq (D₀) : (h.letters crowns D₀).ring = Wide.ring (s.frame u fl (h.chart n)) Fin.val (widths ⌈e⌉₊ top.exists_le.choose (W.depth n) μ h.leads.cuts) :=
  (letters_eq top h.grounded (h.follows crowns D₀) (s.frame u fl (h.chart n)).isRing.tame h.leads.cuts (U.z.period n) U.le.1.2 (h.low n).choose_spec.1).2.1

theorem arrow_eq (D₀) {Λ₁ : Degrees (ConstantUltraPower Y) (Fn Y)} {deg : Fin (4 * U.N + 1) → Deg H} {F : Λ₁.Frame _} (ray : Ray U.N deg (L.fits.mid top.support.h) (X := X) F) :
    F.act = (s.frame u fl u').act → ray.row = ρ.row → (h.letters crowns D₀).arrow = ray.arrow (U.z.period n) top.value :=
  (letters_eq top h.grounded (h.follows crowns D₀) (s.frame u fl (h.chart n)).isRing.tame h.leads.cuts (U.z.period n) U.le.1.2 (h.low n).choose_spec.1).2.2 ray

end Setting

namespace IsKept
variable {Λ₁ : Degrees (ConstantUltraPower Y) (Fn Y)} {v} {x : Wide.Piece (Λ' := Λ₁) ε s fl u v φ χ V₀ V₁ V₂ blocks Y' Z'} (kept : IsKept st n k L₀ x) (h : Setting (lineTestList := lineTestList) c ρ ν st μ γ κ a tilt)
  (crowns : TopClassFitsWindow st a tilt w k top)
include kept

theorem keeper (ψ : σ.Ω) (m : (σ.χ ψ).1 ∈ Cone.contracted (surface Y ⊤) (st.foot.R (st.j n))) : (σ.χ ψ).1 ∈ x.preservingScalars := ⟨(kept.scalar ψ).imp fun _ => And.right, kept.keeps _ m⟩

include h crowns

theorem deep {q : ℚ} (l : k ≤ q) (i) : (σ.χ (q • (T.cut (W.depth n) i).1)).1 ∈ x.preservingScalars ∩ x.annihilatingScalars := by
  rw [← crowns.depth]
  exact ⟨kept.keeper (q • T.cut _ i) ⟨k + ⌈q⌉₊, (surface Y ⊤).mono ((add_le_add (nsmul_le_nsmul_right (le_posPart _) k) le_rfl).trans (add_nsmul ..).ge) (h.mem_deep (n := n) l i)⟩,
    Subtype.prop _, kept.kills _ _ (h.mem_deep l i)⟩

theorem root (i) : (σ.χ (top.root i)).1 ^ (k * top.cls.k) ∈ x.preservingScalars ∩ x.annihilatingScalars := by
  rw [← SubmonoidClass.coe_pow, ← AddChar.map_nsmul_eq_pow, show (k * top.cls.k) • (top.root i).1 = (k : ℚ) • (T.cut (W.depth n) i).1 by
    have := top.cls.pos; rw [Submodule.coe_smul]; match_scalars; field_simp]
  exact kept.deep h crowns le_rfl i

theorem charts (D₀ : (surface Y ⊤).Excess) : Wide.AreCharts U.N L.fits top.support.h (s.frame u fl v) (.range top.killer) top.support.charts top.value x.preservingScalars x.annihilatingScalars := by
  refine top.areCharts (𝓒 := x.preservingScalars) (𝓓 := x.annihilatingScalars) (F' := s.frame u fl v) (fun q => And.intro ?_ (kept.keeps _ (top.regular (h.follows crowns D₀) q).1))
    (kept.deep h crowns crowns.dead (.inl false)) rfl
  by_cases m : q.1 ∈ top.support.charts
  · obtain ⟨ψ, -, -, -, e⟩ := top.value_eq m
    rw [e]; exact (kept.scalar ψ).imp fun _ => And.right
  rw [show top.value q = _ from ite_eq_right m]; exact ⟨0, Set.zero_mem_center, by simp, by simp, by simp [-QuaternionForms.moveHom_apply]⟩

end IsKept

theorem Setting.corner (h : Setting (lineTestList := lineTestList) c ρ ν st μ γ κ a tilt) (counts : Counts U k₁ k₂ N' C₁ C₂ G') (crowns : TopClassFitsWindow st a tilt w k top) (card : lineTestList.length = Fintype.card ι)
    (late : L₀.Late U.z i) (big : huge d' ≤ U.z.N) (lt : i + d' < n) {B' : ℝ} (pos : 0 ≤ e ∧ 0 < B')
    (norm : B * Transport.cost d' 1 * Transport.cost d' 2 = B' ∧ huge d' * (|tilt| * B' + |huge d' * (|tilt| * a)| * huge d') ≤ 1)
    (inner : ∀ ⦃𝒱 : FormsAsCovers.Bound.Flat.Values⦄ ⦃Q : (X'.self.all.axes H').Mod 𝒱.R⦄, Wide.IsKilled L₀ Q → Far.Scales.Lies (T.core σ.ord (W.depth n)) Q →
      Far.Scales.Lies (T.inner lineTestList σ.ord (W.depth n) wall) Q)
    (narrow : ∀ y ∈ L₀.kill, Transport.Dom 𝐀 (((2 * (U.z.N + U.z.L) : ℕ) : ℝ)⁻¹ • L₀.h) y.g)
    {depth} (shallow : depth ≤ W.depth n ∧ (T.core σ.ord depth)⁻ ∈ Deg H')
    (ray : ∀ p, L₀.h.1 (Global.middle f p) - L.h.1 (Global.middle f p) ∈ Set.Icc 0 (width * (b.z p + (T.core σ.ord depth)⁻ p)))
    (slope : ∀ e, f.slope L.h e ≤ 2 ^ i) (normed : W.Normed wall (lowClass late big) (L.norm B' i))
    (central : ∀ q : Lift.Frac 𝐀, q.1 ∈ top.support.charts → ∀ c, Commute (f.low H' q.1.u.x) c ∧ Commute (f.low H' (q.1.s q.2).x) c) : ∀ᶠ j in atTop,
    letI V e m := widths e m (W.depth n) μ h.leads.cuts
    ∀ x : Wide.Piece ε s fl u (h.chart n) φ χ (V (2 * (width + ⌈e⌉₊)) j) (widths width width depth μ h.leads.cuts) (V ⌈e⌉₊ top.exists_le.choose) blocks Y' Z', IsKept st n k L₀ x →
    𝓢.G = Words.length (Subquotient₃.valuesOf 𝓢) → Wide.ArePlain (ε + ε) 𝓢 s blocks Y' Z' → (∀ a, blocks (.rel a) = Z) → s.Finds 𝓢 rule (blocks .main) Z ζ → ∀ ⦃M₀ M⦄
    ⦃N₀ N₁ : Type⦄ [AddCommGroup N₀] [Module 𝓢.R N₀] [AddCommGroup N₁] [Module 𝓢.R N₁] ⦃S₀ : Subquotient₃.Sheet N₀ X H (Subquotient₃.valuesOf 𝓢)⦄ ⦃S₁ : Subquotient₃.Sheet N₁ X H (Subquotient₃.valuesOf 𝓢)⦄,
    Wide.IsMeasured s fl blocks Z' rule ζ M₀ ρ.row (L.fits.mid L.h) (-(Wide.radius U.z + 2)) (2 * Wide.radius U.z + d + 4) →
    (∀ (𝔹) [Transport.Same (X.self.all.axes H) 𝔹], 𝔹.h = L.fits.mid L.h → ∀ j ∈ Finset.Icc 2 (2 * Wide.radius U.z + 2 : ℤ), Robustness.Ranks.koszulHomologyLength₃ 𝔹 S₀.mod.ground (j • L.fits.mid L.h) ≤ η ∧
      RamanujanBound.len (S₀.mod.obj (j • L.fits.mid L.h)) ≤ m) → Wide.IsMeasured s fl blocks Z' rule ζ M ρ.row (L.fits.mid L₀.h) 0 k₂ →
    (∀ ⦃a b⦄ (s : a ⟶ b), M₀.rank s = S₀.rank s ∧ M.rank s = S₁.rank s) →
    ∀ ⦃𝒲 : FormsAsCovers.Bound.Flat.Values⦄ (J : CategoryTheory.Functor (GenericFibreTheory.Rational.Spaces (Subquotient₃.valuesOf 𝓢).R) (GenericFibreTheory.Rational.Spaces 𝒲.R)) [J.Additive],
    (∀ {U V} (s : U ⟶ V), RamanujanBound.rank (J.map s) = RamanujanBound.rank s) → ∀ ⦃Q error⦄, Subquotient₃.Rounded (lowClass late big) (k₂ + 1) error ((S₁.mod.free L.fits (U.z.period i)).map J) Q → Robustness.ExactTestTheory.IsAlong Q →
    letI κ := Wide.share s; ε ≤ θ ∧ κ * ζ ≤ θ ∧ κ * η ≤ θ ∧ κ * error ≤ θ ∧ κ * m / 2 ^ i ≤ θ ∧ 12 * 2 ^ n / (U.z.period n : ℕ) * (Words.length (Subquotient₃.valuesOf 𝓢)).real x.b ⊥ ≤ θ →
    ∀ ⦃D₀⦄ ⦃y : Fin 3 × Bool → ℝ⦄, (∀ q, Double.Lifted (top.parts (tilt * (4 ^ n) ^ lineTestList.length) (huge d' * (|tilt| * a)) q) x.top
      (fun z => χ (QuaternionForms.move (evenMap even) ((h.letters crowns D₀).arrow z))) (Subquotient₃.formula (𝒱 := Subquotient₃.valuesOf 𝓢) (s.onRows 𝓢 0 none) (s.onRows 𝓢 1 <| some ·)) (y q)) →
    letI θ := Wide.cornerTestConstant U.z k₂ G' * θ; tilt * (κ * ((4 ^ i) ^ Fintype.card ι * W.test wall H' Q.obj.chi)) ≤ y (0, true) - y (1, true) + oneSidedCornerConstant k₁ k₂ U.z C₁ C₂ * θ +
      |huge d' * (|tilt| * a)| * (huge d' * (Transport.cost d' 1 * ((d' + 1) * (↑(κ * m + θ) + (Wide.growth U.z + fee U.z) * θ)))) := by
  have old φ p : σ.ord φ (Global.middle f p) = σ.ord φ p := (ord_zero h.grounded φ _).trans (congrFun (h.grounded.ord φ) p).symm
  obtain ⟨wide, wider, A, is⟩ := exists_wide late big top old pos.1 width.cast_nonneg narrow (fun p => (ray p).imp_right (·.trans (by grw [core_mono shallow.1 p]))) slope
    ⟨by omega, by have := counts.long.1; have := U.z.le; unfold Wide.radius at *; omega⟩ (k * top.cls.k)
  obtain ⟨least, le⟩ := is.le
  filter_upwards [eventually_ge_atTop least] with j large x kept same plain rel finds M₀ M _ _ _ _ _ _ S₀ S₁ first fair second twins 𝒲 J _ ranks Q error round thick small D₀ y value
  have widen {e m j C} := h.widen (e' := e) (m' := m) (j := j) (C := C) crowns
  have low : (L.fits.mid L₀.h - L.fits.mid L.h).1 ∈ Set.Icc 0 ((width • b.z + width • (T.core σ.ord depth)⁻) ∘ f.lines.zero) := forall_and.1 fun p => by
    have := ray (f.lines.zero p)
    rwa [show Global.middle f (f.lines.zero p) = f.lines.zero p from congrArg f.lines.zero (f.fst_pair ..), mul_add, ← nsmul_eq_mul, ← nsmul_eq_mul] at this
  have high : A.1 ∈ Set.Icc 0 (((2 * (width + ⌈e⌉₊)) • b.z + j • (T.core σ.ord (W.depth n))⁻) ∘ f.lines.zero) := ⟨le_trans (fun _ => top.pos.2 _) is.above, le.trans fun p =>
    add_le_add ((mul_le_mul_of_nonneg_right (by push_cast; grw [← Nat.le_ceil e]) (h.leads.cuts.nonneg _)).trans (nsmul_eq_mul ..).ge) (nsmul_le_nsmul_left (le_max_right ..) large)⟩
  have ready : Wide.Piece.IsReady (u' := h.chart n) (x := x) (γ := γ) (Z := Z) (p := rule) (e := ζ) (ρ := { ρ with }) (A := A) (A₁ := L.fits.mid L₀.h - L.fits.mid L.h) (A₂ := L.fits.mid top.g) :=
    ⟨h.real, same, plain, rel, finds, fun _ _ m => let ⟨ψ, e, _⟩ := of_mem_widths h.grounded m; e ▸ kept.scalar ψ, widen ⟨le_rfl, top.mem.2⟩ high,
      widen shallow ⟨le_rfl, low.1.trans low.2⟩, widen shallow low,
      widen ⟨le_rfl, top.mem.2⟩ (h.top_le crowns D₀)⟩
  have root := kept.root h crowns; have charts := kept.charts h crowns D₀
  have period := Levels.Late.long (L := top.levels) (z := U.z) ⟨crowns.late.pos, top.slope h.grounded h.leads.cuts, fun _ => False.elim⟩ U.le.2
  have degree : L.fits.mid L.h + L.fits.mid top.g = L.fits.mid top.support.h := ((map_add L.fits.mid ..).trans (congrArg (· + _) (L.mid_pol n))).symm
  rw [← top.pol_eq] at period; rw [card, h.arrow_eq crowns D₀ (Wide.coreRay ready.top.ray degree) rfl rfl] at value
  have B0 := mul_nonneg top.big.2.2 (Transport.cost_twist_constant_pos d' 1).le; have cost := Transport.cost_one_le_constant d' 2; have high := is.early.1.mono (n' := n) (by omega)
  have bounded := (is.normed top high inner).isBounded (L := wide) (A := 0) (mul_nonneg B0 (zero_le_one.trans cost))
    (Global.suits_of (L := wide) rfl Set.finite_empty (by simpa [two_smul] using wide.ample.nef) (by simp) has_low)
  rw [norm.1] at bounded
  have upper : W.Normed wall top.support (L.norm B' n) := fun _ Q has => (normed_top top has).trans <| mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    ((le_mul_of_one_le_right B0 cost).trans norm.1.le) (by simp)) (Transport.size_nonneg ..)
  refine ready.test_any (L := wide) (T := W) (w := wall) (o := L.h) counts.lifts counts.twins counts.rounds counts.range counts.long is.early.1 lt is.early.2 is.same.symm
    ⟨is.kill.2 ▸ Set.subset_union_left, is.nef.1⟩ bounded twins ⟨is.low, is.top⟩ rfl pos.2 ⟨normed, upper⟩ norm.2 rfl (L.fits.ample (Y := X.self) L.ample)
    ⟨is.ray.symm, (add_sub_cancel ..).trans (L₀.mid_pol i).symm, degree⟩ first fair
    ((L₀.mid_pol i).symm ▸ second) J ranks round thick ?_ charts period (fun _ => top.has_inside fun i => ⟨_, (root i).2⟩) central value le_rfl small
  rw [is.kill.2, is.kill.1, Set.union_right_comm]; rintro y ((m | m) | ⟨i, rfl⟩)
  · obtain ⟨g, ψ, rfl, pos, le, mem, dead⟩ := kept.low y m
    exact actsByAnnihilator_form (σ := σ) _ rfl pos le ⟨kept.keeper ψ mem, Subtype.prop _, dead⟩
  · exact charts.dead y m
  exact actsByAnnihilator_pow (σ := σ) (θ := top.root i) _ rfl (top.cls.pencil i).is (root i)

end FormsAsCovers.Summit.Far.End
