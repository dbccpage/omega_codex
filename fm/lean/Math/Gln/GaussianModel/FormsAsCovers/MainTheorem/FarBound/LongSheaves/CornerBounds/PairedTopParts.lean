import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.SmallExcessPiece
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.CodedWords
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.Main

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

set_option quotPrecheck false
local notation "𝐜" => ρ.const (Fin 3 × Bool) U.M U.z (Lift.coefficient d')
local notation "𝐃" n:max => (c false).D.raise (L.pol n) (c.le false n)

structure Setting : Prop where
  wide : U.IsWide
  suits : ν.Suits ρ lineTestList κ
  scale : PrimeToPointPath.IsScale G pr guides L lineTestList (fun n => 𝐃 n) (p false) κ a tilt
  leads : Far.Steady.Leads ν st.foot
  halved : Far.Steady.AreSmallForHalfPolarisation c
  grounded : Far.Steady.Grounded σ ρ μ
  same (φ : E) : (σ.χ φ).1 = τ.fn Y φ
  real : s.IsTrue γ
  chart (n c : ℕ) : ∃ (d : ℕ) (z : (Fn Y)ˣ), ∀ x ∈ Λ.sec c, z.1 * x ∈ (st.foot.cross Y (st.allows n).le).degrees.sec d
  low (n : ℕ) : ∃ low : Words.Letters (Lift.Sym (X'.self.all.rich H')) (Subquotient₃.OwnSymbol X) (Subquotient₃.Shared X) (st.foot.cross Y (st.allows n).le).degrees (even '' s.Q),
    low.KeepRows (s.frame u fl u') ∧ low.arrow = ρ.arrows U.z n (σ.value (st.foot.cross Y (st.allows n).le).degrees) ∧
      ∀ e, (low.J, (low.letter e).1) = (evenMap even, fl.back (s.letter e))

variable {n w k wall : ℕ} {height : ℚ} {e R B : ℝ}

variable (w k) {W} in
structure TopClassFitsWindow (top : Far.Steady.Top U.N n wall height e R B W σ T L) : Prop where
  depth : st.j n = W.depth n
  late : L.Late U.z n
  deep : relativeErrorConstant ι (Fin 3 × Bool) d' U.N U.M (Lift.coefficient d') ≤ 2 ^ n
  window : steps n ^ 20 * (4 * U.N * ⌈e⌉₊) ≤ w ∧ (steps n ^ 6 * (w + 1) : ℕ) ≤ height
  dead : k ≤ height
  light : huge d' * (|tilt * (4 ^ n) ^ lineTestList.length| * (B / (4 ^ n) ^ Fintype.card ι * Transport.cost d' 1) + |huge d' * (|tilt| * a)| * huge d') ≤ 1

namespace Setting
variable {c ρ ν W st μ γ κ a tilt} (h : Setting (lineTestList := lineTestList) c ρ ν st μ γ κ a tilt) {top : Far.Steady.Top U.N n wall height e R B W σ T L}
include h

theorem follows (crowns : TopClassFitsWindow st a tilt w k top) (D₀) : Far.Steady.Follows b (st.stage D₀ n) T σ.ord (σ.χ · |>.1) (W.depth n) := h.leads.follows D₀ h.same (st.allows n) crowns.depth

theorem letter_eq (n e) : (h.low n).choose.letter e = fl.back (s.letter e) := congrArg Prod.snd ((h.low n).choose_spec.2.2 e)

theorem move_eq (n) : (h.low n).choose.J = evenMap even := congrArg Prod.fst ((h.low n).choose_spec.2.2 (.inl none))

theorem moves (n) ⦃A⦄ (ring : (st.foot.cross Y (st.allows n).le).degrees.IsRing (s.frame u fl u').S A) : ∀ x ∈ A, QuaternionForms.move (evenMap even) x ∈ A := by
  rw [← h.move_eq n]; rw [← (h.low n).choose_spec.1.sites] at ring; exact Wide.moves_of_letters _ ring

abbrev letters (crowns : TopClassFitsWindow st a tilt w k top) (D₀) :=
  top.letters h.grounded (h.follows crowns D₀) (s.frame u fl (h.chart n)).isRing.tame h.leads.cuts (U.z.period n) U.le.1.2 (h.low n).choose_spec.1

theorem mem_deep {q : ℚ} (le : k ≤ q) (i) : (σ.χ (q • (T.cut (st.j n) i).1)).1 ∈ (surface Y ⊤).sec (k • st.foot.R (st.j n) + ⌈q⌉₊ • (st.foot.R (st.j n))⁺) :=
  (surface Y ⊤).mono (fun z => by
    have l : -τ.ord (T.cut (st.j n) i) z ≤ _ := st.foot.le_R (j := st.j n) i z
    have x : (k : ℝ) ≤ q := mod_cast le; have y : (q : ℝ) ≤ ⌈q⌉₊ := mod_cast Nat.le_ceil q
    change -τ.ord (q • (T.cut (st.j n) i).1) z ≤ k • st.foot.R (st.j n) z + ⌈q⌉₊ • max (st.foot.R (st.j n) z) 0
    rw [show τ.ord (q • (T.cut (st.j n) i).1) = _ from map_ratCast_smul τ.ord ℚ ℝ q _, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    nlinarith only [l, x, y, k.cast_nonneg (α := ℝ), le_max_left (st.foot.R (st.j n) z) 0, le_max_right (st.foot.R (st.j n) z) 0]) (h.suits.sec (q • T.cut (st.j n) i)).2

variable {D₀ : (surface Y ⊤).Excess} {J : Type}

def IsGood (Z : Cone.StableLatticeDatum (Lift.Sym (X'.self.all.rich H')) (Fin 3 × Bool) J (Subquotient₃.OwnSymbol X) (Subquotient₃.Shared X) (even '' s.Q) (st.stage D₀)) : Prop :=
  ∀ u : ∀ V : FormsAsCovers.Bound.Flat.Values, (X'.self.all.axes H').Mod V.R → ℝ, (∀ V, (𝐃 Z.n).IsTest (u V)) →
    (∀ V Q, Far.Scales.Lies (p false).core Q → u V Q = PrimeToPointPath.tilted L lineTestList (p false) tilt a Z.n V Q) →
    Z.IsPaired L.fits U.N U.M (Lift.coefficient d') 𝐜 (relativeErrorConstant ι (Fin 3 × Bool) d' U.N U.M (Lift.coefficient d') / 2 ^ Z.n) (h.low Z.n).choose (Lift.sixPartsOrZero (𝐃 Z.n) ![u, 0, 0]) projections

theorem paired (x : st.StableSubquotientData J n w D₀ (even '' s.Q)) (crowns : TopClassFitsWindow st a tilt w x.k top) (ω arrow) :
    letI Z := x.item ω (h.letters crowns D₀) arrow (ruleOf (top.parts (tilt * (4 ^ n) ^ lineTestList.length) (huge d' * (|tilt| * a))) (projections (B := Fin 3 × Bool)))
    h.IsGood Z ∧ IsGlobal U.N U.M (s.frame u fl u').ring (Fin 3 × Bool) L.fits (Lift.coefficient d') 𝐜 (relativeErrorConstant ι (Fin 3 × Bool) d' U.N U.M (Lift.coefficient d') / 2 ^ n) Z := by
  have stages := h.leads.stages D₀ h.suits.sec (fun _ => st.allows n) ⟨1, by simpa only [pow_one] using eventually_ge_atTop _⟩
  have all := top.exists_pairing h.grounded (h.follows crowns D₀) (s.frame u fl (h.chart n)).isRing.tame h.leads.cuts h.suits.fine ⟨h.leads.finite, h.leads.leg⟩ h.halved
    (stages.regular c h.suits 0) (stages.nil 0 dim D₀ (c false).pos) crowns.late crowns.deep crowns.window (h.low n).choose_spec.1 (h.low n).choose_spec.2.1 crowns.light
  refine ⟨fun u test same => (all u test (by simpa only [mul_assoc tilt] using! same)).imp fun _ k => k.1 _, ?_⟩
  obtain ⟨u, -, test, -, -, same, -⟩ := h.scale.2.2 n
  obtain ⟨π, paired, -, global⟩ := all u test (by simpa only [mul_assoc tilt] using! same)
  obtain ⟨low, -, high, rule, -, ⟨v, narrow, wide⟩, -⟩ := paired (projections (B := Fin 3 × Bool))
  have ring := (h.low n).choose_spec.1.ring
  refine ⟨π, _, {z | z ∈ Submonoid.center _ ∧ ∃ e : ℕ, z ∈ (surface Y ⊤).sec (x.k • st.foot.R (st.j n) + e • (st.foot.R (st.j n))⁺)}, v, (congrArg _ low).trans ring, high, rule,
    global (fun _ => And.intro) ⟨Subtype.prop _, _, h.mem_deep crowns.dead (.inl false)⟩ fun i => ⟨x.k * top.cls.k, ?_⟩,
    fun z ⟨central, e, m⟩ => ⟨⟨x.k + e, (surface Y ⊤).mono (by grw [add_nsmul, ← le_posPart (st.foot.R _) |> nsmul_le_nsmul_right (i := x.k)]) m⟩, central, x.dead m⟩, narrow, ring ▸ wide⟩
  rw [← SubmonoidClass.coe_pow, ← AddChar.map_nsmul_eq_pow, show (x.k * top.cls.k) • (top.root i).1 = (x.k : ℚ) • (T.cut (st.j n) i).1 by
    have := top.cls.pos; rw [crowns.depth, Submodule.coe_smul]; match_scalars; field_simp]
  exact ⟨Subtype.prop _, _, h.mem_deep le_rfl i⟩

theorem exceeds [RamanujanBound.IsHard (lin (ConstantUltraPower Y))] {m ε} (accurate : IsAccurate τ dim H' (projections (B := Fin 3 × Bool)) fl.back γ U.M (PrimeToPointPath.bound d') s Lift.first 𝐜 m ε) {I : Type} {l : Filter I}
    {n w wall : I → ℕ} {height : I → ℚ} {e : I → ℝ} {x : ∀ i, st.StableSubquotientData (Subquotient₃.WildSymbols X X' α) (n i) (w i) D₀ (even '' s.Q)} (steady : Stairs.IsScaleLevelFamily l x m)
    (consts : ∀ i a, Laurent.Lies s.Q a → ((x i).wild (.inr a)).1 = (x i).B.φ (fl.back (ev (emb _ _ (γ a))))) {top : ∀ i, Far.Steady.Top U.N (n i) (wall i) (height i) (e i) R B W σ T L}
    (crowns : ∀ i, TopClassFitsWindow st a tilt (w i) (x i).k (top i)) : ∀ᶠ i in l, (x i).Exceeds (h.letters (crowns i) D₀) ((top i).parts (tilt * (4 ^ n i) ^ lineTestList.length) (huge d' * (|tilt| * a)))
      (fun k => weight projections (some ∘ Lift.first) k 0 - weight projections (some ∘ Lift.first) k 1) (Subquotient₃.polyOf list) ε := by
  obtain ⟨blocks⟩ := Words.nonempty_blocks (s.countable.image even)
  have low n := (h.low n).choose_spec
  have decides : Decides (Subquotient₃.WildSymbols X X' α) (st.stage D₀) 𝐜 (PrimeToPointPath.bound d') (s.countable.image even) blocks (some ∘ Lift.first) none h.IsGood :=
    fun _ _ _ _ _ late paired small pos size _ closed mem simple => (h.leads.stages D₀ h.suits.sec st.allows steady.slow).compares c (low := (h.low · |>.choose)) h.suits _ blocks
      (fun n => ⟨(low n).1.ring, (low n).2.1, Subtype.ext ((h.letter_eq n (.inl none)).trans (map_one fl.back))⟩) h.wide h.scale late paired small pos size closed mem simple
  refine accurate decides steady consts (A := (s.frame u fl u').ring) (fun n o => (low n).1.ring ▸ ?_) (fun i => h.letters (crowns i) D₀) (fun i => (top i).arrow_mem _ _ _ _ _ _ _) _
    (fun i => ⟨fun _ => Wide.mem_of_flat ρ, h.letter_eq _⟩) (.of_forall fun i ω => h.paired (x i) (crowns i) ω _)
  cases o; exacts [(h.low n).choose.isRing.tame, (((h.low n).choose.setup Unit blocks (some ∘ Lift.first)).rings _).tame]

end FormsAsCovers.Summit.Far.End.Setting
