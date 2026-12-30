import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.Pairing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.AbsoluteDepth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.RuleProperties

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Robustness.Ranks
open GaussianFoundations.Laurent (OpField)
open Grand.Limit (Divisors)
open Grand.GradedComplexes (Kills)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Lift (Frac numbers huge)
open Lift.Wider (widen Under HoldsOnQuotients localRule)
open Lift.Worlds (ruleOf)
open Words (Lat Letters)
open _root_.FormsAsCovers.Summit.Far.Wide (IsGood ActsByAnnihilator Fills)
open scoped Grand.GradedComplexes NNReal

variable {P P' ι K Φ κ B I E : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n L : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  [Grand.Variety.Serves K Φ] {D : Degrees K Φ} {Q : Set GaussianFoundations.Site} [Fintype κ] {a : ℕ → ℝ} {c ε C : ℝ}

local notation "𝐀" => X'.self.all.rich H'

abbrev _root_.FormsAsCovers.Summit.Far.Words.Letters.reads {A : Type} (F : Letters A I E D Q) (g : A → A) : Letters A I E D Q :=
  { F with arrow := fun a => F.arrow (g a), central := fun _ => F.central _, comm := fun i _ => F.comm i _ }

theorem isWord_of_le {V 𝔽 : Type} [Fintype V] [OpField 𝔽] {Λ : Degrees K Φ} {sec : V → V → AddSubgroup 𝔽} {F : Λ.Frame sec} {A : Subring Φ} (t : D.IsTame A) (M : Lat D) (ψ : Φ →+* Φ)
    (le : F.ring ≤ A.comap ψ) : IsWord F (M.φ.comp ψ) (M.pair t) := ⟨(sends_pair t M <| le ·), M.span A (M.row 0),
  ne_top_of_le_ne_top (M.span_ne t le_rfl) (QuaternionForms.Gauge.mono_left _ (times_le.2 fun _ m _ => mem_word (φ := M.φ) (A := A) (le m))),
  (congrArg (fun Z => Words.length _ Z _) (M.span_hi _)).trans (M.span_sup ..)⟩

theorem rank_onPairs {N : Type} {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module 𝒱.R N] (U : Words.Pair N 𝒱) (x) : rank (onPairs U U x) = U.space.dim (U.act x).range :=
  (congrArg rank (congrFun (spaces_ops U fun _ : Unit => x) ())).trans (Lift.Worlds.rank_spaceMap _)

theorem len_spaceOf_eq {N : Type} {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module 𝒱.R N] (U : Words.Pair N 𝒱) : len (spaceOf U) = U.space.len :=
  Lift.Worlds.len_toSpace (P := U.space)

theorem len_le_first (M : Lat D) : M.base.space.len ≤ (Words.length M.V).real (M.row 0) ⊥ := by
  refine (Words.Pair.len_eq _).trans_le (ENNReal.toReal_mono (M.finite 0) ((QuaternionForms.Gauge.triangle _ _ (M.row 0 ⊔ M.lo) _).trans ?_))
  rw [show Words.length M.V M.base.hi (M.row 0 ⊔ M.lo) = 0 from (QuaternionForms.Gauge.iSup_eq_zero _).2 M.onto, zero_add]
  exact (QuaternionForms.Gauge.sup_le_add ..).trans (by simpa using QuaternionForms.Gauge.anti_right _ bot_le)

namespace Pairing
variable (π : Pairing κ I E n L k D Q a c ε) (w : κ → B → ℤ) {M : Lat D} {e : ℝ≥0} {A A' : Subring Φ} (b : Words.Blocks Q) (part : Fin 3 → Option B) (J : Type)

variable (M e) in
def _root_.FormsAsCovers.Summit.Far.Line.IsFilled (A : Subring Φ) (j : ℕ) : Prop := ∀ o ∈ (range j).powerset.insertNone, Fills (Wide.rings b A o) M e

variable (M e) in
structure Suits : Prop where
  small : ε * (Words.length M.V).real (M.row 0) ⊥ ≤ e
  dead : ∀ x ∈ π.𝓓, M.hi ≤ M.lo.comap (M.φ x)

variable {π} in
theorem Suits.quot (s : π.Suits M e) {j Z} (z : (M.move j).Between Z) : π.Suits z.quot e := ⟨s.1, fun x m _ v => z.lo <| by
  change M.φ (QuaternionForms.move j x) _ ∈ M.lo
  rw [Wide.move_central (π.central m)]; exact s.2 x m v⟩

variable (C M e) in
structure Facts (t : D.IsTame A) (t' : D.IsTame A') (ψ : Φ →+* Φ) : Prop where
  low : letI Z := M.ops t (ψ <| π.low.arrow ·)
    |(ruleOf π.near w).len Z - c * M.base.space.len| ≤ price κ d' L a C * e ∧ ∀ p, ∃ Y, Nonempty ((π.near p).D.Near Z.spaces.e Y (price κ d' L a C * e))
  high : letI Z := M.ops t' (ψ <| π.high.arrow ·)
    |(ruleOf π.near w).len (Z.comap (widen π.y)) - c * M.base.space.len| ≤ price κ d' L a C * e ∧ ∀ p, (π.under p).Holds (price κ d' L a C * e) Z.spaces
  strips : (M.pair t').space.dim ((M.pair t').act (M.φ (ψ (π.ρ.strips π.h' π.T)))).range ≤ 30 * e

variable (p : HasRounds ι d d' L n C) (pos : 0 ≤ C) (far : (numbers d').N < L ∧ L ≤ n)
include p pos far

set_option maxHeartbeats 800000 in
theorem facts {j o} (suits : π.Suits M e) (filled : IsFilled M e b π.low.ring j) (mem : o ∈ (range j).powerset.insertNone) (t : D.IsTame (Wide.rings b π.low.ring o))
    (t' : D.IsTame (Wide.rings b π.high.ring o)) : M.Tight (Wide.rings b π.low.ring o) e ∧ M.Tight (Wide.rings b π.high.ring o) e ∧ M.pair t' ≤ M.pair t ∧
      ∀ ψ : Φ →+* Φ, (∀ x, ∃ γ : GaussianFoundations.Laurent.Sym, ψ x = γ • x) → π.low.ring ≤ (Wide.rings b π.low.ring o).comap ψ → π.high.ring ≤ (Wide.rings b π.high.ring o).comap ψ →
        π.Facts C w M e t t' ψ := by
  have le := (Wide.rings_le_sup b π.ring (fun _ => And.left) o).trans (sup_le_sup_right (le_inf (Wide.rings_mono b inf_le_left o) (Wide.rings_mono b inf_le_right o)) _)
  rw [← π.low_eq.1, ← π.high_eq.1] at le
  have fills := filled o mem
  generalize Wide.rings b π.low.ring o = A at t le fills ⊢; generalize Wide.rings b π.high.ring o = A' at t' le ⊢
  have fills' := fills.mono (inf_le_right (a := A')) le_rfl
  have same ⦃Z⦄ (z : M.Between Z) : M.span A' Z = M.span (A' ⊓ A) Z := Wide.word_eq inf_le_left le fun x m => ⟨Submonoid.mem_center_iff.1 m.1, z.stable m.2.choose_spec⟩
  have sub {Z} (z : M.Between Z) : M.span A' Z ≤ M.span A Z := (same z).trans_le (QuaternionForms.Gauge.closure_mono _ (times_le.2 fun _ m _ => mem_times m.2))
  refine ⟨fills.tight fun _ _ => rfl, fills'.tight same, ⟨sub M.between_hi, sub M.between_lo⟩, fun ψ copy low high => ?_⟩
  rw [π.low_eq.1] at low; rw [π.high_eq.1] at high
  have fix {x} (m : x ∈ Submonoid.center Φ) : ψ x = x := (copy x).elim fun γ e => e.trans (FormsAsCovers.Near.Lift.fixed_of_central m γ)
  have norm x : ‖ψ x‖ = ‖x‖ := (copy x).elim fun γ e => by simp [e]
  have gen {x} (m : x ∈ π.F.ring) : IsGeneric (M.φ.comp ψ) (M.pair t) M.base.space.len (3 * e) x := by
    simpa only [IsGeneric, norm] using! fills.generic (fun _ _ => rfl) le_rfl t (low m)
  have gen' {x} (m : x ∈ π.F'.ring ⊓ π.F.ring) : IsGeneric (M.φ.comp ψ) (M.pair t') M.base.space.len (3 * e) x := by
    simpa only [IsGeneric, norm] using! fills'.generic same inf_le_left t' (x := ψ x) ⟨high m.1, low m.2⟩
  have sends {A : Subring Φ} (t : D.IsTame A) (x) (m : x ∈ regulars D) : Sends (M.pair t) (M.pair t) (M.φ (ψ x)) :=
    have := M.mem_ring t (.inr ⟨m.2, fun a _ => (Submonoid.mem_center_iff.1 m.1 a).symm⟩); (fix m.1).symm ▸ ⟨this.1, this.2⟩
  have kills {A : Subring Φ} (t : D.IsTame A) (x) (m : x ∈ π.𝓓) : (M.pair t).hi ≤ (M.pair t).lo.comap (M.φ (ψ x)) := by
    rw [fix (π.central m)]; exact kills_pair (x := ⟨x, π.central m⟩) t (suits.2 x m)
  have word := isWord_of_le t M ψ low; have word' := isWord_of_le t' M ψ high
  have list := π.ρ.list_subset (k.ample (Y := X.self) π.long.1.ample); have list' := π.ρ'.list_subset (k.ample (Y := X.self) π.long.2.ample)
  have ε0 := π.nonneg
  have small : ε * M.base.space.len ≤ e := (mul_le_mul_of_nonneg_left (len_le_first M) ε0).trans suits.1
  have m0 : 0 ≤ M.base.space.len := ENNReal.toReal_nonneg
  have short : (M.pair t').space.len ≤ M.base.space.len + 2 * e := by have := abs_le.1 ((fills'.tight same).close t').len; linarith only [this.1, this.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [π.low_eq.2]; exact (π.low_word (φ := M.φ.comp ψ) (U := M.pair t) w p pos far m0 small ⟨word, fun _ m => gen (list m), sends t, kills t⟩ :)
  · rw [π.high_eq.2]; exact (π.high_word (φ := M.φ.comp ψ) (U := M.pair t') w p pos far m0 small
      ⟨word', fun _ m => gen' ⟨list' m, list (π.list.le m)⟩, sends t', kills t'⟩ short :)
  have l := π.below.rank_strips word word' π.long.1 π.long.2 (η := 3 * e + 3 * e)
    (fun x m => (abs_sub_le ..).trans (add_le_add (gen m.2) ((abs_sub_comm ..).trans_le (gen' m)))) π.share
  rw [rank_onPairs, len_spaceOf_eq] at l; grw [short] at l
  exact l.trans (by linarith only [small, mul_le_of_le_one_left e.coe_nonneg π.small.2.2.2])

set_option maxHeartbeats 1600000 in
theorem simple {c S : ℝ≥0} (π : Pairing κ I E n L k D Q a c ε) {j η} (suits : π.Suits M e) (filled : IsFilled M e b π.low.ring j) (big : 3 * (Fintype.card κ * huge d') ≤ S)
    (le : e + (1 + S) * (price κ d' L a C * e) ≤ η) : (π.low.setup J b part).Simple (ruleOf π.near w) η c S j M ∧
      ((π.high.reads (widen π.y)).setup J b part).Simple (ruleOf π.near w) η c S j M ∧ (π.high.setup J b part).Simple (localRule w π.near π.y) η c S j M ∧
        (π.high.setup J b part).Simple (ruleOf π.far w) η c S j M := by
  have z : 0 ≤ price κ d' L a C * e := by have := one_le_pencilLiftConstant (K := κ) (r := d') (L := L) a; unfold price; positivity
  have z' := mul_nonneg S.coe_nonneg z; have e0 := e.coe_nonneg
  obtain ⟨l₁, l₂⟩ : e ≤ η ∧ price κ d' L a C * e ≤ η := by constructor <;> linarith only [le, z, z', e0]
  obtain ⟨tight, tight', -, one⟩ := π.facts w b p pos far (o := none) suits filled (by simp) π.low.isRing.tame π.high.isRing.tame
  replace one := one (.id _) (fun _ => ⟨1, by simp⟩) le_rfl le_rfl
  have all (s) (l : s ⊆ range j) := π.facts w b p pos far (o := some s) suits filled (by simpa using l) ((π.low.setup J b part).rings s).tame ((π.high.setup J b part).rings s).tame
  have many (s l m) (i : m ∈ s) := (all s l).2.2.2 (QuaternionForms.moveHom ((π.low.setup J b part).J m)) (QuaternionForms.exists_move_eq _)
    (fun x k => s.le_sup (f := π.low.rings b) i ((π.low.setup J b part).moved m x k)) fun x k => s.le_sup (f := π.high.rings b) i <| by
      change QuaternionForms.move (π.low.J.trans _) x ∈ _
      rw [← π.letters.1]; exact (π.high.setup J b part).moved m x k
  have arr (m a) : (π.high.setup J b part).x ((Words.layout part).arr m a) = QuaternionForms.move ((π.low.setup J b part).J m) (π.high.arrow a) :=
    ((π.high.setup J b part).arr m a).trans (congrArg (fun j : Function.Embedding .. => QuaternionForms.move (j.trans (b.copy m)) _) π.letters.1)
  have x : |(ruleOf π.near w).len (M.ops (π.low.setup J b part).tame (π.low.setup J b part).arrow) - _| ≤ _ := one.low.1
  have y : |(ruleOf π.near w).len (M.ops ((π.high.reads (widen π.y)).setup J b part).tame ((π.high.reads (widen π.y)).setup J b part).arrow) - _| ≤ _ := one.high.1
  have u : |(localRule w π.near π.y).len (M.ops (π.high.setup J b part).tame (π.high.setup J b part).arrow) - c * M.base.space.len| ≤ price κ d' L a C * e := by
    rw [Lift.Wider.len_reading_eq_len_comap]; exact one.high.1
  have v := (Lift.Wider.abs_len_sub_le w (Z := M.ops (π.high.setup J b part).tame (π.high.setup J b part).arrow) one.high.2).trans (mul_le_mul_of_nonneg_right big z)
  rw [abs_le] at x y u v
  refine ⟨⟨fun s l => (all s l).1.weaken l₁, tight.weaken l₁, by linarith only [x.2, l₂], by linarith only [x.1, l₂], fun s l m i => ?_⟩,
    ⟨fun s l => (all s l).2.1.weaken l₁, tight'.weaken l₁, by linarith only [y.2, l₂], by linarith only [y.1, l₂], fun s l m i => ?_⟩,
    ⟨fun s l => (all s l).2.1.weaken l₁, tight'.weaken l₁, by linarith only [u.2, l₂], by linarith only [u.1, l₂], fun s l m i => ?_⟩,
    fun s l => (all s l).2.1.weaken l₁, tight'.weaken l₁, by linarith only [u.2, v.1, le, e0], by linarith only [u.1, v.2, le, e0], fun s l m i => ?_⟩
  · simp only [(π.low.setup J b part).arr]; exact Lift.Wider.firm_ruleOf_of_near w (many s l m i).low.2 big z l₂
  · simp only [show ∀ a, ((π.high.reads (widen π.y)).setup J b part).x ((Words.layout part).arr m a) = _ from fun a => arr m (widen π.y a)]
    exact Lift.Wider.firm_ruleOf_of_near w (fun p => ((many s l m i).high.2 p).exists_near.imp fun _ => And.left) big z l₂
  · simp only [arr]; exact Lift.Wider.firm_localRule_type w (many s l m i).high.2 big z l₂
  simp only [arr]; exact Lift.Wider.firm_ruleOf_of_near w (fun p => ((many s l m i).high.2 p).exists_near.imp fun _ h => h.2.1) big z l₂

variable (M) in
abbrev _root_.FormsAsCovers.Summit.Far.Words.Letters.gauge {A : Type} (F : Letters A I E D Q) (R : Words.Rule A B) (i j : ℕ) (S : Set (Words.Name K Φ A J I E))
    (y : FreeRing (Words.Sym (Words.Name K Φ A J I E) Φ)) : ℝ := letI σ := F.setup J b part
  R.gauge (Words.layout part).levels (.range' i j) y (M.ops (σ.rings (Ico i (i + j))).tame (σ.restrictedSymbolValue (Ico i (i + j)) S))

omit p pos far in
theorem gauge_top {i j S y} (sub : (Words.layout part).arrows (.range' i j) ⊆ S) :
    π.top.gauge M b part J (ruleOf π.far w) i j S y = π.high.gauge M b part J (ruleOf π.far w) i j S y := by
  let g := Lift.Wider.prune (⋃ p, (π.far p).D.charts)
  have rule : Lift.Wider.reading w (π.far · |>.family) g = ruleOf π.far w :=
    congrArg (Lift.Worlds.rule · w) (funext fun p => Lift.Wider.reads_prune _ (Set.subset_iUnion (π.far · |>.D.charts) p))
  have key (F : Letters _ I E D Q) : F.gauge M b part J (ruleOf π.far w) i j S y = (F.reads g).gauge M b part J (ruleOf π.far w) i j S y := by
    nth_rw 1 [← rule]
    refine Lift.Wider.gauge_reading_eq_gauge_rule w (σ := F.setup J b part) (τ := (F.reads g).setup J b part) _ rfl (fun _ _ => rfl) (Set.subset_inter sub sub) fun s x z => ⟨?_, .rfl⟩
    obtain ⟨m, a⟩ | (_ | _ | ⟨_, _, _⟩) | _ | _ := s
    exacts [(z m (by simpa using (Words.Layout.within_arr_iff_mem (L := Words.layout part)).1 x) (by simp [Words.layout])).elim, rfl, rfl, rfl, rfl, rfl]
  have e : (fun s => π.top.arrow (g s)) = fun s => π.ρ'.arrow π.T π.ξ (g s) := by
    rw [π.top_eq.2]; ext (_ | _ | q) <;> try rfl
    simp only [g, Lift.Wider.prune]; split_ifs with m
    exacts [(Set.mem_iUnion.1 m).elim fun p m => congrArg Subtype.val (π.same p m), rfl]
  rw [key, key π.high, show π.top.reads g = π.high.reads g by unfold Letters.reads high; congr 1]

set_option maxHeartbeats 2400000 in
variable (κ k a) in
theorem exists_gauge_le {c : ℝ≥0} (c0 : 0 < (c : ℝ)) (i j : ℕ) (y) : ∃ A : ℝ≥0, ∀ ⦃D : Degrees K Φ⦄ ⦃ε⦄ (π : Pairing κ I E n L k D Q a c ε) (w : κ → B → ℤ) ⦃M S⦄ ⦃e : ℝ≥0⦄,
    0 < e → (Words.layout part).arrows (.range' i j) ⊆ S → π.Suits M e → HoldsOnQuotients (π.low.setup J b part).J (i + j) (IsFilled · e b π.low.ring (i + j)) M →
      |π.low.gauge M b part J (ruleOf π.near w) i j S y - π.top.gauge M b part J (ruleOf π.far w) i j S y| ≤ A * e := by
  have _ := Lift.huge_pos (r := d'); have _ := one_le_pencilLiftConstant (K := κ) (r := d') (L := L) a
  obtain ⟨⟨R, big⟩, ⟨T, ten⟩, V, cost⟩ : (∃ R : ℝ≥0, 3 * (Fintype.card κ * huge d') = R) ∧ (∃ T : ℝ≥0, 10 * (Fintype.card κ * huge d') * (Fintype.card κ * huge d' + 3) = T) ∧
    ∃ V : ℝ≥0, price κ d' L a C = V := ⟨⟨.mk _ (by positivity), rfl⟩, ⟨.mk _ (by positivity), rfl⟩, .mk _ (by positivity), rfl⟩
  obtain ⟨A, main⟩ := Lift.Wider.exists_same_gauge (Lift.Sym 𝐀) B K c0 R T i j y
  refine ⟨2 * A * (30 + (1 + R) * V), fun D ε π w M S e e0 sub suits filled => ?_⟩
  rw [π.gauge_top w b part J sub]
  obtain ⟨η, eq⟩ : ∃ η : ℝ, (30 + (1 + R) * V) * e = η := ⟨_, rfl⟩
  obtain ⟨η0, l₁, l₂, l₃⟩ : 0 < η ∧ 30 * e ≤ η ∧ price κ d' L a C * e ≤ η ∧ e + (1 + R) * (price κ d' L a C * e) ≤ η := by
    rw [cost]; and_intros <;> linarith only [eq, NNReal.coe_pos.2 e0, show (0 : ℝ) ≤ V * e by positivity, show (0 : ℝ) ≤ R * V * e by positivity]
  have simple := HoldsOnQuotients.mono (p := fun M => π.Suits M e ∧ IsFilled M e b π.low.ring (i + j)) (J := (π.low.setup J b part).J) (n := i + j)
    ⟨⟨suits, filled.1⟩, fun m l _ z => ⟨suits.quot z, filled.2 m l z⟩⟩ fun _ h => π.simple w b part J p pos far h.1 h.2 big.le l₃
  have sites : (π.high.setup J b part).J = (π.low.setup J b part).J := funext fun m => congrArg (Function.Embedding.trans · _) π.letters.1
  have simple' := sites ▸ simple
  have bound (P : κ → Lift.Worlds.Part 𝐀) := Lift.Worlds.ruleOf_bounded P w (C := R) (big ▸ le_mul_of_one_le_left (by positivity) (by norm_num))
  have one := (π.facts w b p pos far (o := none) suits filled.1 (by simp) π.low.isRing.tame π.high.isRing.tame).2.2.2 (.id _) (fun _ => ⟨1, by simp⟩) le_rfl le_rfl
  obtain ⟨tight, tight', le, many⟩ := π.facts w b p pos far (o := some (Ico i (i + j))) suits filled.1 (by simp [subset_iff]) ((π.low.setup J b part).rings _).tame
    ((π.high.setup J b part).rings _).tame
  let S₀ := {g ∈ S | ∀ s x, g = .ring s x → s = ∅}
  have sub₀ : (Words.layout part).arrows (.range' i j) ⊆ S₀ := fun _ m => ⟨sub m, by obtain ⟨_, _, _, rfl⟩ := m; nofun⟩
  have keep (g) (x : (Words.layout part).Within (Ico i (i + j)) g) (z : ∀ m ∈ List.range' i j, (Words.layout part).tag m g ≠ 0) : (∀ m a, g ≠ .arr m a) ∧ (g ∈ S₀ ↔ g ∈ S) := by
    replace z (m) : (Words.layout part).tag m g ≠ 0 := (em (m ∈ Ico i (i + j))).elim (fun l => z m (by simpa using l)) fun l => x m l ▸ one_ne_zero
    refine ⟨?_, and_iff_left ?_⟩ <;> rintro m _ rfl
    exacts [z m (by simp [Words.layout]), eq_empty_of_forall_notMem fun m l => z m (by simp [Words.layout, l])]
  let F : Letters _ I E D Q := { π.high with
    arrow := π.low.arrow
    central a := (π.low_eq.2 ▸ π.high_eq.1 ▸ π.high_eq.2 ▸ π.below.arrow_mem (T := π.T) π.ξ a :).elim .inl fun e => e ▸ π.high.central a
    comm s a := by rw [π.letters.1, π.letters.2]; exact π.low.comm s a }
  have value (g) (m : g ∈ S₀) : (F.setup J b part).x g = (π.low.setup J b part).x g := by
    change F.value b g = π.low.value b g
    obtain _ | (_ | _ | ⟨_, _, _⟩) | _ | ⟨t, x⟩ := g
    iterate 5 simp only [Letters.value, F, π.letters.1, π.letters.2]
    cases m.2 t x rfl; rfl
  have tie := Lift.Wider.tied_of_strips (σ := π.low.setup J b part) (τ := (π.high.reads (widen π.y)).setup J b part) (P := M) (η := η) (S := S₀) (s := Ico i (i + j))
    (θ := π.ρ.strips π.h' π.T) sites (π.high_eq.1.ge π.below.strips_mem)
    (fun a => show SemiconjBy _ (π.low.arrow a) (π.high.arrow _) by rw [π.low_eq.2, π.high_eq.2]; exact π.below.semiconj π.ξ a) (fun g m => ?rest)
    (fun g m l => value g m ▸ (F.setup J b part).mem l) le (tight.weaken (by linarith only [l₁, η0])) (tight'.weaken (by linarith only [l₁, η0])) fun m l =>
      (many (QuaternionForms.moveHom ((π.low.setup J b part).J m)) (QuaternionForms.exists_move_eq _) (fun x k => le_sup (f := π.low.rings b) l ((π.low.setup J b part).moved m x k))
        fun x k => le_sup (f := π.high.rings b) l (sites ▸ (π.high.setup J b part).moved m x k)).strips.trans l₁
  case rest =>
    have letter (m s) : Commute (QuaternionForms.move (b.copy m) (π.low.letter s).1) (QuaternionForms.move (π.low.J.trans (b.copy m)) (π.ρ.strips π.h' π.T)) :=
      Words.move_move π.low.J (b.copy m) (π.ρ.strips π.h' π.T) ▸ (π.comm s).map (QuaternionForms.moveHom (b.copy m))
    have e := value g m
    obtain _ | (_ | _ | ⟨_, _, _⟩) | _ | ⟨t, x⟩ := g
    · exact .inl ⟨_, _, rfl⟩
    iterate 2 exact .inr ⟨e, fun _ h => (h rfl).elim⟩
    iterate 2 exact .inr ⟨e, fun m h => by simp [Words.layout] at h; cases h; exact letter ..⟩
    cases m.2 t x rfl; exact .inr ⟨e, fun _ h => (h rfl).elim⟩
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at tie
  have first := main (σ := π.low.setup J b part) (τ := (π.high.reads (widen π.y)).setup J b part) (bound π.near) (bound π.near) sub₀ (simple.mono fun _ h => h.1)
    (simple'.mono fun _ h => h.2.1) (ten ▸ Lift.Wider.global_rule_gauges_of_bonds w Lift.Wider.one_le_huge η0 fun p => (Lift.Wider.bonds_self (one.low.2 p)
      ((one.high.2 p).exists_near.imp fun _ => And.left)).mono l₂ l₂) tie
  have second := main (σ := π.high.setup J b part) (τ := π.high.setup J b part) (Lift.Wider.bounded_reading_of_bounded (widen π.y) (bound π.near)) (bound π.far) sub
    (simple'.mono fun _ h => h.2.2.1) (simple'.mono fun _ h => h.2.2.2) (ten ▸ Lift.Wider.global_rule_gauges_of_bonds w Lift.Wider.one_le_huge η0 fun p => (one.high.2 p).bonds_far.mono l₂ l₂)
    (Lift.Wider.tied_self (Lift.Wider.valid_levels_ops _ M _ S) (by positivity) _)
  rw [Lift.Wider.gauge_reading_eq_gauge_rule w (σ := π.high.setup J b part) (τ := (π.high.reads (widen π.y)).setup J b part) (T := S₀) _ rfl (fun _ _ => rfl) (Set.subset_inter sub sub₀)
    fun g x z => (keep g x z).imp_left fun n => by obtain ⟨m, a⟩ | (_ | _ | ⟨_, _, _⟩) | _ | _ := g; exacts [(n m a rfl).elim, rfl, rfl, rfl, rfl, rfl]] at second
  rw [← Lift.Wider.gauge_reading_eq_gauge_rule w (σ := π.low.setup J b part) (τ := π.low.setup J b part) (ι := id) (S := S) (T := S₀) _ rfl (fun _ _ => rfl) (Set.subset_inter sub sub₀)
    fun g x z => ⟨rfl, (keep g x z).2⟩] at first
  exact ((abs_sub_le ..).trans (add_le_add first second)).trans_eq (by rw [← eq]; push_cast; ring)

end Pairing

theorem tame_rings {A : Type} (F : Letters A I E D Q) (b : Words.Blocks Q) : ∀ o, D.IsTame (Wide.rings b F.ring o)
  | none => F.isRing.tame
  | some s => ((F.setup (B := Empty) Empty b fun _ => none).rings s).tame

theorem holdsOnQuotients_of_roomy {A : Type} (F : Letters A I E D Q) (b : Words.Blocks Q) {M : Lat D} {e p x : ℝ≥0} {j} (le : p + e + e ≤ x)
    (h : ∀ o ∈ (range j).powerset.insertNone, M.Roomy (Wide.rings b F.ring o) e p) (J i) : HoldsOnQuotients J i (IsFilled · x b F.ring j) M :=
  ⟨fun o m => (h o m).fills.mono le_rfl (max_le (le_add_self.trans le) ((le_self_add.trans le_self_add).trans le)),
    fun _ _ _ z o m => (((h o m).move (tame_rings F b o) _).quot z).fills.mono le_rfl (max_le (le_add_self.trans le) le)⟩

open Filter Topology in
theorem eventually_filled {α : Type*} {l : Filter α} {M : α → Lat D} {𝓐 A j} {e : ℝ≥0} (b : Words.Blocks Q) (deep : Lat.IsDeep l M 𝓐)
    (mem : ∀ o ∈ (range j).powerset.insertNone, Wide.rings b A o ∈ 𝓐) (pos : 0 < e) : ∀ᶠ i in l, IsFilled (M i) e b A j := (eventually_all_finset _).2 fun o k => by
  obtain ⟨m, size⟩ := deep.bounded
  obtain ⟨x, x0, small⟩ := (((by fun_prop : Continuous fun x : ℝ≥0 => x * m + (1 + x) * x + x).tendsto' 0 0 (by simp)).eventually_le_const pos).exists_gt
  obtain ⟨c, tame⟩ := deep.tame _ (mem o k) (1 + x) (ENNReal.lt_add_right ENNReal.one_ne_top (by positivity))
  filter_upwards [size, (deep.narrow c).eventually_le_const (ENNReal.coe_pos.2 x0), (deep.pure _ (mem o k)).eventually_le_const (ENNReal.coe_pos.2 x0)] with i u v w
  exact (Wide.fills_of (P := M i) (A := Wide.rings b A o) (B := Wide.rings b A o) (Ξ := {1}) (s := 1)
    (fun _ _ _ => QuaternionForms.Gauge.closure_mono _ (times_le.2 fun _ m v i => mem_times m (by simpa using mem_times (φ := (M _).φ) (Set.mem_singleton 1) i)))
    (tame _ _) (by simpa using D.const c 1) rfl Commute.one_right (by simp) u v w).mono le_rfl small

end FormsAsCovers.Summit.Far.Line
