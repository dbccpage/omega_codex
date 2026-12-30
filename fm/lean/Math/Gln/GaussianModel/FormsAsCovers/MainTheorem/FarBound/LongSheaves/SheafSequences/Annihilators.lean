import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.PathExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.StripReduction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.LowAndWideClasses

set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Main Fibres Joint Finset
open Short (Rig cone_congr comes_congr comes_zero)
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : FactorWithLines C.pr C.total X} {mid : P → P} {s : ℚ} {ρ : Rig w s}
  {φ : Grand.Exponent (Graph.base G.n)} {guides : Finset (Option ℝ)} (x : Far.Steady.FlatGeometry ι X₀ turn mid ρ φ guides) (card : w.spare.length + w.l.length = Fintype.card ι) (l j : ℕ)

namespace Cuts

set_option quotPrecheck false
local notation "𝐭" => Global.tips x.R.along.toProduct
local notation "𝐊" => x.R.map.base.cone

theorem summand_mem {u v : P → ℝ} {H : (convex P).Convex} (a : IsConvex u) (b : IsConvex (v - u)) : v ∈ Deg H → u ∈ Deg H
  | ⟨c, _, (m : IsConvex _)⟩ => ⟨c, Boxes.isConvex_congr (Boxes.isConvex_add₂ (Boxes.isConvex_add₂ m b) (Boxes.isConvex_add₂ a a)) (by module), Boxes.isConvex_congr (Boxes.isConvex_add₂ m b) (by module)⟩

theorem poles_middle {E : Type} [AddCommGroup E] [Module ℚ E] {Ω : Submodule ℚ E} {ord : E →+ P → ℝ} (f : Line.Product ι X₀ X) (T : Far.Steady.Strip Ω)
    (old : ∀ φ p, ord φ (Global.middle f p) = ord φ p) (l a) : End.poles f T ord l a ∘ Global.middle f = ∑ i : Option (Bool ⊕ T.J), (ord (T.cut l (i.getD (.inl false))))⁻ := funext fun p => by
  simp only [Function.comp_apply, End.poles, Pi.add_apply, Pi.smul_apply, End.tips_middle, smul_zero, add_zero, Finset.sum_apply]
  refine sum_congr rfl ?_
  rintro (_ | i) - <;> simp [End.lowAnnihilatorOrders, negPart_def, End.tips_middle, old, show T.cut l (.inl false) = T.y from rfl]

theorem deg_congr {u v : P → ℝ} {H : (convex P).Convex} (m : v ∈ Deg H) (e : ∀ p, u p = v p) : u ∈ Deg H := funext e ▸ m

include card in
theorem tips_eq : tips w s = exp s • 𝐭 := by
  have inj : x.R.along.υ.Injective := fun i j e => by
    have := (x.R.along.υ_pair ..).symm.trans ((congrFun e (x.R.along.pair (Classical.arbitrary _) (Pi.single j 1))).trans (x.R.along.υ_pair ..))
    simpa [Pi.single_apply] using this
  have same : univ.val.map x.R.along.υ = ↑(w.l.map (fun x p => (x.1 p).2) ++ w.spare) := Multiset.eq_of_le_of_card_le
    ((Multiset.le_iff_subset (univ.nodup.map inj)).2 fun υ m => by simpa only [Multiset.mem_coe, x.serves.lines] using (Multiset.mem_map.1 m).imp fun _ => And.right)
    (by simp [← card, add_comm])
  have sum (g : (P → ℝ) → P → ℝ) : ((units w s (spare w s)).map g).sum = ∑ i, g (exp s • x.R.along.υ i) := by
    rw [show units w s (spare w s) = (w.l.map (fun x p => (x.1 p).2) ++ w.spare).map (exp s • ·) by rw [List.map_append, List.map_map]; rfl, ← Multiset.sum_coe, ← Multiset.map_coe,
      ← Multiset.map_coe, ← same, Multiset.map_map, Multiset.map_map]; rfl
  refine (congrArg₂ (· + ·) (sum (·⁺)) ((congrArg List.sum (List.map_map (g := (·⁺)) (f := (-·)))).trans (sum _))).trans (funext fun p => ?_)
  rw [← sum_add_distrib, Finset.sum_apply]
  exact (sum_congr rfl fun i _ => (posPart_add_negPart (exp s * x.R.along.υ i p)).trans (by simp)).trans (mul_sum univ (|x.R.along.υ · p|) (exp s)).symm

def cut (i : Bool ⊕ x.T.J) : P → ℝ := x.S.blank.ord (x.T.cut l i)

abbrev Ω := End.lowAnnihilatorOrders x.R.along.toProduct x.T x.S.blank.ord l (j * exp s / 2)

abbrev D₀ := End.poles x.R.along.toProduct x.T x.S.blank.ord l (j * exp s / 2)

def O : P → ℝ := ∑ i, (cut x 0 i)⁻

def B : P → ℝ := C.chained.pull majorant ∘ w.σ + (O x + ∑ i, ((cut x l i)⁺ + (cut x l i)⁻))

theorem isLevel_cut (i) : IsLevel x.R s (cut x l i) ∧ IsLevel x.R s (-cut x l i) := by
  obtain ⟨ψ, e⟩ := x.dets l i
  rw [cut, e]; exact ⟨.unit ψ.val, Eq.subst (funext fun p => map_neg (C.pr (w.σ p)).det.G _) (IsLevel.unit (-ψ.val))⟩

theorem parts_mem (i) : (cut x l i)⁺ ∈ 𝐊 ∧ (cut x l i)⁻ ∈ 𝐊 := (isLevel_cut x l i).imp (·.sup .zero |>.mem le_sup_right) (·.sup .zero |>.mem le_sup_right)

theorem O_mem : O x ∈ 𝐊 := sum_mem fun i _ => (parts_mem x 0 i).2

theorem sum_parts (t : Finset _) : ∑ i ∈ t, ((cut x l i)⁺ + (cut x l i)⁻) ∈ 𝐊 := sum_mem fun i _ => (parts_mem x l i).elim add_mem

theorem pull_size : C.chained.pull majorant = C.chained.size := funext fun p =>
  (C.chained.nonneg p).eq_or_lt.elim (fun e => (Counted.Base.pull_zero e.symm).trans e) fun z => Counted.Base.pull_val (B := C.chained) ⟨_, z⟩

theorem size_mem : C.chained.pull majorant ∘ w.σ ∈ 𝐊 := x.R.mem_cone.2 ⟨comes_congr (x.S.comes Divisors.majorant_mem) (congrArg (_ ∘ ·) x.same), 
  fun p => (C.chained.nonneg (w.σ p)).trans (congrFun pull_size _).ge⟩

theorem isLevel (low : (C.T.innerBase C.target.square.full).size ∘ w.σ ∈ X.lows (pencils w)) : IsLevel x.R s (B x l) ∧ 0 ≤ B x l :=
  ⟨.add ⟨(x.R.mem_cone.1 (size_mem x)).1, (Plain.base low).congr fun _ => congrFun pull_size.symm _, fun _ _ e => congrArg (C.chained.pull majorant) e⟩ <| .add
    (sum_induction _ _ (fun _ _ => .add) .zero fun i _ => (isLevel_cut x 0 i).2.sup .zero)
    (sum_induction _ _ (fun _ _ => .add) .zero fun i _ => ((isLevel_cut x l i).1.sup .zero).add ((isLevel_cut x l i).2.sup .zero)),
    (x.R.mem_cone.1 (add_mem (size_mem x) (add_mem (O_mem x) (sum_parts x l _)))).2⟩

theorem size : B x l + 𝐭 - x.R.size ∈ 𝐊 := cone_congr (add_mem (O_mem x) (sum_parts x l univ)) <| by
  rw [show x.R.size = C.chained.pull majorant ∘ w.σ + 𝐭 from funext fun p => (x.S.size p).trans (congrArg (C.chained.pull majorant · + _) (congrFun x.same p)), B]; abel

theorem less_O : B x l - O x ∈ 𝐊 := cone_congr (add_mem (size_mem x) (sum_parts x l univ)) (by rw [B]; abel)

open Classical in
theorem less_parts (i) : B x l - ((cut x l i)⁺ + (cut x l i)⁻) ∈ 𝐊 :=
  cone_congr (add_mem (size_mem x) (add_mem (O_mem x) (sum_parts x l (univ.erase i)))) <|
    (show ∀ {a b c d e : P → ℝ}, c + e = d → a + (b + c) = a + (b + d) - e by rintro _ _ _ _ _ rfl; abel) (sum_erase_add univ (fun i => (cut x l i)⁺ + (cut x l i)⁻) (mem_univ i))

theorem le_O : (x.T.core x.S.blank.ord 0)⁻ ≤ O x := sup_le (neg_le.2 <| le_inf' _ _ fun _ m => neg_le.1 <|
  le_sup_left.trans (single_le_sum (f := fun i => (cut x 0 i)⁻) (fun _ _ => negPart_nonneg _) m)) (x.R.mem_cone.1 (O_mem x)).2

theorem lines_mem : (j * exp s / 2) • 𝐭 ∈ 𝐊 := (𝐊).smul_mem (by positivity) (cone_congr (Short.ends_mem x.R) (funext fun _ => Finset.sum_apply ..))

theorem poles_mem : ∀ i, (Ω x l j i)⁻ ∈ 𝐊
  | some i => (parts_mem x l i).2
  | none => x.R.mem_cone.2 ⟨(comes_congr ((x.R.mem_cone.1 (lines_mem x j)).1.add (isLevel_cut x l (.inl false)).2.1) (neg_sub ..).symm).sup comes_zero, le_sup_right⟩

theorem dom (i) : D₀ x l j + B x l - (Ω x l j i)⁺ ∈ 𝐊 ∧ IsConvex (D₀ x l j + B x l + (Ω x l j i)⁺) := by
  classical
  refine ⟨?_, Boxes.isConvex_congr (Boxes.isConvex_add₂ (End.dominates_poles (f := x.R.along.toProduct) (T := x.T) (j := l) (l := j * exp s / 2) x.S.blank.unit (by positivity) i).1
    (x.R.map.base.convex (add_mem (less_O x l) (O_mem x)))) (by abel)⟩
  have rest : (j * exp s / 2) • 𝐭 + B x l - Ω x l j i ∈ 𝐊 := by
    have each (i) : B x l - cut x l i ∈ 𝐊 := cone_congr (add_mem (less_parts x l i) (nsmul_mem (parts_mem x l i).2 2)) (by
      linear_combination (norm := abel) -posPart_sub_negPart (cut x l i))
    obtain _ | i := i
    · exact cone_congr (add_mem (nsmul_mem (lines_mem x j) 2) (each (.inl false))) (show _ = _ - (cut x l (.inl false) - _) by abel)
    exact cone_congr (add_mem (lines_mem x j) (each i)) (add_sub ..)
  refine cone_congr (add_mem rest (sum_mem (t := univ.erase i) fun i _ => poles_mem x l j i)) ?_
  rw [sum_erase_eq_sub (mem_univ i), D₀, End.poles]
  linear_combination (norm := abel) posPart_sub_negPart (Ω x l j i)

theorem ord_middle (ψ p) : x.S.blank.ord ψ (Global.middle x.R.along.toProduct p) = x.S.blank.ord ψ p :=
  congrArg (C.chained.pull ((torusOf x.A).ord ψ) <| x.S.σ ·) (x.R.along.fst_pair ..)

theorem areCuts {k : List (Scales.LinePolynomialData d ρ.b)} (W : Global.Walls x.R.along.toProduct k) : ∀ᶠ j in atTop, AreCuts x.R.along.toProduct k l (Ω x l j) (D₀ x l j) :=
  (((tendsto_natCast_atTop_atTop.atTop_mul_const (exp_pos s)).atTop_div_const two_pos).eventually (End.eventually_under x.S.blank.unit W x.leads.cuts)).mono fun j h =>
    have z : 0 ≤ j * exp s / 2 := by positivity
    ⟨h l, fun i => ⟨(End.convex_lowAnnihilatorOrders x.S.blank.unit z i).1, End.lowAnnihilatorOrders_le (ord_middle x) z i⟩, End.dominates_poles x.S.blank.unit z⟩

include card

theorem areGiven : AreGiven x.R (B x l) ((j : ℝ) • tips w s - flat w s φ)⁺ (D₀ x l j) := by
  have eq := poles_middle x.R.along.toProduct x.T (ord_middle x) l (j * exp s / 2)
  refine ⟨⟨add_mem (sum_mem fun i _ => poles_mem x l j i) (lines_mem x j), cone_congr (sum_mem (t := univ) fun (i : Option _) _ => (parts_mem x l (i.getD (.inl false))).2) eq.symm⟩,
    fun H base lines wall => ?_⟩
  have each (i) : (cut x l i)⁻ ∈ Deg H :=
    summand_mem (x.R.map.base.convex (parts_mem x l i).2) (x.R.map.base.convex (cone_congr (add_mem (less_parts x l i) (parts_mem x l i).1) (by abel))) base
  refine ⟨add_mem (sum_mem ?_) (Submodule.smul_mem _ _ lines), deg_congr (Submodule.sum_mem _ (t := univ) fun (i : Option _) _ => each (i.getD (.inl false))) (congrFun eq)⟩
  rintro (_ | i) -
  swap; · exact each i
  refine deg_congr (Submodule.smul_mem _ (2⁻¹ : ℝ) wall) fun p => ?_
  rw [tips_eq x card, congrArg ((j : ℝ) • exp s • 𝐭 - ·) x.flat]
  change max (-(x.S.blank.ord x.T.y p - j * exp s / 2 * 𝐭 p)) 0 = 2⁻¹ * max (j * (exp s * 𝐭 p) - 2 * x.S.blank.ord x.T.y p) 0
  rw [mul_max_of_nonneg _ _ (by simp)]; congr 1 <;> ring

variable {l j} (deep : 4 * (l + x.T.K) ≤ j)
include deep

theorem strip_le {p} (pos : 0 < strip w s (flat w s φ) j p) (i) : strip w s (flat w s φ) j p ≤ 2 * Ω x l j i p := by
  have e : strip w s (flat w s φ) j p = min (ρ.b.V p) (2 * x.S.blank.ord x.T.y p) - j * (ρ.b.z p + exp s * 𝐭 p) :=
    congr(min $(congrFun ρ.eq.2.1.symm p) $(congrFun x.flat p) - j * ($(congrFun ρ.eq.1.symm p) + $(congrFun (tips_eq x card) p)))
  have z := x.leads.cuts.nonneg p; have lines := mul_nonneg j.cast_nonneg (mul_nonneg (exp_pos s).le (Global.tips_nonneg x.R.along.toProduct p))
  have fibre := mul_nonneg j.cast_nonneg z
  obtain ⟨u, v⟩ := le_min_iff.1 (le_refl (min (ρ.b.V p) (2 * x.S.blank.ord x.T.y p)))
  obtain _ | i := i
  · change _ ≤ 2 * (x.S.blank.ord x.T.y p - j * exp s / 2 * 𝐭 p); linarith only [e, v, fibre]
  have le : _ ≤ Ω x l j (some i) p := (x.leads.le_core (j := l) (q := p) (by linarith only [e, u, pos, lines, fibre])).trans (Far.Steady.Strip.core_le i p)
  linarith only [e, v, le, lines, mul_le_mul_of_nonneg_right (show 4 * (l + x.T.K : ℝ) ≤ j from mod_cast deep) z]

theorem le (i) : (2⁻¹ : ℝ) • (strip w s (flat w s φ) j)⁺ ≤ (Ω x l j i)⁺ := fun p => (inv_mul_le_iff₀ two_pos).2 <|
  have z := mul_nonneg zero_le_two (le_max_right (Ω x l j i p) 0)
  max_le ((le_or_gt _ 0).elim (·.trans z) fun pos => (strip_le x card deep pos i).trans (mul_le_mul_of_nonneg_left (le_max_left ..) zero_le_two)) z

theorem apart (p) (pos : 0 < strip w s (flat w s φ) j p) : O x p = 0 := (Finset.sum_apply ..).trans <| sum_eq_zero fun i _ =>
  max_eq_right (neg_nonpos.2 (pos_of_mul_pos_right (pos.trans_le (strip_le x card (l := 0) (by omega) pos (some i))) zero_le_two).le)

end Cuts
end FormsAsCovers.Summit.Far.Long
