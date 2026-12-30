import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LayerRescaling
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LineEnds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.BaseSurface
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Boundary
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.BaseMajorant

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Set Main Joint Transport Layers Layers.Family
open Fibres (FactorWithLines polars)
open _root_.FormsAsCovers.Summit.Boundary (Scale scales scales_base scales_deg scales_polars)
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open FormsAsCovers.Summit.Line (lo hi)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} (w : FactorWithLines C.pr C.total X) (s : ℝ) {Z u : P → ℝ} {l : List (P → ℝ)}

structure FrobeniusLineData (n : ℕ) : Type 1 where
  Λ : Lined X n ((Five.coords w).map abs).sum
  base (r p) : w.σ (Λ.σ r p) = w.σ p
  factor : ∀ x ∈ w.l, ∀ r p, (x.1 (Λ.σ r p)).1 = (x.1 p).1
  new : ∀ υ ∈ Five.coords w, Λ.New υ
  le : pencils w ≤ (C.fast + C.slow) ∘ w.σ + ((Five.coords w).map abs).sum

abbrev tips : P → ℝ := ends (units w s (spare w s)) + ends ((units w s (spare w s)).map (-·))

abbrev foot (p : P) := ((C.pr (w.σ p)).det, fun υ : {υ // υ ∈ Five.coords w} => υ.1 p)

theorem units_eq : units w s (spare w s) = (Five.coords w).map (exp s • ·) := by simp only [units, spare, Five.coords, List.map_append, List.map_map, Function.comp_def]

theorem tips_eq : tips w s = exp s • ((Five.coords w).map abs).sum := by
  simp only [tips, ends, units_eq, List.smul_sum, List.map_map, ← List.sum_map_add]
  exact congrArg _ (List.map_congr_left fun _ _ => (posPart_add_negPart _).trans (by ext; simp))

theorem mem_lows_of_isLow (low : X.IsLow Z u) (c : IsConvex u) (p : 0 ≤ u) : u ∈ X.lows Z :=
  let ⟨_, ⟨_, _, x, x0, k⟩, dom⟩ := low.dominated; ⟨c, p, x, x0, (k.add (pseudo_of_convex dom.2)).mono (sub_add_sub_cancel ..).le⟩

theorem convex_ends (unit : ∀ υ ∈ l, υ ∈ Grand.Limit.units P) : IsConvex (ends l) ∧ ∀ υ ∈ l, IsConvex (ends l - υ⁺) := by
  induction l with
  | nil => exact ⟨.zero, nofun⟩
  | cons υ l ih =>
  obtain ⟨u, rest⟩ := List.forall_mem_cons.1 unit
  have c := (IsConvex.of_unit u).max .zero
  exact ⟨c.add (ih rest).1, List.forall_mem_cons.2 ⟨(ih rest).1.congr fun _ => (add_sub_cancel_left ..).symm, fun y m => (c.add ((ih rest).2 y m)).congr fun _ => (add_sub_assoc ..).symm⟩⟩

theorem convex_tips (each : ∀ υ ∈ l, υ ∈ Grand.Limit.units P ∧ IsConvex (Z - υ⁺)) : IsConvex ((2 * l.length : ℝ) • Z - (ends l + ends (l.map (-·)))) := by
  induction l with
  | nil => simpa [ends] using! IsConvex.zero
  | cons υ l ih =>
  obtain ⟨⟨u, c⟩, rest⟩ := List.forall_mem_cons.1 each
  refine (((c.add c).add (.of_unit u)).add (ih rest)).congr fun p => ?_
  have : υ⁺ p - (-υ)⁺ p = υ p := congrFun (posPart_sub_negPart υ) p
  change Z p - υ⁺ p + (Z p - υ⁺ p) + υ p + (_ * Z p - (ends l p + ends (l.map (-·)) p)) = 2 * (l.length + 1 : ℕ) * Z p - (υ⁺ p + ends l p + ((-υ)⁺ p + ends (l.map (-·)) p))
  push_cast; linarith

inductive Plain : (P → ℝ) → Prop
  | unit (φ) : Plain fun p => (C.pr (w.σ p)).det.G φ
  | band : Plain (-placeClassProfile w s)
  | line {υ} (c : ℝ) : υ ∈ units w s (spare w s) → Plain (c • υ)
  | wall {x : (P → C.T.P × ℝ) × ℂ} (δ : ℝ) : x ∈ w.l → Plain (C.classes.far.Z ∘ Exact.thin δ ∘ place s x.1)
  | base : (C.T.innerBase C.target.square.full).size ∘ w.σ ∈ X.lows (pencils w) → Plain ((C.T.innerBase C.target.square.full).size ∘ w.σ)
  | add {u v : P → ℝ} : Plain u → Plain v → Plain (u + v)
  | sup {u v : P → ℝ} : Plain u → Plain v → Plain (u ⊔ v)
  | smul {u : P → ℝ} {c : ℝ} : Plain u → 0 ≤ c → Plain (c • u)

variable {w s}

namespace Plain

theorem congr {v} (h : Plain w s u) (e : ∀ p, u p = v p) : Plain w s v := funext e ▸ h

theorem zero : Plain w s 0 := (band.smul le_rfl).congr fun _ => zero_mul _

theorem posPart (h : Plain w s u) : Plain w s u⁺ := h.sup zero

theorem legs : Plain w s (C.fast ∘ w.σ) ∧ Plain w s (C.slow ∘ w.σ) :=
  have one {c : P → Grand.Chain (Graph.base G.n)} (h : ∀ φ, Plain w s fun p => (c p).G φ) : Plain w s fun p => (c p).z :=
    (((h (-_)).congr (v := fun p => -(c p).anomaly 2) fun _ => map_neg ..).posPart.smul (c := (Real.log 2)⁻¹) (by positivity)).congr fun _ => inv_mul_eq_div ..
  ⟨one unit, one (c := fun p => (C.pr (w.σ p)).det.mirror) fun φ => by simpa only [Grand.Chain.mirror_G] using unit (Grand.Test.mirror φ)⟩

theorem ends (h : ∀ υ ∈ l, Plain w s υ) : Plain w s (Layers.ends l) := List.sum_induction _ (fun _ _ => add) zero (List.forall_mem_map.2 fun υ m => (h υ m).posPart)

theorem tips : Plain w s (Long.tips w s) :=
  (ends fun _ m => (line 1 m).congr fun _ => one_mul _).add (ends (List.forall_mem_map.2 fun _ m => (line (-1) m).congr fun _ => neg_one_mul _))

end Plain

variable (w s) in
def plains : PointedCone ℝ (P → ℝ) := ⟨⟨⟨{u | Plain w s u}, Plain.add⟩, Plain.zero⟩, fun c _ h => Plain.smul h c.2⟩

theorem unit_of_mem (m : u ∈ units w s (spare w s)) : u ∈ Grand.Limit.units P := by
  obtain ⟨υ, i, rfl⟩ := List.mem_map.1 (units_eq w s ▸ m); exact Submodule.smul_mem _ _ (Basic.line w i).1

theorem pulls_factor {x} (m : x ∈ w.l) : Exact.Pulls (place (C := C) s x.1) := (Basic.pulls w s m).line (Submodule.smul_mem _ (exp s) (w.factors.each x m).2.1)

theorem eventually_top {x} (m : x ∈ w.l) : ∀ᶠ s in atTop, ∀ q υ, |υ| ≤ |exp s * (x.1 q).2| → |C.classes.far.H ((place s x.1 q).1, υ)| ≤ exp (s ^ 2) * majorant q := by
  obtain ⟨⟨A, size⟩, K, K0, maj⟩ := And.intro C.classes.far.convex.exists_size (w.factors.each x m).1.size
  have A0 := size.nonneg
  filter_upwards [eventually_ge_atTop (C.k + 2 : ℝ), Real.tendsto_exp_atTop.eventually_ge_atTop (A * K)] with s big large q υ l
  have s0 : 0 ≤ s := le_trans (by positivity) big; have one := Real.one_le_exp s0; have := majorant_pos q
  have le : majorant ((place (C := C) s x.1 q).1, υ) ≤ exp s ^ (C.k + 1) * majorant (x.1 q) := by
    change exp |-s| ^ C.k * majorant (x.1 q).1 + |υ| ≤ _ * (majorant (x.1 q).1 + |(x.1 q).2|)
    grw [l, abs_neg, abs_mul, Real.abs_exp, mul_add, abs_of_nonneg s0]
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one C.k.le_succ) (majorant_pos _).le) (mul_le_mul_of_nonneg_right (le_self_pow₀ one C.k.succ_ne_zero) (abs_nonneg _))
  have top : A * K * exp s ^ (C.k + 1) ≤ exp (s ^ 2) := by grw [large, ← pow_succ', ← Real.exp_nat_mul, sq]; gcongr; exact mod_cast big
  refine (size _).trans ?_
  grw [le, maj, ← top]; linarith only

theorem exists_above {R : ℝ} (R0 : 0 < R) (each : ∀ u ∈ l, IsConvex u ∧ ∀ p, |u p| ≤ R * majorant p) : ∃ U ∈ Icc 0 ((2 * l.length : ℝ) • majorant), IsConvex U ∧
    (∀ u ∈ l, IsConvex (R • U - u)) ∧ ∀ U', IsConvex (U' - majorant) → (∀ u ∈ l, IsConvex (R • U' - u)) → IsConvex ((2 * l.length : ℝ) • U' - U) := by
  induction l with
  | nil => exact ⟨0, by simp, .zero, nofun, fun _ _ _ => by simpa using! IsConvex.zero⟩
  | cons u l ih =>
  obtain ⟨⟨cu, le⟩, rest⟩ := List.forall_mem_cons.1 each
  obtain ⟨U, mem, cU, above, below⟩ := ih rest
  have cM := IsConvex.const_mul (Divisors.majorant_mem (P := P)) R0.le; have c := cu.add cM; have inv := (inv_pos.2 R0).le
  refine ⟨fun p => U p + R⁻¹ * (u p + R * majorant p), ⟨fun p => add_nonneg (mem.1 p) (mul_nonneg inv (neg_le_iff_add_nonneg.1 (neg_le_of_abs_le (le p)))),
    fun p => (add_le_add (mem.2 p) (mul_le_mul_of_nonneg_left (add_le_add (le_of_abs_le (le p)) le_rfl) inv)).trans_eq ?_⟩, cU.add (c.const_mul inv), List.forall_mem_cons.2
    ⟨((cU.const_mul R0.le).add cM).congr fun _ => ?_, fun y m => ((above y m).add c).congr fun _ => ?_⟩, fun U' maj all =>
      (((below U' maj fun y m => all y (.tail _ m)).add maj).add ((all u (.head _)).const_mul inv)).congr fun _ => ?_⟩ <;> dsimp <;> push_cast <;> field_simp <;> ring

variable (w s) in
def fixedFactorDivisors : List (P → ℝ) := w.l.map (fun x => C.classes.far.H ∘ place s x.1) ++ w.l.map fun x q => C.classes.far.H ((place s x.1 q).1, 0)

theorem isConvex_sub_of_isHeavy {S} (h : IsSaturatedBaseScale w s S) : ∀ u ∈ fixedFactorDivisors w s, IsConvex (exp (s ^ 2) • S.U.1 - u) :=
  List.forall_mem_append.2 ⟨List.forall_mem_map.2 (h.factor · · |>.1), List.forall_mem_map.2 h.middle⟩

theorem isHeavy_of_isConvex {S : Scale X} (top : ∀ u ∈ fixedFactorDivisors w s, IsConvex (exp (s ^ 2) • S.U.1 - u)) (count : S.l.IsCountablyGenerated) (low : S.B.1 ∈ X.lows (pencils w))
    (wall : ∀ x ∈ w.l, IsConvex (S.B.1 - C.classes.far.Z ∘ place s x.1)) (line : ∀ υ ∈ units w s (spare w s), IsConvex (S.B.1 - υ⁺)) : IsSaturatedBaseScale w s S :=
  ⟨count, low, fun x m => ⟨top _ (List.mem_append_left _ (List.mem_map_of_mem m)), wall x m⟩, line, fun _ m => top _ (List.mem_append_right _ (List.mem_map_of_mem m))⟩

structure IsFixed (X : Summit.Model P d) (H U : (convex P).Convex) : Prop where
  large : X.IsBig H
  big : X.IsBig U
  maj : majorant ∈ Deg U
  deg : U.1 ∈ Deg H
  ample : ∃ c > (0 : ℝ), U.1 - c • H.1 ∈ (convex P).Convex
  low : majorant ≤ U.1

variable (w) in
theorem exists_fixed {U₀ : P → ℝ} (c : IsConvex U₀) (pos : 0 ≤ U₀) : ∃ m : ℝ, ∀ᶠ s in atTop, ∀ᶠ H in polars P, X.IsBig H.1 → ∀ S, IsSaturatedBaseScale w s S → IsConvex (S.U.1 - (U₀ + majorant)) → H.1 ∈ Deg S.H →
    ∃ U, IsFixed X H U ∧ IsConvex (U.1 - (U₀ + majorant)) ∧ (∀ u ∈ fixedFactorDivisors w s, IsConvex (exp (s ^ 2) • U.1 - u)) ∧ U.1 ≤ m • majorant ∧ IsConvex ((4 * w.l.length + 2 : ℝ) • S.U.1 - U.1) := by
  obtain ⟨M, size⟩ := c.exists_size
  have cM : IsConvex (majorant (P := P)) := Divisors.majorant_mem
  refine ⟨M + 4 * w.l.length + 2, ?_⟩
  filter_upwards [w.l.finite_toSet.eventually_all.2 fun _ => eventually_top (w := w)] with s le
  obtain ⟨E, mem, cE, above, below⟩ := exists_above (l := fixedFactorDivisors w s) (exp_pos (s ^ 2)) <| List.forall_mem_append.2
    ⟨List.forall_mem_map.2 fun x m => ⟨pulls_factor m C.classes.far.convex, (le x m · _ le_rfl)⟩,
      List.forall_mem_map.2 fun x m => ⟨(Basic.pulls w s m).line (zero_mem _) C.classes.far.convex, (le x m · _ (abs_zero.trans_le (abs_nonneg _)))⟩⟩
  rw [show (2 * (fixedFactorDivisors w s).length : ℝ) = 4 * w.l.length by simp only [fixedFactorDivisors, List.length_append, List.length_map]; push_cast; ring] at mem below
  filter_upwards [Fibres.polars_mem (Tests.Space.mem_div (Y := convex P) ((c.add cM).add cE))] with H deg big S heavy fixed mH
  obtain ⟨⟨x, x0, ample⟩, A, top⟩ := And.intro S.ample (IsConvex.exists_size H.2)
  obtain ⟨ε, (ε0 : 0 < ε), one, -, tiny⟩ := (eventually_mem_nhdsWithin.and ((eventually_mul A one_pos).and (eventually_dominates mH x0))).exists
  have cH := IsConvex.const_mul H.2 ε0.le; have total := ((c.add cM).add cE).add cH
  have low : ε • H.1 ≤ U₀ + majorant + E + ε • H.1 := le_add_of_nonneg_left (add_nonneg (add_nonneg pos fun p => (majorant_pos p).le) mem.1)
  refine ⟨⟨U₀ + majorant + E + ε • H.1, total⟩, ⟨big, ⟨total, (big.smul ε0).2.trans low, (big.smul ε0).3.trans_le (Summit.Free.vol_mono (X := X) cH total low)⟩,
    ⟨1, (total.add cM).congr fun _ => ?_, ((c.add cE).add cH).congr fun _ => ?_⟩, add_mem deg (ε • (convex P).polar H).2, ⟨ε, ε0, ((c.add cM).add cE).congr fun _ => ?_⟩,
    le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_left pos) mem.1) (big.smul ε0).2⟩,
    (cE.add cH).congr fun _ => ?_, fun u m => ((above u m).add (((c.add cM).add cH).const_mul (exp_pos (s ^ 2)).le)).congr fun _ => ?_, fun p => by
      have := majorant_pos p
      at_place; grw [le_of_abs_le (size p), le_of_abs_le (top p), mem.2 p]; at_place; linarith only [mul_lt_mul_of_pos_right one this],
    (((below S.U ((fixed.add c).congr fun _ => ?_) (isConvex_sub_of_isHeavy heavy)).add fixed).add (IsConvex.add ample tiny)).congr fun _ => ?_⟩ <;> at_place <;> ring

theorem ends_eq {a b x y t : ℝ} (l : 0 ≤ b - a) : (b - a) * (x - max t 0 + y) + -a * t = (b - a) * (x + y) - max (a * t) (b * t) := by
  rw [mul_add, mul_add, mul_sub, mul_max_of_nonneg _ _ l, sub_mul b a t]; grind only [max_def]

namespace FrobeniusLineData
variable (ρ : FrobeniusLineData w n)

def lined (s : ℝ) : Lined X n (tips w s) := ρ.Λ.scale (exp_pos s) (tips_eq w s)

theorem line (m : u ∈ units w s (spare w s)) : (ρ.lined s).New u := fun r p => by
  obtain ⟨υ, i, rfl⟩ := List.mem_map.1 (units_eq w s ▸ m); exact (congrArg _ (ρ.new υ i r p)).trans (mul_left_comm ..)

theorem old (f : u.FactorsThrough w.σ) : (ρ.lined s).IsLineInvariant u := fun r p => f (ρ.base r p)

theorem thin_eq {x} (m : x ∈ w.l) (δ r) : (Exact.thin δ ∘ place s x.1) ∘ (ρ.lined s).σ r = Exact.thin (δ / (r + 1 : ℕ)) ∘ place (C := C) s x.1 := funext fun p =>
  Prod.ext (congrArg (Exact.place C.k (-s)) (ρ.factor x m r p)) <| show δ⁻¹ * (exp s * (x.1 ((ρ.lined s).σ r p)).2) = _⁻¹ * (exp s * (x.1 p).2) by
    rw [show exp s * (x.1 ((ρ.lined s).σ r p)).2 = _ * (exp s * (x.1 p).2) from ρ.line (List.mem_append_left _ (List.mem_map_of_mem m)) r p, inv_div]; ring

theorem plain (h : Plain w s u) (r) : Plain w s (u ∘ (ρ.lined s).σ r) := by
  induction h with
  | unit φ => exact (Plain.unit φ).congr fun p => congrArg (C.pr · |>.det.G φ) (ρ.base r p).symm
  | band => exact Plain.band.congr fun p => congrArg (fun q => -C.classes.V (Exact.place C.k (-s) q)) (ρ.base r p).symm
  | line c m => exact (Plain.line (c * (r + 1 : ℕ)) m).congr fun p => (mul_assoc ..).trans (congrArg _ (ρ.line m r p).symm)
  | wall δ m => exact (Plain.wall _ m).congr fun p => congrArg C.classes.far.Z (congrFun (ρ.thin_eq m δ r) p).symm
  | base m => exact (Plain.base m).congr fun p => congrArg (C.T.innerBase _).size (ρ.base r p).symm
  | add _ _ a b => exact a.add b
  | sup _ _ a b => exact a.sup b
  | smul _ p a => exact a.smul p

set_option maxHeartbeats 800000 in
theorem exists_walls [NeZero d] (sound : IsSound w) {l} (sub : l ⊆ w.l) : ∃ (B : _) (v : (ρ.lined s).Walls (pencils w) (l.length * (hi C.classes.far.Z - lo C.classes.far.Z)) B),
    (Plain w s B ∧ Plain w s v.b) ∧ (∀ B', (∀ x ∈ l, IsConvex (B' - C.classes.far.Z ∘ place s x.1)) → IsConvex ((l.length : ℝ) • B' - B)) ∧ ∀ x ∈ l, IsConvex (B - C.classes.far.Z ∘ place s x.1) := by
  induction l with
  | nil => rw [List.length_nil, Nat.cast_zero, zero_mul]; exact ⟨0, .base (fun _ _ => rfl) (zero_mem _), ⟨.zero, .zero⟩, fun _ _ => by simpa using! IsConvex.zero, nofun⟩
  | cons x l ih =>
  obtain ⟨m, rest⟩ := List.cons_subset.1 sub
  obtain ⟨B, old, plain, below, above⟩ := ih rest
  have cZ : IsConvex C.classes.far.Z := (C.classes.far.dominates _ (.inl rfl)).convex
  have mem : (exp s • fun q => (x.1 q).2) ∈ units w s (spare w s) := List.mem_append_left _ (List.mem_map_of_mem m)
  have width := sub_nonneg.2 (Summit.Line.hasEnds cZ).le; have u c := IsConvex.of_unit (Submodule.smul_mem _ c (unit_of_mem mem)); have wall := sound.wall s x m
  rw [List.length_cons, Nat.cast_succ, add_one_mul]
  refine ⟨B + C.classes.far.Z ∘ place s x.1, old.add ⟨fun p => C.classes.far.Z ((place s x.1 p).1, 0), fun p => max (lo C.classes.far.Z * (exp s * (x.1 p).2)) (hi C.classes.far.Z * (exp s * (x.1 p).2)),
    fun r p => congrArg (fun q => C.classes.far.Z (Exact.place C.k (-s) q, 0)) (ρ.factor x m r p), fun r p => ?_, ⟨by simpa [Exact.thin, Function.comp_def] using wall.2 0, wall.1⟩,
    ⟨(u _).max (u _), ?_⟩, fun p => le_of_forall_pos_le_add fun ε z => ?_, .of_limit fun ε z => ?_⟩,
    ⟨plain.1.add ((Plain.wall 1 m).congr fun _ => by simp [Exact.thin]), plain.2.add ((Plain.wall 0 m).congr fun _ => by simp [Exact.thin])⟩,
    fun B' all => ((below B' fun y m => all y (.tail _ m)).add (all x (.head _))).congr fun _ => by at_place; ring,
    List.forall_mem_cons.2 ⟨by simpa using old.low.2.1, fun y m => ((above y m).add wall.1.1).congr fun _ => sub_add_eq_add_sub ..⟩⟩
  · simp only [show exp s * (x.1 ((ρ.lined s).σ r p)).2 = _ * (exp s * (x.1 p).2) from ρ.line mem r p, mul_max_of_nonneg _ _ (r + 1).cast_nonneg, mul_left_comm _ ((r + 1 : ℕ) : ℝ)]
  · refine (((((convex_ends fun _ => unit_of_mem).2 _ mem).add (convex_ends (l := (units w s (spare w s)).map (-·))
      (List.forall_mem_map.2 fun _ m => neg_mem (unit_of_mem m))).1).const_mul width).add (u (-lo C.classes.far.Z))).congr fun p => ?_
    change _ * (ends _ p - max (exp s * (x.1 p).2) 0 + ends _ p) + _ * (exp s * (x.1 p).2) = _ * (ends _ p + ends _ p) - max _ _
    exact ends_eq width
  · have := majorant_pos (place (C := C) s x.1 p)
    obtain ⟨A, -, l⟩ := Summit.Model.exists_extremes cZ (ε := ε / (3 * majorant (place (C := C) s x.1 p))) (by positivity)
    exact (l (place s x.1 p)).1.trans_eq (congrArg₂ _ (add_comm ..) (by field_simp))
  obtain ⟨K, K0, maj⟩ := (pulls_factor (s := s) m).size
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt z (3 * K)
  obtain ⟨A, a, l⟩ := Summit.Model.exists_extremes cZ η0
  refine ⟨_, Basic.pulls w s m a, fun p => (le_sub_iff_add_le.2 (l (place s x.1 p)).2).trans ?_⟩
  have := majorant_pos p
  grw [maj, ← small]; apply le_of_eq; at_place; simp only [Joint.place]; ring

end FormsAsCovers.Summit.Far.Long.FrobeniusLineData
