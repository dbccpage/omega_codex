import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.SimpleWordCriterion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.SimpleFamilies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.FrameArrows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.RuleProperties

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Line

open RamanujanBound Transport Finset Filter Topology
open GaussianFoundations.Laurent (OpField Lies)
open QuaternionForms (moveHom exists_move_eq)
open Grand.Limit (Divisors)
open Lift (Frac numbers)
open Lift.Worlds (ruleOf)
open Words (Lat)
open scoped NNReal

variable {P P' ι V K Φ κ B G Arr : Type} [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ] {Λ₀ Λ' : Degrees K Φ}

variable [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' N M : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'}
  {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} [Fintype V] [Fintype κ] {deg : V → Deg H} {L : Levels f.lines H H'} (z : Sizes d d' (Fintype.card ι))
  {F : Λ₀.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (ρ : Ray N deg (L.fits.mid L.h) F)

local notation "𝐀" => X'.self.all.rich H'

abbrev _root_.FormsAsCovers.Summit.Far.Degrees.Frame.chart {𝔽 : Type} [OpField 𝔽] {sec : V → V → AddSubgroup 𝔽} (F : Λ₀.Frame sec) (t : Λ'.IsTame F.ring) : Λ'.Frame sec :=
  { F with isRing := { F.isRing with tame := t } }

abbrev Ray.level (t : Λ'.IsTame F.ring) (n : ℕ) : Ray N deg (L.fits.mid (L.pol n)) (F.chart t) := Ray.cast (F := F.chart t) { ρ with } (by simp [Levels.pol])

def Ray.arrows (n : ℕ) (ξ : Frac 𝐀 → Submonoid.center Φ) : Lift.Sym 𝐀 → Φ := (ρ.level F.isRing.tame n).arrow (z.period n) ξ

def Ray.limit (j : ℕ) : ℝ := (j / (8 * (z.M : ℕ)) : ℝ) ^ Fintype.card ι * ‖F.act (ρ.row j) (ρ.row j) 1‖

theorem Ray.tendsto_weight (j) : Tendsto (fun n => (ρ.level F.isRing.tame n).weight (z.period n) j) atTop (𝓝 (ρ.limit z j)) := by
  rw [limit, show ∀ x : ℝ, x ^ Fintype.card ι = ∏ _ : ι, x by simp]
  refine .mul_const _ (tendsto_finsetProd _ fun i _ => ?_)
  have := (((tendsto_pow_atTop_atTop_of_one_lt (r := (4 : ℝ)) (by simp)).const_div_atTop (f.lines.breadth i L.h / 2)).add_const 1).mul_const (j / (8 * (z.M : ℕ)) : ℝ)
  rw [zero_add, one_mul] at this
  refine this.congr fun n => ?_
  rw [map_nsmul, Levels.pol, map_add, map_smul, z.cast_period, L.fits.breadth_ends, nsmul_eq_mul, smul_eq_mul]
  field_simp; ring

variable (κ M) in
def Ray.const (a : ℕ → ℝ) : ℝ≥0 := (max (∑ j ∈ Ico 1 M, a j * ρ.limit z j) (Fintype.card κ * ρ.limit z 1 / (100 * (numbers d').C))).toNNReal

theorem numbers_pos : 0 < (numbers d').C := lt_of_lt_of_le (by positivity) (numbers d').big.1

theorem Ray.const_pos [Nonempty κ] (a) (ne : F.act (ρ.row 1) (ρ.row 1) 1 ≠ 0) : 0 < ρ.const κ M z a := Real.toNNReal_pos.2 <| lt_max_of_lt_right <| by
  have := numbers_pos (d' := d'); have := norm_pos_iff.2 ne
  rw [limit, Nat.cast_one, Nat.cast_one]; positivity

set_option maxHeartbeats 1600000 in
theorem HasPencils.areSimple [Grand.Variety.Serves K Φ] {E : ℝ} (p : HasPencils ι d d' M N E) (E0 : 0 ≤ E) (far : (numbers d').N < M) (late : ∀ᶠ n in atTop, L.Late z n)
    (wide : 3 * (N + 2) ≤ 16 * (z.M : ℕ)) {Λ : ℕ → Degrees K Φ} (tame : ∀ j, (Λ j).IsTame F.ring) {ξ : ℕ → Frac 𝐀 → Submonoid.center Φ} {𝒰 a 𝒬} {𝒩 : Set Φ}
    (charts : ∀ n j, AreLocal N f (L.pol n) (F.chart (tame j)) 𝒰 (ξ j)) {parts : ℕ → κ → Lift.Worlds.Part 𝐀} (w : κ → B → ℤ) (sums : ∀ᶠ n in atTop, Sums M (L.pol n) 𝒰 (parts n) a 𝒬)
    (scalar : ∀ j, ∀ x ∈ 𝒩, Lies ∅ x ∧ ∃ c, x ∈ (Λ j).sec c) (nil : ∀ j, ∀ q ∈ 𝒬, q.1 ∈ 𝒰 ∧ (ξ j q).1 ∈ 𝒩) {C : ℝ≥0} (big : 3 * (Fintype.card κ * Lift.huge d') ≤ C) :
    Boxes.AreSimple (ρ.const κ M z a) C Λ 𝒩 F.ring (fun n j => ρ.arrows z n (ξ j)) fun n => ruleOf (parts n) w := by
  have C0 := numbers_pos (d' := d')
  refine ⟨fun n => Lift.Worlds.ruleOf_bounded _ w (le_trans (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) Lift.huge_pos.le) (by simp)) big), scalar, fun k b η pos => ?_⟩
  let x (n) := ∑ j ∈ Ico 1 M, a j * (ρ.level F.isRing.tame n).weight (z.period n) j
  let y (n) := Fintype.card κ * (ρ.level F.isRing.tame n).weight (z.period n) 1 / (100 * (numbers d').C)
  let θ (n : ℕ) : ℝ := 12 * 2 ^ n / (z.period n : ℕ)
  let e (n) := pencilLiftConstant κ d' M a * (E * (θ n * b + θ n))
  have small : Tendsto θ atTop (𝓝 0) := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).const_div_atTop (12 / (16 * (z.M : ℕ)))).congr fun n => by
    simp only [θ, z.cast_period, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; field_simp
  have error : Tendsto e atTop (𝓝 0) := by simpa using (((small.mul_const b).add small).const_mul E).const_mul (pencilLiftConstant κ d' M a)
  have const : Tendsto (fun n => max (max (x n) (y n)) 0) atTop (𝓝 (ρ.const κ M z a)) :=
    ((tendsto_finsetSum _ fun j _ => (ρ.tendsto_weight z j).const_mul _).max (((ρ.tendsto_weight z 1).const_mul _).div_const _)).max tendsto_const_nhds
  filter_upwards [late, sums, ((error.add error).add ((const.sub_const (ρ.const κ M z a : ℝ)).abs.mul_const b)).eventually_le_const (u := η) (by simpa)]
    with n late sums less j G 𝓐 Y σ frame arrow t mem m
  obtain ⟨deep, bound⟩ := (Lat.tendsto_deep t).1 (tendsto_id (x := Lat.deep (Λ j) 𝓐 𝒩 m))
  have long := late.isLong (n := N) (T := z.period n) (by rw [z.cast_period, ← mul_assoc, mul_comm _ (3 : ℝ)]; gcongr ?_ * _; exact mod_cast wide)
  have weighs {A : Subring Φ} (m : A ∈ 𝓐) (ψ le copy) := p.eventually_weighs (ρ.level (tame j) n) far long deep (charts n j) w sums
    (bound.mono fun W h q i => ⟨(nil j q i).1, h.2 _ (nil j q i).2⟩) (t A m) m ψ le copy (η := θ n) (by positivity)
  have first := weighs (frame ▸ mem.1 : σ.frame ∈ 𝓐) (.id _) frame.ge fun x => ⟨1, (one_smul ..).symm⟩
  have each := (eventually_all_finset (range k).powerset).2 fun s _ => (deep.tight (mem.2 s) pos).and <| (eventually_all_finset s).2 fun i l =>
    weighs (mem.2 s) (moveHom (σ.J i)) (fun x m => le_sup (f := σ.ring) l (σ.moved i x (frame.ge m))) (exists_move_eq _)
  filter_upwards [first, each, deep.tight (frame ▸ mem.1 : σ.frame ∈ 𝓐) pos] with W first each tight short
  have m0 := W.base.space.len_nonneg
  have t1 := one_le_pencilLiftConstant (K := κ) (r := d') (L := M) a
  have upper : pencilLiftConstant κ d' M a * (E * (θ n * W.base.space.len + θ n)) ≤ e n := by grw [short]
  have e0 : 0 ≤ e n := le_trans (by positivity) upper
  have near : |(ruleOf (parts n) w).len (W.ops σ.tame σ.arrow) - x n * W.base.space.len| ≤ e n := arrow ▸ first.near.trans upper
  have large : y n * W.base.space.len ≤ x n * W.base.space.len + e n := by
    rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity), mul_assoc]; exact first.large.trans (mul_le_mul_of_nonneg_left (add_le_add_right upper _) (by positivity))
  have top : max (max (x n) (y n)) 0 * W.base.space.len ≤ x n * W.base.space.len + e n := by
    rw [max_mul_of_nonneg _ _ m0, max_mul_of_nonneg _ _ m0]
    exact max_le (max_le (by linarith) large) (by linarith [(abs_le.1 near).2, ((ruleOf (parts n) w).len_mem (X := W.ops σ.tame σ.arrow)).1])
  have bot := mul_le_mul_of_nonneg_right ((le_max_left (x n) (y n)).trans (le_max_left _ 0)) m0
  have close := abs_le.1 ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left ((abs_of_nonneg m0).trans_le short) (abs_nonneg (max (max (x n) (y n)) 0 - ρ.const κ M z a))))
  refine ⟨fun s l => (each s (mem_powerset.2 l)).1, tight, by linarith only [(abs_le.1 near).2, bot, close.2, less, e0], by linarith only [(abs_le.1 near).1, top, close.1, less],
    fun s l i o => ?_⟩
  simp only [σ.arr, arrow]
  exact ((each s (mem_powerset.2 l)).2 i o).ruleCondition.weaken (by positivity) (show 0 ≤ pencilLiftConstant κ d' M a * (E * (θ n * W.base.space.len + θ n)) by positivity)
    (by rwa [Lift.Worlds.ruleOf_C]) (upper.trans (by linarith only [less, e0, close.1, close.2]))

end FormsAsCovers.Summit.Far.Line
