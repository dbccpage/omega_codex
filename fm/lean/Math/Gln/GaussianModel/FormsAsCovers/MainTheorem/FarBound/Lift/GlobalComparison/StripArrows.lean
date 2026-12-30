import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.GlobalPart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.FrameArrows

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Tests.Filtration
open GaussianFoundations.Laurent (OpField)
open Grand.Limit (Divisors)
open Lift (Frac numbers)
open Lift.Wider (widen)
open scoped Grand.GradedComplexes

variable {P P' ι V K Φ N : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  {Λ Λ' : Degrees K Φ} {deg deg' : V → Deg H} {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module 𝒱.R N] {h h' : Deg H'} {T : ℕ+} {δ δ' : ℝ} {j : ℕ}
  {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {F' : Λ'.Frame fun v w => sectionsOfDegree X H (deg' w - deg' v)} {φ : Φ →+* Module.End 𝒱.R N} {W : Words.Pair N 𝒱}

variable (f T) in
abbrev cellAt (a : Deg H') : X.self.Fn := cellOf X T (f.lines.slope a)

theorem cellAt_comm (a b : Deg H') : Commute (cellAt f T a) (cellAt f T b) := (Diagonal.termwise X).injective <| by
  rw [map_mul, map_mul, termwise_cell (f := f), termwise_cell (f := f)]; exact (Commute.all ..).map _

theorem low_one {g : Deg H'} (pos : 0 ≤ g.1) : f.low H' (X'.self.all.of g 1) = 1 := by
  rw [Product.low, RingHom.comp_apply, RingHom.comp_apply, value_of (X'.self.all.one pos), RingHom.map_one, RingHom.map_one]

variable (k) in
include k in
theorem cellAt_mul {a b : Deg H'} (le : a.1 ≤ b.1) : cellAt f T b * cellAt f T a = cellAt f T a := by
  have e := cell_low (f := f) T (a := a) (b := b) (x := X'.self.all.of (b - a) 1) (of_mem ..)
  rwa [low_one (g := b - a) (sub_nonneg.2 le), one_mul] at e

theorem IsLong.weaken (l : IsLong n k h T δ) (le : δ' ∈ Set.Icc δ (T : ℕ)) : IsLong n k h T δ' :=
  ⟨l.1, l.2, ⟨l.mem.1.trans le.1, le.2⟩, l.product.imp fun _ => .imp_right fun b i => (b i).imp_right fun b => by grw [b, le.1], l.period⟩

theorem abs_share_le (l : f.lines.Within T h) (l' : f.lines.Within T h') {x : ℝ} (near : ∀ i, |f.lines.breadth i h' - f.lines.breadth i h| ≤ x) :
    |f.lines.share T h' - f.lines.share T h| ≤ Fintype.card ι * (x / (T : ℕ)) := by
  have one {a} (w : f.lines.Within (H' := H') T a) (i) : |f.lines.breadth i a / (T : ℕ)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (w i).1 (by simp))]; exact div_le_one_of_le₀ (w i).2 (by simp)
  rw [Lines.share, Lines.share, ← card_univ]
  induction (univ : Finset ι) using cons_induction with
  | empty => simp
  | cons i s _ ih =>
  have x0 := (abs_nonneg _).trans (near i)
  rw [prod_cons, prod_cons, card_cons]
  refine (abs_sub_le _ (f.lines.breadth i h' / (T : ℕ) * ∏ i ∈ s, f.lines.breadth i h / (T : ℕ)) _).trans ?_
  grw [← mul_sub, ← sub_mul, abs_mul, abs_mul, one l', ih, abs_prod, prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => one l i, ← sub_div,
    abs_div, near, Nat.abs_cast]
  exact le_of_eq (by push_cast; ring)

namespace Ray
variable (ρ : Ray n deg (k.mid h) F) (ρ' : Ray n deg' (k.mid h') F')

variable (h' T) in
def strip (j : ℕ) : Φ := F.act (ρ.row j) (ρ.row j) (cellAt f T (j • h') - cellAt f T (j • h))

variable (h' T) in
def strips : Φ := ρ.strip h' T (d' + 1) + ρ.strip h' T (numbers d').b

theorem strip_mem : ρ.strip h' T j ∈ F.ring := F.mem (sub_mem (cellOf_mem f T ..) (cellOf_mem f T ..))

theorem strips_mem : ρ.strips h' T ∈ F.ring := add_mem ρ.strip_mem ρ.strip_mem

theorem commute_strips {x : Φ} {J} (comm : ∀ v w t, QuaternionForms.move J t ∈ sectionsOfDegree X H (deg w - deg v) → Commute x (F.act v w (QuaternionForms.move J t))) :
    Commute x (QuaternionForms.move (evenMap J) (ρ.strips h' T)) := by
  have one (j : ℕ) : Commute x (QuaternionForms.move (evenMap J) (ρ.strip h' T j)) := by
    have m : cellAt f T (j • h') - cellAt f T (j • h) ∈ sectionsOfDegree X H (deg (ρ.row j) - deg (ρ.row j)) := sub_mem (cellOf_mem f T ..) (cellOf_mem f T ..)
    obtain ⟨γ, e⟩ := QuaternionForms.exists_move_eq J (cellAt f T (j • h') - cellAt f T (j • h))
    rw [strip, move_act F m]; exact comm _ _ _ (e ▸ Diagonal.smul_mem_sections₃ γ m)
  rw [strips, ← QuaternionForms.moveHom_apply, map_add]; exact (one _).add_right (one _)

theorem rank_cell (w : IsWord F φ W) (l : IsLong n k h T δ) (le : j ≤ n) : rank (onPairs W W (φ (F.act (ρ.row j) (ρ.row j) (cellAt f T (j • h))))) =
    f.lines.share T (j • h) * rank (onPairs W W (φ (F.act (ρ.row j) (ρ.row j) 1))) := by
  rw [ρ.rank_act w (isAt le) (isAt le) (cellOf_mem f T ..), ← ρ.len_eq w (isAt le), ← SecMod.len_free _ (l.within le)]; rfl

structure Below (y : Axes.Form (X'.self.all.deg H')) : Prop where
  act : F'.act = F.act
  row : ρ'.row = ρ.row
  ne : ρ.row (d' + 1 : ℕ) ≠ ρ.row (numbers d').b
  far : (numbers d').b ≤ n
  eq : h' = h + y.g
  nonneg : 0 ≤ y.g.1
  one : f.low H' y.x = 1

variable {ρ ρ'} {y : Axes.Form (X'.self.all.deg H')} (b : ρ.Below ρ' y)
include b

theorem Below.cell (j : ℕ) : cellAt f T (j • h') * cellAt f T (j • h) = cellAt f T (j • h) := cellAt_mul k (nsmul_le_nsmul_right (b.eq ▸ le_add_of_nonneg_right b.nonneg) j)

set_option maxHeartbeats 800000 in
theorem Below.semiconj (ξ a) : SemiconjBy (1 - ρ.strips h' T) (ρ.arrow T ξ a) (ρ'.arrow T ξ (widen y a)) := by
  have order : d' + 1 ≤ (numbers d').b := by have := (numbers d').wide; omega
  have mem (a : Deg H') (v) : cellAt f T a ∈ sectionsOfDegree X H (deg v - deg v) := cellOf_mem f T ..
  have left {v s} (m : s ∈ sectionsOfDegree X H (deg (ρ.row (numbers d').b) - deg v)) (e : cellAt f T ((numbers d').b • h) * s = s) :
      ρ.strips h' T * F.act v (ρ.row (numbers d').b) s = 0 := by
    rw [strips, add_mul, strip, strip, F.orth _ _ _ _ b.ne, F.mul _ _ m, ← e, ← mul_assoc, sub_mul, b.cell, cellAt_mul k le_rfl, sub_self, zero_mul, map_zero, add_zero]
  have right (j : ℕ) (v s) : F.act (ρ.row j) v (s * cellAt f T (j • h')) - F.act (ρ.row j) v (s * cellAt f T (j • h')) * ρ.strip h' T j = F.act (ρ.row j) v (s * cellAt f T (j • h)) := by
    rw [strip, F.mul _ _ (sub_mem (mem ..) (mem ..)), mul_assoc, mul_sub, b.cell, cellAt_mul k le_rfl, mul_sub, map_sub, sub_sub_cancel]
  obtain _ | x | q := a
  · change _ * F.act _ _ _ = F'.act _ _ _ * _
    rw [b.act, b.row, one_sub_mul, left (mem ..) (cellAt_mul k le_rfl), sub_zero, mul_one_sub, strips, mul_add, strip, F.orth _ _ _ _ b.ne.symm, zero_add]
    simpa only [one_mul] using (right (numbers d').b (ρ.row (numbers d').b) 1).symm
  · have m := (DirectSum.decompose (X'.self.all.deg H') x ((numbers d').b • h - (d' + 1) • h)).2
    have deg : (numbers d').b • h' - (d' + 1) • h' = (numbers d').b • h - (d' + 1) • h + (y ^ ((numbers d').b - (d' + 1))).g := by
      rw [b.eq, Grand.GradedComplexes.pow_g, sub_nsmul _ order]; module
    change _ * F.act _ _ _ = F'.act _ _ _ * _
    rw [b.act, b.row, deg, DirectSum.coe_decompose_mul_add_of_right_mem _ (y ^ _).mem, RingHom.map_mul, show (y ^ ((numbers d').b - (d' + 1))).x = y.x ^ _ from rfl,
      RingHom.map_pow, b.one, one_pow, mul_one, one_sub_mul, left (ρ.act_mem (isAt (order.trans b.far)) (isAt b.far) (ρ.mul (cellOf_mem f T _ _) (low_mem k m))) (cell_low T m),
      sub_zero, mul_one_sub, strips, mul_add, show _ * ρ.strip h' T (numbers d').b = 0 from F.orth _ _ _ _ b.ne, add_zero]
    exact (right ..).symm
  exact Submonoid.mem_center_iff.1 (ξ q).2 _

theorem Below.cell_mem (a : Deg H') (v) : F.act v v (cellAt f T a) ∈ F'.ring ⊓ F.ring := ⟨b.act ▸ F'.mem (cellOf_mem f T ..), F.mem (cellOf_mem f T ..)⟩

theorem Below.strips_mem : ρ.strips h' T ∈ F'.ring := by
  simpa only [strips, strip, map_sub] using add_mem (sub_mem (b.cell_mem ..).1 (b.cell_mem ..).1) (sub_mem (b.cell_mem ..).1 (b.cell_mem ..).1)

theorem Below.arrow_mem (ξ) : ∀ a, ρ.arrow T ξ a ∈ F'.ring ∨ ρ.arrow T ξ a = ρ'.arrow T ξ a
  | .row => .inl (b.cell_mem ..).1
  | .frac _ => .inr rfl
  | .sec _ => .inl <| by
    have order : d' + 1 ≤ (numbers d').b := by have := (numbers d').wide; omega
    change F.act _ _ _ ∈ _
    rw [← b.act, ← b.row]
    refine F'.mem (ρ'.act_mem (isAt (order.trans b.far)) (isAt b.far) (ρ'.mul (cellOf_mem f T _ _) (Diagonal.sections_mono₂ ?_ (low_mem k (Subtype.prop _)))))
    rw [← map_sub, ← map_sub, sub_eq_add_neg, sub_eq_add_neg, ← sub_nsmul _ order, ← sub_nsmul _ order]
    exact fun p => nsmul_le_nsmul_right (show h.1 ≤ h'.1 from b.eq ▸ le_add_of_nonneg_right b.nonneg) _ (f.lines.zero p)

variable {U : Words.Pair N 𝒱} {η : ℝ} (w : IsWord F φ U) (w' : IsWord F' φ W) (l : IsLong n k h T δ) (l' : IsLong n k h' T δ')
  (same : ∀ x ∈ F'.ring ⊓ F.ring, |rank (onPairs U U (φ x)) - rank (onPairs W W (φ x))| ≤ η)
include w w' l l' same

theorem Below.rank_strip (le : j ≤ n) : rank (onPairs W W (φ (ρ.strip h' T j))) ≤ |f.lines.share T (j • h') - f.lines.share T (j • h)| * len (spaceOf W) + 2 * η := by
  have one := ρ.rank_cell w l le; have two := ρ'.rank_cell w' l' le
  rw [b.act, b.row] at two
  have mem (a : Deg H') : cellAt f T a ∈ sectionsOfDegree X H (deg (ρ.row j) - deg (ρ.row j)) := cellOf_mem f T ..
  have ring {s} (x : s ∈ sectionsOfDegree X H (deg (ρ.row j) - deg (ρ.row j))) : F.act (ρ.row j) (ρ.row j) s ∈ F'.ring ⊓ F.ring := ⟨b.act ▸ F'.mem (by rwa [sub_self] at x ⊢), F.mem x⟩
  let e (s) := onPairs W W (φ (F.act (ρ.row j) (ρ.row j) s))
  have comp {s t} (x : s ∈ sectionsOfDegree X H (deg (ρ.row j) - deg (ρ.row j))) (y : t ∈ sectionsOfDegree X H (deg (ρ.row j) - deg (ρ.row j))) : e s ≫ e t = e (t * s) :=
    ((w'.keeps (ring x).1).comp_eq (w'.keeps (ring y).1)).trans (congrArg _ ((φ.map_mul ..).symm.trans (congrArg φ (F.mul _ _ x))))
  have fro := rank_frobenius (e (cellAt f T (j • h') - cellAt f T (j • h))) (e (cellAt f T (j • h'))) (e (cellAt f T (j • h)))
  have back := (cellAt_comm (j • h) (j • h')).eq.trans (b.cell (T := T) j)
  rw [comp (mem _) (mem _), back, comp (sub_mem (mem _) (mem _)) (mem _), comp (sub_mem (mem _) (mem _)) (mem _), mul_sub, mul_sub, back, b.cell, cellAt_mul k le_rfl,
    cellAt_mul k le_rfl, sub_self, show rank (e 0) = 0 from (congrArg rank (onPairs_zero (w'.keeps (ring (zero_mem _)).1) (by simp))).trans (by simp)] at fro
  obtain ⟨lo, hi⟩ := (l.within le).share
  have x : |rank _ - rank (e _)| ≤ η := same _ (ring (mem (j • h)))
  have y : |rank _ - rank (e 1)| ≤ η := same _ (ring ((sub_self (deg (ρ.row j))).symm ▸ ρ.one))
  change rank (e _) ≤ _
  linarith only [fro, one, show rank (e _) = _ * rank (e 1) from two, le_of_abs_le x, mul_le_mul_of_nonneg_left (neg_le_of_abs_le y) lo, mul_le_of_le_one_left ((abs_nonneg _).trans x) hi,
    mul_le_mul (le_abs_self (f.lines.share T (j • h') - f.lines.share T (j • h))) (rank_le_src (e 1)) (rank_nonneg _) (abs_nonneg _)]

theorem Below.rank_strips {ε} (near : ∀ j ≤ n, |f.lines.share T (j • h') - f.lines.share T (j • h)| ≤ ε) : rank (onPairs W W (φ (ρ.strips h' T))) ≤ 2 * ε * len (spaceOf W) + 4 * η := by
  have order : d' + 1 ≤ n := by have := (numbers d').wide; have := b.far; omega
  have := len_nonneg (spaceOf W)
  have keeps (j) : Sends W W (φ (ρ.strip h' T j)) := w'.keeps (by rw [strip, map_sub]; exact sub_mem (b.cell_mem ..).1 (b.cell_mem ..).1)
  grw [strips, map_add, (keeps _).add_eq (keeps _), RamanujanBound.rank_add_le, b.rank_strip w w' l l' same order, b.rank_strip w w' l l' same b.far, near _ order, near _ b.far]
  linarith

end Ray
end FormsAsCovers.Summit.Far.Line
