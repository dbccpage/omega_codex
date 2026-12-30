import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.StripArrows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.LocalWords
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.PolarisationPencils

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

variable (D) in
def regulars : Set Φ := {x | x ∈ Submonoid.center Φ ∧ ∃ c, x ∈ D.sec c}

variable (κ d' L a) in
def factor (s : ℕ → ℝ) : ℝ := max (∑ j ∈ Ico 1 L, a j * s j) (Fintype.card κ * s 1 / (100 * (numbers d').C))

theorem abs_factor_le {s t : ℕ → ℝ} (far : (numbers d').N < L) (h : ∀ j ≤ L, |s j - t j| ≤ ε) : |factor κ d' L a s - factor κ d' L a t| ≤ pencilLiftConstant κ d' L a * ε := by
  have z := (abs_nonneg _).trans (h _ le_rfl); have one : 1 ≤ 100 * (numbers d').C := by linarith [(numbers d').big.1]
  grw [pencilLiftConstant, ← Lift.Wider.one_le_huge]
  have x : 0 ≤ Fintype.card κ * ε := by positivity
  have y : 0 ≤ (∑ j ∈ Ico 1 L, |a j|) * ε := by positivity
  refine (abs_max_sub_max_le_max ..).trans (max_le ?_ ?_)
  · simp only [← sum_sub_distrib, ← mul_sub]
    grw [abs_sum_le_sum_abs, sum_le_sum (g := (|a ·| * ε)) fun j m => by grw [abs_mul, h j (mem_Ico.1 m).2.le], ← sum_mul]; linarith only [x, y, z]
  grw [← sub_div, ← mul_sub, abs_div, div_le_self (abs_nonneg _) (one.trans (le_abs_self _)), abs_mul, Nat.abs_cast, h 1 (by omega)]; linarith only [y, z]

variable (κ I E n L k D Q a c ε) in
structure Pairing : Type 1 where
  {V : Type}
  [rows : Fintype V]
  {Λ Λ' : Degrees K Φ}
  {deg deg' : V → Deg H}
  {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)}
  {F' : Λ'.Frame fun v w => sectionsOfDegree X H (deg' w - deg' v)}
  {h h' : Deg H'}
  {T : ℕ+}
  {δ u : ℝ}
  {y : Axes.Form (X'.self.all.deg H')}
  {𝒰 : Set (Lift.Chart 𝐀)}
  {𝒩 : Set (Frac 𝐀)}
  ρ : Ray n deg (k.mid h) F
  ρ' : Ray n deg' (k.mid h') F'
  (ξ ξ' : Frac 𝐀 → Submonoid.center Φ)
  𝓓 : Set Φ
  (near far : κ → Lift.Worlds.Part 𝐀)
  first : κ
  (low top : Letters (Lift.Sym 𝐀) I E D Q)
  below : ρ.Below ρ' y
  list : ρ'.list = ρ.list
  ring : F'.ring ≤ F'.ring ⊓ F.ring ⊔ .closure (regulars D)
  long : IsLong n k h T δ ∧ IsLong n k h' T δ
  small : δ / (T : ℕ) ≤ ε ∧ u ≤ ε ∧ |factor κ d' L a (ρ.weight T) - c| ≤ ε ∧ ε ≤ 1
  share : ∀ j ≤ n, |f.lines.share T (j • h') - f.lines.share T (j • h)| ≤ ε
  sums : Sums L h (near first).D.charts near a 𝒩
  under (p : κ) : Under u (near p) (far p) y 𝒰
  narrow : (∀ c ∈ (near first).D.charts, Dom 𝐀 ((n : ℝ)⁻¹ • h) c.u.g) ∧ ∀ c ∈ 𝒰, Dom 𝐀 ((n : ℝ)⁻¹ • h') c.u.g
  regular (q : Frac 𝐀) : ∃ c, (ξ q).1 ∈ D.sec c
  ratio {q : Frac 𝐀} : q.1 ∈ 𝒰 → ∀ v w t t', F.act v w (t * f.low H' (q.1.s q.2).x * t') = ξ q * F.act v w (t * f.low H' q.1.u.x * t')
  central : 𝓓 ⊆ Submonoid.center Φ
  nil : ∀ q ∈ 𝒩, q.1 ∈ (near first).D.charts ∧ ∃ j : ℕ, (ξ q).1 ^ j ∈ 𝓓
  has {𝒱 : FormsAsCovers.Bound.Flat.Values} {Y : (X'.self.all.axes H').Mod 𝒱.R} : Lift.Inv 𝒰 Y → (∀ ⦃q : Frac 𝐀⦄ ⦃j : ℕ⦄, q.1 ∈ 𝒰 → (ξ q).1 ^ j ∈ 𝓓 → Kills (q.1.s q.2 ^ j) (𝟙 Y.obj)) →
    (∀ ⦃z⦄, ActsByAnnihilator k F' (regulars D) 𝓓 z → Dom 𝐀 ((n : ℝ)⁻¹ • h') z.g → Kills z (𝟙 Y.obj)) → ∀ p, (far p).D.Has Y
  low_eq : low.ring = F.ring ∧ low.arrow = ρ.arrow T ξ
  top_eq : top.ring = F'.ring ∧ top.arrow = ρ'.arrow T ξ'
  same (p : κ) {q : Frac 𝐀} : q.1 ∈ (far p).D.charts → ξ' q = ξ q
  shared : top.J = low.J ∧ ∀ i, (top.letter i).1 = low.letter i
  comm (i : I ⊕ E) : Commute (low.letter i).1 (QuaternionForms.move low.J (ρ.strips h' T))

attribute [instance] Pairing.rows

theorem size_le_len {𝒱 : FormsAsCovers.Bound.Flat.Values} {S : Lift.Support 𝐀} {Z : Ops (Lift.Sym 𝐀) (GenericFibreTheory.Rational.Spaces 𝒱.R)} {Y e} (n : S.Near Z.e Y e) :
    size S.h Y ≤ huge d' ^ 2 * (len Z.obj + e) := by
  have test : S.IsTest (R := 𝒱.R) 0 := ⟨fun _ _ _ _ _ _ _ => (add_zero _).symm, fun _ _ => by simpa using size_nonneg ..⟩
  have := n.nonneg; have := len_nonneg Z.obj; have := Lift.C_pos (r := d'); have := Lift.huge_pos (r := d')
  have big : 10 ^ 4 * (numbers d').C ≤ huge d' := by linarith [Lift.le_huge (r := d') (n := 1)]
  refine (size_le_charge_add_test test n.has n.reg).trans (le_trans (b := 100 * (numbers d').C * (2 * huge d' * (len Z.obj + e))) ?_ ?_)
  · gcongr _ * ?_
    linarith only [neg_le_of_abs_le (n.abs_le test), test.length_le Z, mul_le_mul_of_nonneg_right big n.nonneg, show 0 ≤ huge d' * len Z.obj by positivity]
  grw [show 100 * (numbers d').C ≤ huge d' / 2 by linarith]; exact le_of_eq (by ring)

theorem free_eq_zero {R : Type} [Ring R] [BigLength R] {M : SecMod R X H} {z : Axes.Form (X'.self.all.deg H')} (T)
    (h : ∀ ⦃a b⦄, z.g = b - a → M.act (k.mid a) (k.mid b) (f.low H' z.x) = 0) (a b) : (M.free k T).act a b z.x = 0 := by
  obtain e | e := ne_or_eq (z.g + a) b
  · exact GrMod.act_of_ne _ z.mem e
  replace e := eq_sub_of_add_eq e
  exact Limits.zero_of_comp_mono ((M.corner k T).incl.app b) (by rw [GrMod.Hom.comm, (M.lowered_act k (e ▸ z.mem)).trans (h e), Limits.comp_zero])

namespace Pairing
variable (π : Pairing κ I E n L k D Q a c ε) (w : κ → B → ℤ) {N : Type} {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module 𝒱.R N] {φ : Φ →+* Module.End 𝒱.R N}
  {U : Words.Pair N 𝒱} {m e : ℝ}

def high : Letters (Lift.Sym 𝐀) I E D Q :=
  have key : ∀ s, π.ρ'.arrow π.T π.ξ s = π.top.arrow s ∨ ∃ q, s = .frac q | .row | .sec _ => .inl (by rw [π.top_eq.2]; rfl) | .frac q => .inr ⟨q, rfl⟩
  { π.top with
    arrow := π.ρ'.arrow π.T π.ξ
    central s := by
      obtain e | ⟨q, rfl⟩ := key s
      exacts [e ▸ π.top.central s, .inr ⟨π.regular q, ∅, le_rfl, by simp, fun γ _ => FormsAsCovers.Near.Lift.fixed_of_central (π.ξ q).2 γ⟩]
    comm i s := by
      obtain e | ⟨q, rfl⟩ := key s
      exacts [e ▸ π.top.comm i s, (Wide.move_central (π.ξ q).2 π.top.J).symm ▸ Submonoid.mem_center_iff.1 (π.ξ q).2 _] }

theorem high_eq : π.high.ring = π.F'.ring ∧ π.high.arrow = π.ρ'.arrow π.T π.ξ := ⟨π.top_eq.1, rfl⟩

theorem letters : π.high.J = π.low.J ∧ ∀ i, (π.high.letter i).1 = π.low.letter i := π.shared

variable (κ d' L a C) in
def price : ℝ := (pencilLiftConstant κ d' L a + huge d' ^ 2) * (8 * C + 3)

include π in
theorem nonneg : 0 ≤ ε := (abs_nonneg _).trans π.small.2.2.1

theorem weight_le (far : (numbers d').N < L ∧ L ≤ n) : |factor κ d' L a (π.ρ'.weight π.T) - c| ≤ 2 * pencilLiftConstant κ d' L a * ε := by
  have z := π.nonneg
  refine ((abs_sub_le ..).trans (add_le_add (abs_factor_le (ε := ε) far.1 fun j l => ?_) π.small.2.2.1)).trans
    (by linarith only [le_mul_of_one_le_left z (one_le_pencilLiftConstant (K := κ) (r := d') (L := L) a)])
  grw [Ray.weight, Ray.weight, π.below.act, π.below.row, ← sub_mul, abs_mul, abs_norm, π.share j (l.trans far.2), GaussianFoundations.Laurent.rank_le_one, mul_one]

variable (p : HasRounds ι d d' L n C) (pos : 0 ≤ C) (far : (numbers d').N < L ∧ L ≤ n) (m0 : 0 ≤ m) (small : ε * m ≤ e)

include π pos m0 small in
theorem error_le : C * (π.δ / (π.T : ℕ) * m + 3 * e) ≤ 4 * C * e := by grw [π.small.1, small]; exact le_of_eq (by ring)

include π pos m0 small in
theorem len_le {Z : Words.Ops _ 𝒱} {s : ℕ → ℝ} (h : Weighs (pencilLiftConstant κ d' L a * (4 * C * e)) (∑ j ∈ Ico 1 L, a j * (s j * m)) (s 1 * m) π.near w Z)
    (l : |factor κ d' L a s - c| ≤ 2 * pencilLiftConstant κ d' L a * ε) : |(ruleOf π.near w).len Z - c * m| ≤ price κ d' L a C * e ∧ 4 * C * e ≤ price κ d' L a C * e := by
  have one := one_le_pencilLiftConstant (K := κ) (r := d') (L := L) a; have z := (mul_nonneg π.nonneg m0).trans small; have := Lift.C_pos (r := d')
  obtain ⟨h, -, large⟩ := h
  simp only [← mul_assoc (a _), ← sum_mul] at h large
  have : 0 ≤ huge d' ^ 2 * (8 * C + 3) * e := by positivity
  have k : |(∑ j ∈ Ico 1 L, a j * s j) * m - factor κ d' L a s * m| ≤ pencilLiftConstant κ d' L a * (4 * C * e) := by
    rw [factor, max_mul_of_nonneg _ _ m0, abs_sub_comm, abs_of_nonneg (by simp), sub_le_iff_le_add', max_le_iff, div_mul_eq_mul_div, div_le_iff₀' (by positivity), mul_assoc _ (s 1)]
    exact ⟨le_add_of_nonneg_right (by positivity), large⟩
  refine ⟨(abs_sub_le _ (factor κ d' L a s * m) _).trans ?_, by grw [price, ← one]; linarith only [this, z, mul_nonneg pos z]⟩
  grw [(abs_sub_le ..).trans (add_le_add h k), ← sub_mul, abs_mul, l, abs_of_nonneg m0, mul_assoc _ ε, small, price]; linarith only [this, mul_nonneg (zero_le_one.trans one) z]

include p pos far m0 small

set_option maxHeartbeats 600000 in
theorem low_word (good : IsGood (regulars D) π.F π.ρ.list π.𝓓 m (3 * e) φ U) : letI Z := U.ops (φ <| π.ρ.arrow π.T π.ξ ·)
    |(ruleOf π.near w).len Z - c * m| ≤ price κ d' L a C * e ∧ ∀ p, ∃ Y, Nonempty ((π.near p).D.Near Z.spaces.e Y (price κ d' L a C * e)) := by
  have sub := (π.under π.first).sub.1
  obtain ⟨Y, q⟩ := p π.ρ π.long.1 (𝒰 := (π.near π.first).D.charts) (ξ := π.ξ) good.word m0 good.generic
    ⟨fun m => good.sends _ ⟨Subtype.prop _, π.regular _⟩, fun m => π.ratio (sub m)⟩ π.narrow.1
  have le := π.error_le pos m0 small
  have has := π.sums.has q.inv fun x m => (π.nil x m).2.imp fun _ z => q.nil (π.nil x m).1 (good.kills _ z)
  let Z := U.ops (φ <| π.ρ.arrow π.T π.ξ ·)
  have car : Carries _ π.h _ _ Z.spaces.e := (spaces_ops U (φ <| π.ρ.arrow π.T π.ξ ·) ▸ q.carries.some :).mono le
  have reg (j m) := (le_of_add_le_of_nonneg_left (q.reg j m) (kerLen_nonneg ..)).trans le
  obtain ⟨near, more⟩ := π.len_le w pos m0 small (π.sums.weighs w (Z := Z) (x := (π.ρ.weight π.T · * m)) far.1 has car fun j m =>
    ⟨reg j m, by simpa only [Ray.weight, mul_assoc] using (q.len j (Ico_subset_Icc_self m)).trans le⟩)
      (π.small.2.2.1.trans (le_mul_of_one_le_left π.nonneg (by linarith only [one_le_pencilLiftConstant (K := κ) (r := d') (L := L) a])))
  refine ⟨near, fun i => ⟨Y, ?_⟩⟩
  replace car := car.mono more
  rw [← π.sums.deg i] at car reg
  exact ⟨car.fst, car.snd, has i, fun j m => (reg j (Icc_subset_Ico_right far.1 m)).trans more, car.row, car.sec, fun x m => car.frac x (π.sums.sub i m),
    ⟨by rw [len_cokernel]; exact sub_le_iff_le_add'.2 car.first, by rw [len_cokernel]; exact sub_le_iff_le_add'.2 car.second⟩, car.inj⟩

set_option maxHeartbeats 1000000 in
theorem high_word (good : IsGood (regulars D) π.F' π.ρ'.list π.𝓓 m (3 * e) φ U) (short : U.space.len ≤ m + 2 * e) : letI Z := U.ops (φ <| π.ρ'.arrow π.T π.ξ ·)
    |(ruleOf π.near w).len (Z.comap (widen π.y)) - c * m| ≤ price κ d' L a C * e ∧ ∀ p, (π.under p).Holds (price κ d' L a C * e) Z.spaces := by
  have sub := (π.under π.first).sub.1
  obtain ⟨Y, q⟩ := p π.ρ' π.long.2 (𝒰 := π.𝒰) (ξ := π.ξ) good.word m0 good.generic
    ⟨fun m => good.sends _ ⟨Subtype.prop _, π.regular _⟩, fun m => π.below.act ▸ π.ratio m⟩ π.narrow.2
  have le := π.error_le pos m0 small
  have has := π.sums.has (q.inv.mono sub) fun x m => (π.nil x m).2.imp fun _ z => q.nil (sub (π.nil x m).1) (good.kills _ z)
  have has' := π.has q.inv (fun _ _ m z => q.nil m (good.kills _ z)) fun _ z dom => q.kill good.word dom (free_eq_zero _ (z.act good π.ρ'))
  let Z := U.ops (φ <| π.ρ'.arrow π.T π.ξ ·)
  have car : Carries _ π.h' _ _ Z.spaces.e := (spaces_ops U (φ <| π.ρ'.arrow π.T π.ξ ·) ▸ q.carries.some :).mono le
  have reg (j m) := (le_of_add_le_of_nonneg_left (q.reg j m) (kerLen_nonneg ..)).trans le
  replace short : len Z.spaces.obj ≤ m + 2 * e := (Lift.Worlds.len_toSpace ..).trans_le short
  have deg (i) : (π.far i).D.h = π.h' := by rw [(π.under i).eq, π.sums.deg, ← π.below.eq]
  have near (i) : (Lift.Wider.more (π.far i).D (π.under i).sub.2 (π.under i).small).Near Z.spaces.e Y (4 * C * e) := by
    rw [← deg i] at car reg
    exact ⟨car.fst, car.snd, ⟨(has' i).1, q.inv, (has' i).3, (has' i).4⟩, fun j m => reg j (Icc_subset_Ico_right far.1 m), car.row, car.sec, car.frac,
      ⟨by rw [len_cokernel]; exact sub_le_iff_le_add'.2 car.first, by rw [len_cokernel]; exact sub_le_iff_le_add'.2 car.second⟩, car.inj⟩
  have inv (i) := ((π.under i).localClassOfGlobalPart 𝒱).inv_charts q.inv (has' i)
  have low : Nonempty (Carries (coh 0 Y) π.h (4 * C * e) (π.near π.first).D.charts (Z.comap (widen π.y)).spaces.e) := by
    obtain ⟨n, -⟩ := ((π.under π.first).localClassOfGlobalPart 𝒱).exists_near sub (near _) (has _)
    rw [← π.sums.deg π.first]
    exact ⟨n.fst, n.snd, n.row, n.sec, n.frac, sub_le_iff_le_add'.1 ((len_cokernel _).ge.trans n.onto.1), sub_le_iff_le_add'.1 ((len_cokernel _).ge.trans n.onto.2), n.inj⟩
  have rows (j : ℕ) : irreg Y (j • π.h) = irreg Y (j • π.h') ∧ len ((coh 0 Y).obj (j • π.h)) = len ((coh 0 Y).obj (j • π.h')) := by
    rw [← deg π.first, ← π.sums.deg π.first]
    exact ⟨(Lift.Wider.Bridge.irreg_far (s := ((π.under π.first).localClassOfGlobalPart 𝒱).toLocalClassWithCharts) (inv _) j).symm,
      len_congr (@asIso _ _ _ _ _ (Lift.Wider.Bridge.isIso_cross (s := ((π.under π.first).localClassOfGlobalPart 𝒱).toLocalClassWithCharts) (inv _) j))⟩
  obtain ⟨close, more⟩ := π.len_le w pos m0 small (π.sums.weighs w (Z := Z.comap (widen π.y)) (x := (π.ρ'.weight π.T · * m)) far.1 has low.some fun j m =>
    ⟨(rows j).1.trans_le (reg j m), by simpa only [(rows j).2, Ray.weight, mul_assoc] using (q.len j (Ico_subset_Icc_self m)).trans le⟩) (π.weight_le far)
  refine ⟨close, fun i => ⟨Y, ⟨Lift.Worlds.nearOf (near i) (𝟙 _) (by rwa [isoError_of_isIso, add_zero])⟩, has i, ?_⟩⟩
  have eq : size (π.far i).D.h Y = size (π.near i).D.h Y := Lift.Wider.Bridge.size_far (s := ((π.under i).localClassOfGlobalPart 𝒱).toLocalClassWithCharts) (inv i)
  have size : size (π.far i).D.h Y ≤ _ := size_le_len (S := Lift.Wider.more (π.far i).D (π.under i).sub.2 (π.under i).small) (Z := Z.spaces) (near i)
  have ε0 := π.nonneg; have z := (mul_nonneg ε0 m0).trans small; have := (π.under i).tiny.1; have := one_le_pencilLiftConstant (K := κ) (r := d') (L := L) a
  grw [← eq, size, short, π.small.2.1, mul_left_comm, add_assoc, mul_add ε, small, π.small.2.2.2, price]
  linarith only [show 0 ≤ pencilLiftConstant κ d' L a * (8 * C + 3) * e by positivity, show 0 ≤ huge d' ^ 2 * C * e by positivity]

end Pairing
end FormsAsCovers.Summit.Far.Line
