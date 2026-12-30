import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.DirectImages
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.KoszulProductDefects
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.NearlyRegularModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.DeepModules

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Spare
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Transport Tests.Filtration Robustness
open GenericFibreTheory.Rational hiding pre
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness.RegularPairs (IsNearThickComplex₂ IsFirm sp spMap)
open Robustness.Covers (In Cvx)
open Summit.Model (dim)
open Summit.Model.Over (Flat IsSteady Kernels IsPlain spread)
open Products.Rough (HasLengths ex dm)
open Robustness.Link (PolarisedCircleProduct breadth)
open QuaternionForms (Rk)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {M : Y.Mod H}
  {N : Y.line.Mod H'} {q a v : Deg H'} {n : ℕ} {K W δ η θ : ℝ} {ω : ℝ → ℝ} {𝒵 : Set (P → ℝ)}

structure IsLong (q : P × ℝ → ℝ) (n : ℕ) (δ : ℝ) : Prop where
  pos : 0 < n
  small : δ ∈ Set.Icc 0 1
  le (x : P × ℝ) : q x - q (x.1, 0) ∈ Set.Icc (n * |x.2|) ((1 + δ) * (n * |x.2|))
  middle : IsConvex fun x => 2 * q x - q (x.1, 0)
  ends : IsConvex fun x => 2 * q x - n * |x.2|

theorem exists_deg {H : (convex P).Convex} {u} (p : Deg H) (c : IsConvex u) (le : IsConvex fun x => 2 * p.1 x - u x) : ∃ g : Deg H, g.1 = u ∧ In 2 p g := let ⟨t, x, y⟩ := p.2
  ⟨⟨u, 2 * t, ((IsConvex.add x y).add c).congr fun _ => by dsimp; ring, ((IsConvex.const_mul y zero_le_two).add le).congr fun _ => by dsimp; ring⟩, rfl, .of c le⟩

theorem convex_abs : IsConvex fun x : P × ℝ => |x.2| := IsConvex.congr (Divisors.sup_mem (Summit.Line.isConvex_snd 1) (Summit.Line.isConvex_snd (-1))) fun _ => by simp [abs_eq_max_neg]

theorem in_mid (T : PolarisedCircleProduct Y H H') (k : In K q a) : In K (T.mid q) (T.mid a) := ⟨Summit.Line.isConvex_middle k.1, Summit.Line.isConvex_middle k.2⟩

theorem IsLong.exists_parts (h : IsLong q.1 n δ) (c : Cvx q) : ∃ Q g : Deg H', (∀ x, Q.1 x = q.1 (x.1, 0) ∧ g.1 x = n * |x.2|) ∧ breadth Q = 0 ∧ breadth g = 2 * n ∧
    breadth q - 2 * n ∈ Set.Icc 0 (δ * (2 * n)) := by
  obtain ⟨Q, eQ, -⟩ := exists_deg q (Exact.Pulls.fst (Summit.Line.isConvex_middle c)) h.middle
  obtain ⟨g, eg, -⟩ := exists_deg q (convex_abs.const_mul n.cast_nonneg) h.ends
  have x : breadth Q = 0 := (Link.breadth_nonneg (by simp [eQ])).antisymm' (by simpa using Link.breadth_nonneg (a := -Q) (by simp [eQ]))
  have y := Link.breadth_ends (congrFun eg)
  have low := Link.breadth_nonneg (a := q - g) fun x => by simp [eg]; linarith only [(h.le x).1]
  have high := Link.breadth_nonneg (a := (1 + δ) • g - q) fun x => by simp [eg]; linarith only [(h.le x).2]
  simp only [map_sub, map_smul, y, smul_eq_mul] at low high
  exact ⟨Q, g, fun x => ⟨congrFun eQ x, congrFun eg x⟩, x, y, low, by linarith only [high]⟩

theorem IsLong.breadth_le (h : IsLong q.1 n δ) (c : Cvx q) (K0 : 0 ≤ K) (k : In K q a) : |breadth a| ≤ K * (4 * n) := by
  obtain ⟨-, -, -, -, -, -, le⟩ := h.exists_parts c
  have x := Link.breadth_convex (a := K • q + a) k.1; have y := Link.breadth_convex (a := K • q - a) k.2
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at x y
  grw [h.small.2] at le
  exact (abs_le.2 ⟨by linarith only [x], by linarith only [y]⟩).trans (mul_le_mul_of_nonneg_left (show breadth q ≤ _ by linarith only [le]) K0)

theorem defect_nonpos_of_isExactAt {p a : Deg H} (am : IsAmple (Y.all.rich H) p) (same : Summit.Model.IsExactAt am.axes M a) :
    Link.rowKoszulLength M (scalars am.axes) p a ≤ 0 := by
  change Link.kos Rk M (Y.all.cen am.axes.h <| scalars am.axes ·) p a ≤ 0
  rw [cen_scalars, Link.kos, show (Link.differential M am.axes.cen p a).ker = (Link.differential M am.axes.cen p a).range from same.linearMap_ker_eq]; simp

structure IsProduct (T : PolarisedCircleProduct Y H H') (M : Y.Mod H) (N : Y.line.Mod H') (o : ℝ) : Prop where
  plain : IsPlain N
  thick : Summit.Model.Over.AreUniformlyThick tripleUltrafilter.1 fun _ => N
  dim (a : Deg H') : dim N a = max 0 (min 1 ((breadth a + o) / T.L)) * dim M (T.mid a)
  kernels {a b : Deg H'} {r : ℝ} : Cvx b → Kernels M (T.mid a) (T.mid b) r → Kernels N a b r
  kills {a b : Deg H'} : a.1 ≤ b.1 → Summit.Model.reach M (T.mid a) (T.mid b) 1 = 0 → Summit.Model.reach N a b 1 = 0
  flaw {Q a : Deg H'} {x : Fin (d + 1) → Subring.center Y.Ring} : (∀ i, (x i).1 ∈ Y.all.sec (T.mid Q)) → (∀ x, Q.1 (x.1, 0) = Q.1 x) →
    Link.rowKoszulLength N (Link.raised <| x ·) Q a ≤ Link.rowKoszulLength M x (T.mid Q) (T.mid a)

instance (T : PolarisedCircleProduct Y H H') [HasLengths M] : HasLengths (T.long M) := fun a => ⟨T.finite_long (hasRows M _)⟩

instance (T : PolarisedCircleProduct Y H H') [HasLengths M] : HasLengths (T.times M) := fun a => ⟨(Link.Rk_turn (M := T.long M) (a := a) (U := ⊤) (V := ⊥) ⊤ ⊥).trans_ne (hasRows (T.long M) a)⟩

set_option maxHeartbeats 800000 in
theorem isProduct (T : PolarisedCircleProduct Y H H') [HasLengths M] (big : X.IsBig H) (h : Covers.IsDeep (T.mid q) W ω 𝒵 M 1) (zero : T.mid v = 0) : IsProduct T M ((T.times M).twist v) (breadth v) := by
  have tame := Link.PolarisedCircleProduct.tame_of_thick big h.plain h.thick
  have same (a) : T.mid (a + v) = T.mid a := by rw [map_add, zero, add_zero]
  have plain := T.isPlain_times h.plain tame
  refine ⟨⟨fun _ => plain.space _, fun a => ?_⟩, fun a ε z => ?_, fun a => ?_, fun {a b r} c k => ?_, fun {a b} l k => ?_, fun {Q a x} m e => ?_⟩
  · simpa only [Summit.Model.Over.IsOver, Covers.mul_twist] using! plain.isOver (a + v)
  · refine (T.thick_times big h.plain h.thick (a + v) ε z).imp fun _ => .imp_right (Eventually.mono · fun _ k θ i s m u => le_of_eq_of_le ?_ (k θ i s m u))
    rw [add_sub_right_comm, Summit.Model.Over.loss, Covers.mul_twist]; rfl
  · exact Link.dim_turn.trans ((T.dim_long (a := a + v) (h.plain.isOver _) (tame _)).trans (by rw [same, ← map_add]; rfl))
  · exact kernels_twist (Link.kernels_turn.2 (T.kernels_long (hasRows M _) c (by rwa [same])))
  · have := h.plain.space
    rw [← same a, ← same b] at k
    have one : 1 ∈ Y.line.all.sec ↑(b + v - (a + v)) := Y.line.all.one (by rw [add_sub_add_right_eq_sub]; exact sub_nonneg.2 l)
    rw [reach_twist, Link.reach_turn, Summit.Model.reach, show (T.long M).act _ _ (Y.line.all.of (b + v - (a + v)) 1) = 0 from ModuleCat.hom_ext (LinearMap.ext fun w =>
      T.incl_injective ((T.incl_mul one (Y.all.one fun p => by simpa using l (p, 0)) (by simp only [map_one]) w).trans congr($(Summit.Model.eq_zero_of_reach k) _)))]
    simp
  refine le_of_eq_of_le ?_ (Link.kos_turn.trans ((T.koszulDefect_raised_le (a := a + v) m e fun _ => tame _).trans_eq (by rw [same])))
  exact (kos_eq_fault fun _ => of_mem ..).trans ((congrArg _ (Products.Rough.submoduleKoszulLength_twist (M := T.times M) (Z := ⊤))).trans (kos_eq_fault (M := T.times M) fun _ => of_mem ..).symm)

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_product (K : ℕ) : ∃ Λ ≥ 4 * K + 2, ∃ C > (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} (T : PolarisedCircleProduct Y H H') {M : Y.Mod H} {q n δ W ω 𝒵 s}
    (am : IsAmple (Y.line.all.rich H') q) (old : IsAmple (Y.all.rich H) (T.mid q)), X.IsBig H → IsLong q.1 n δ → (T.L : ℝ) = 2 * n * Λ → Covers.IsDeep (T.mid q) W ω 𝒵 M 1 → 0 ≤ s →
      (∀ a, In Λ (T.mid q) a → dim M a ≤ s ∧ Link.rowKoszulLength M (scalars old.axes) (T.mid q) a ≤ 0) →
        ∃ (N : Y.line.Mod H') (_ : HasLengths N), IsProduct T M N (K * (4 * n)) ∧ ∀ a, In K q a → fault N am.axes.cen q a ≤ C * (δ * s) := by
  obtain ⟨m, kos⟩ := Link.exists_kos_of_breadth (d + 1) (d + 1 + 1) (d + 1 + 1)
  refine ⟨4 * K + 2 + 2 * m, le_self_add, 2 ^ m, by positivity, fun {P _ X Y H H'} T M q n δ W ω 𝒵 s am old big long eL h s0 good => ?_⟩
  have : HasLengths M := fun a => ⟨h.finite a⟩
  obtain ⟨Q, g, eq, bQ, bg, low, high⟩ := long.exists_parts am.nef
  have mQ : T.mid Q = T.mid q := Subtype.ext (funext fun _ => (eq _).1)
  have mg : T.mid g = 0 := Subtype.ext (funext fun _ => by simp [eq])
  obtain ⟨e, sum⟩ : ∃ e, Q + g + e = q := ⟨_, add_sub_cancel ..⟩
  have me : T.mid e = 0 := by simpa only [map_add, mQ, mg, add_zero, add_eq_left] using congrArg T.mid sum
  have be : breadth e = breadth q - 2 * n := by rw [← sum, map_add, map_add, bQ, bg]; ring
  have δ0 := long.small.1; have n0 : (0 : ℝ) < n := mod_cast long.pos; have K0 := K.cast_nonneg (α := ℝ); have m0 := m.cast_nonneg (α := ℝ)
  have bv : breadth ((2 * K : ℝ) • g) = K * (4 * n) := by rw [map_smul, bg, smul_eq_mul]; ring
  refine ⟨_, inferInstance, bv ▸ isProduct T big h (by rw [map_smul, mg, smul_zero]), fun a k => (Products.Rough.submoduleKoszulLength_twist (M := T.times M) (Z := ⊤)).trans_le ?_⟩
  have ba := abs_le.1 (long.breadth_le am.nef K0 k)
  have key := kos T (M := M) (a := a + (2 * K : ℝ) • g) (Q := Q) (g := g) (e := e) (t := n) (η := δ * s) (y := scalars old.axes) (x := 1) (z := am.axes.cen)
    (fun c => ⟨h.plain.isOver c, Link.PolarisedCircleProduct.tame_of_thick big h.plain h.thick c⟩) ⟨by rw [map_add, bv]; linarith only [ba], bQ.ge, by rw [bg]; positivity, low.trans be.ge⟩ n.cast_nonneg
    (fun x => ⟨by simp [eq], by simp [eq], by rw [eq_sub_of_add_eq' sum]; simp [eq]; linarith only [(long.le x).1]⟩) (fun i => by rw [mQ]; exact value_mem (old.axes.mem i))
    (Y.all.one (congrArg Subtype.val me).ge) (sum.symm ▸ am.axes.mem) (fun z k => mem_span (A := Y.line.all.rich H') (𝔸' := am.axes) am.nef
      (by rw [am.axes_h, sum, sub_self]; exact zero_mem _) (SetLike.pow_mem_graded (d + 1 + 1) k)) fun i x j y l z => by
    rify at x y z; push_cast at eL
    obtain ⟨few, flaw⟩ := good (T.mid a + i • T.mid q) (((in_mid T k).add (in_of (x := i) old.nef (Nat.abs_cast i).le)).mono old.nef (by push_cast; linarith))
    have mid : T.mid (a + (2 * K : ℝ) • g + i • Q + j • g + l • e) = T.mid a + i • T.mid q := by simp only [map_add, map_smul, map_nsmul, mQ, mg, me, smul_zero, add_zero]
    change _ ∧ breadth _ + _ ≤ _ ∧ _ + |breadth e| / _ * _ ≤ _
    rw [T.mid.map_add _ e, me, add_zero, mid, mQ]
    refine ⟨flaw.trans bot_le, ?_, ?_⟩
    · simp only [map_add, map_nsmul, bv, bQ, bg, be, nsmul_eq_mul, Rat.cast_natCast]
      grw [y, z, high, long.small.2, ba.2, eL]; exact le_of_eq (by ring)
    rw [Summit.Model.Over.loss, Summit.Model.Over.mul, sub_self, OneMemClass.coe_one, of_one, M.act_one, be, abs_of_nonneg low]
    refine add_le_of_nonpos_of_le (by simp) (mul_le_mul ((div_le_iff₀ (by positivity)).2 (high.trans ?_)) few ENNReal.toReal_nonneg δ0)
    exact mul_le_mul_of_nonneg_left (eL ▸ le_mul_of_one_le_right (by positivity) (by linarith)) δ0
  rwa [sum, kos_eq_fault (e := q) am.axes.mem, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key

namespace IsProduct
variable {T : PolarisedCircleProduct Y H H'} {o : ℝ} (h : IsProduct T M N o)
include h

theorem dim_le (a) : Summit.Model.dim N a ≤ Summit.Model.dim M (T.mid a) := (h.dim a).trans_le (mul_le_of_le_one_left ENNReal.toReal_nonneg (by simp))

theorem dim_sub (a v) : |Summit.Model.dim N (a + v) - Summit.Model.dim N a| ≤
    |Summit.Model.dim M (T.mid a + T.mid v) - Summit.Model.dim M (T.mid a)| + |breadth v| / T.L * Summit.Model.dim M (T.mid a) := by
  have key (x y m k : ℝ) (pos : 0 ≤ m) : |max 0 (min 1 (x + y)) * k - max 0 (min 1 x) * m| ≤ |k - m| + |y| * m := by
    grw [abs_sub_le _ (max 0 (min 1 (x + y)) * m), ← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg pos, show |max 0 (min 1 (x + y))| ≤ 1 by clear * -; grind,
      show |max 0 (min 1 (x + y)) - max 0 (min 1 x)| ≤ |y| by clear * -; grind, one_mul]
  rw [h.dim, h.dim, map_add, map_add, add_right_comm, add_div _ (breadth v)]
  exact (key _ _ _ _ ENNReal.toReal_nonneg).trans_eq (by rw [abs_div, Nat.abs_cast]; rfl)

end IsProduct
end FormsAsCovers.Summit.Far.Spare
