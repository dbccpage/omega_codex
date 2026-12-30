import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Weights
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.FreeModule

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Transport Filter Topology Set Tests.Filtration
open Summit.Model.Over hiding IsOver loss thin ground
open RamanujanBound (Axes)

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] [DecidableEq ι] {d d' T : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {Y : X.Over}
  {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {g : Deg H'} {s : X'.self.Ring} {D : P' → ℝ} {f : Product ι X X'}

theorem exists_wideAxes {h : Deg H} (k : IsAmple (Y.wide.rich H) h) {y} (c : Y.flat.all.IsChart h y) :
    ∃ 𝔸 : Axes (Y.wide.deg H) d, 𝔸.h = h ∧ Same (Y.wide.axes H) 𝔸 ∧ ∀ j, 𝔸.x j = Y.wide.of h (Y.flat.fn (y j)) := by
  have p := Y.isProper_flat H
  refine ⟨k.axesOf (fun i => (Y.flatMap H).alg (Y.flat.all.of h (y i))) (fun i => (Y.flatMap H).alg_mem _ _ (of_mem ..)) fun i => p.commute (mem_of_isChart c i), rfl,
    IsAmple.same (A := Y.wide.rich H) k fun j => ?_, fun j => (Y.flatMap H).alg_of (mem_of_isChart c j)⟩
  refine Model.pow_mem_trans p.commute_x ((Y.wide.axes H).central j) (p.axes.noZero j) fun i => (noZero_axesOf (Y := Y.flat) k c i).imp fun n m => ?_
  simpa only [map_pow, Ideal.map_span, ← range_comp] using! Ideal.mem_map_of_mem (Y.flatMap H).alg m

theorem exists_ground {A : P → ℝ} (cv : IsConvex A) : ∃ t : Fin (d + 1) → ℕ → ℕ → X.F, ∀ Y : X.Over, ∃ y, Y.all.IsChart A y ∧
    ∀ i, (y i).1 = fun n => .mk late fun k => Y.change.hom (t i n k) := by
  obtain ⟨s, c, -, all⟩ := exists_toric (X.exists_near cv).choose_spec
  exact ⟨fun i n k => ∑ φ ∈ s n, (X.chart n).x φ * emb _ _ (c i n φ k), fun Y => (all Y).imp fun y => .imp_right fun e i => by
    simp only [e, toric_eq, map_sum Y.change.hom, map_mul, Y.change.const]⟩

def cellOn (J : Finset ι) (T : ℕ) (c : ι × Bool → ℝ) : Set (ι → ℚ) := ⋂ i ∈ J, periodicSlab T i (-c (i, false)) (c (i, true))

omit [DecidableEq ι] in
theorem cellOn_univ (c : ι × Bool → ℝ) : cellOn .univ T c = cell T c := by ext; simp [cellOn, cell, periodicSlab]

section
variable (Z : Shifts Y.C (ι → ℚ))

variable (Y) in
def ratCastCenter : ℚ →+* Subring.center Y.Fn := (Summit.Line.rat Y.C Y.Fn).codRestrict _ fun _ => Subring.mem_center_iff.2 fun _ => (Summit.Line.commute_rat ..).symm

omit [Fintype ι] [DecidableEq ι] in
theorem compLeft_indicator_one (A : Set (ι → ℚ)) : (ratCastCenter Y).compLeft _ (A.indicator 1) = A.indicator 1 := funext fun v => by by_cases v ∈ A <;> simp [*]

theorem weights_eq (a) : weights Z a = mk₃ fun q => ∑ v, emb Y.C Y.Fn (od (Z.κ q.2.2 (.single v v 1))) * (a v.1).1 := by simp only [map_oddEmbedding]; rfl

theorem weights_compLeft_mem_range (a) : weights Z ((ratCastCenter Y).compLeft _ a) ∈ range (emb Y.flat.C Y.flat.Fn) :=
  ⟨mk₃ fun q => ∑ v, od (Z.κ q.2.2 (.single v v 1)) * algebraMap ℚ _ (a v.1), (emb_mk₃ _).trans (by simp only [weights_eq, map_sum (emb Y.C Y.Fn), map_mul]; rfl)⟩

theorem norm_cellOn (p : 0 < T) {J : Finset ι} {c : ι × Bool → ℝ} (w : ∀ i ∈ J, c (i, true) + c (i, false) ∈ Icc (0 : ℝ) T) :
    ‖weights Z ((cellOn J T c).indicator 1)‖ = ∏ i ∈ J, (c (i, true) + c (i, false)) / T :=
  ((isMean_weights Z).cell p J (by simpa only [sub_neg_eq_add])).trans (by simp)

namespace Moving
variable {Z} {χ : AddChar (ι → ℚ) (Subring.center Y.Fn)} (M : Moving f Z χ)

theorem const (a) : ∃ c, M.ψ (emb X'.k X'.F a) = emb Y.flat.K Y.flat.F c := by
  obtain ⟨a, rfl⟩ := f.const a
  rw [← f.hom.change.const, M.old, Y.flat.change.const]; exact ⟨_, (map_ev ..).symm⟩

theorem shift (w a) : weights Z a * M.ring (f.unit w) = M.ring (f.unit w) * weights Z fun v => a (w + v) := by
  rw [show M.ring (f.unit w) = _ from ringOf_mk M.ψ M.norm fun _ _ => f.x w]
  refine (map_mul mk₂ ..).symm.trans (.trans (congrArg _ (funext fun _ => show spread _ Z _ * M.ψ _ = M.ψ _ * spread _ Z _ from ?_)) (map_mul ..))
  rw [M.new, ← mul_assoc, spread_shift]; exact ((Commute.all ..).map _).right_comm _

variable [Nonempty P]

theorem keeps_cellOn (p : 0 < T) (m : s ∈ X'.self.all.sec g) (J c) :
    weights Z ((cellOn J T (c + f.slope g)).indicator 1) * M.ring s * weights Z ((cellOn J T c).indicator 1) = M.ring s * weights Z ((cellOn J T c).indicator 1) := by
  induction J using Finset.induction with
  | empty => simp [cellOn]
  | insert i J _ ih =>
    have e c : weights Z ((cellOn (insert i J) T c).indicator 1) = ind Z T i (-c (i, false)) (c (i, true)) * weights Z ((cellOn J T c).indicator 1) := by
      rw [cellOn, Finset.set_biInter_insert, inter_indicator_one, map_mul]; rfl
    have k (x) : x * (ind Z T i (-c (i, false)) (c (i, true)) * weights Z ((cellOn J T c).indicator 1)) = x * _ * ind Z T i (-c (i, false)) (c (i, true)) :=
      (congrArg _ (commute_weights ..)).trans (mul_assoc ..).symm
    rw [e, e, mul_assoc, mul_assoc, ← mul_assoc (weights Z _), k, ih, ← k, ← mul_assoc, ← mul_assoc, M.keeps p m (by simp; linarith) (by simp), mul_assoc]

@[simps ring diag] def toShift (one : χ = 1) : Shift f.lines Y where
  ring := M.ring
  diag := (weights Z).comp ((ratCastCenter Y).compLeft _)
  const := weights_compLeft_mem_range Z
  diag_mem a := let ⟨c, e⟩ := weights_compLeft_mem_range Z a; mem_of_eq_of_mem e.symm (const_mem_wide c)
  mem := by
    rintro D s (rfl | ⟨U, Q, q, le, m⟩)
    · rw [map_zero]; exact zero_mem _
    have : Follows M.ψ (f.pair · 0) := ⟨M.const, fun n => ⟨f.old n, fun p => by ext; simp [f.val], fun φ => ⟨Z.op (f.weight n · φ), by
      rw [f.scalar, f.commute, map_mul, M.old, M.new, one, show spread _ Z (fun _ => (1 : AddChar (ι → ℚ) (Subring.center Y.Fn)) _) = 1 from map_one _, mul_one]; rfl⟩⟩,
      fun n i => f.base n i ▸ forall_mem_image.2 fun a m => ⟨a, m, M.old a⟩, by simp [f.weak]⟩
    exact wideSec_mono (fun _ => le _) (this.mem M.norm q.1 (f.convex q.1) le_rfl ((Tests.Tower.mem_sec q).2 m))
  shift _ _ := M.shift ..
  norm p w := by rw [RingHom.comp_apply, compLeft_indicator_one, ← cellOn_univ, norm_cellOn Z p fun i _ => w i]
  keeps c p m := by simpa only [RingHom.comp_apply, compLeft_indicator_one, cellOn_univ] using M.keeps_cellOn p m .univ c
  axes {H h} k := by
    obtain ⟨t, all⟩ := exists_ground (X := X) (A := h.1) k.nef
    obtain ⟨⟨x, u, a⟩, y, v, b⟩ := And.intro (all (f.hom.under X'.self)) (all Y.flat)
    obtain ⟨𝔸, deg, same, e⟩ := exists_wideAxes k v
    have cen j : Y.flat.fn (y j) ∈ Subring.center _ := (Y.isProper_flat H).central (y j)
    have eq j : M.ring (x j).1 = Y.flat.fn (y j) := .trans (by rw [a]; dsimp only; rw [b, ring, ringOf_mk]; exact .trans (congrArg mk₂ (funext fun _ => M.old _)) <|
      (move_mk₂ _ fun q => Y.flat.change.hom (t j q.1 q.2)).symm) (ev_central (Y := Y.flat) ⟨_, cen j⟩)
    refine ⟨𝔸, x, deg, same, fun j => ⟨mem_of_eq_of_mem ?_ ((f.hom.same X'.self).mem_sec (mem_of_isChart u j)), eq j ▸ cen j, eq j ▸ e j⟩⟩
    rw [a]; exact funext fun n => (UltraPower.map_mk (OpHom.id X'.F) _).symm

end Moving
end

namespace Product
variable (f) (Y : X'.Over)

def power : AddChar (ι → ℚ) (Subring.center Y.Fn) :=
  ⟨fun w => ⟨ground Y (f.x w), Subring.mem_center_iff.2 fun _ => (Apart.commute (.of_fixed fun g => by rw [← map_smul, f.fixed])).symm⟩,
    Subtype.ext (by simp), fun _ _ => Subtype.ext ((congrArg _ (f.x.map_add_eq_mul ..)).trans (map_mul ..))⟩

theorem power_mem (w) : (f.power Y w).1 ∈ Y.secs (∑ i, (w i : ℝ) • f.υ i) := ⟨_, f.fixed_mem Y w, rfl⟩

def powerOn (J : Finset ι) : AddChar (ι → ℚ) (Subring.center Y.Fn) :=
  (f.power Y).compAddMonoidHom (.mk' (fun w i => if i ∈ J then w i else 0) fun _ _ => funext fun _ => by dsimp; split <;> simp)

theorem powerOn_empty : f.powerOn Y ∅ = 1 := AddChar.ext _ _ fun _ => (f.power Y).map_zero_eq_one

variable [Nonempty P]

def part (J : Finset ι) (D : P' → ℝ) : P' → ℝ := D ∘ (f.pair · 0) ∘ f.fst + ∑ i ∈ J, ∑ b, f.slope D (i, b) • pole f.υ (i, b)

theorem convex_part (J) (cv : IsConvex D) : IsConvex (f.part J D) := by
  refine Divisors.add_mem (f.hom.isPull.convex (f.convex cv)) ((Summit.convex P').Convex.sum_mem fun i _ => mem_of_eq_of_mem (funext fun p => ?_)
      (Divisors.add_mem (Divisors.smul_mem (f.lines.width i cv) (f.lines.convex_pole (i, false))) (f.convex_unit (f.slope D (i, true)) i)))
  obtain l | l := le_total (f.υ i p) 0 <;> simp [pole, l]; ring

end Product

namespace Moving
variable {Y : X'.Over} {Z : Shifts Y.C (ι → ℚ)} {J : Finset ι} (M : Moving (Y := f.hom.under Y) f Z (f.powerOn Y J))

theorem follows {π : P' → P'} (a : ∀ p, f.fst (π p) = f.fst p) (b : ∀ i p, f.υ i (π p) = if i ∈ J then f.υ i p else 0) : Follows (Y := Y) M.ψ π := by
  refine ⟨M.const, fun n => ?_, fun n i b m => ⟨b, m, ?_⟩, fun p => by 
    simp only [f.weak, a, b]; exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => by split <;> simp)⟩
  swap; · obtain ⟨b, -, rfl⟩ := f.base n i ▸ m; exact M.old b
  choose u old new using fun i => f.new n (Pi.single i 1)
  obtain ⟨g, x, y⟩ : ∃ g : X'.E n →+ X'.E n, (∀ φ, f.old n (g φ) = f.old n φ) ∧ ∀ i φ, f.weight n i (g φ) = if i ∈ J then f.weight n i φ else 0 :=
    ⟨AddMonoidHom.id _ - ∑ i ∈ Jᶜ, AddMonoidHom.mk' (fun φ => f.weight n i φ • u i) (by simp [add_smul]),
      by simp [map_rat_smul, old], fun i _ => by split <;> simp [map_rat_smul, Pi.single_apply, *]⟩
  refine ⟨g, fun p => by ext; simp [f.val, a, b, x, y, apply_ite], fun φ => ⟨Z.op (f.weight n · φ), ?_⟩⟩
  have e : ev (Y.flat.change.hom (f.x (f.weight n · (g φ)))) = spread Y.Fn Z fun _ => f.powerOn Y J (f.weight n · φ) := by
    simp only [y, spread_const]; exact (map_ev (UltraPower.diag late) _).symm.trans (congrArg _ (ev_central (f.powerOn Y J (f.weight n · φ))))
  rw [f.scalar, f.scalar, f.commute, f.commute, map_mul M.ψ, map_mul Y.flat.change.hom, map_mul ev, e, x, mul_assoc, M.old, M.new]
  exact congrArg _ (spread_shift Z _ fun _ => f.powerOn Y J (f.weight n · φ)).symm

theorem mem_part [Nonempty P] (m : s ∈ X'.self.all.sec g) : M.ring s ∈ Y.wideSec (f.part J g) := by
  obtain rfl | ⟨U, Q, q, le, m⟩ := m
  · rw [map_zero]; exact zero_mem _
  refine wideSec_mono (a := f.part J U) (add_le_add (fun _ => le _) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ =>
      smul_le_smul_of_nonneg_right (f.slope_le q.1 le _) le_sup_right))
    ((M.follows (π := fun p => f.pair (f.fst p) fun i => if i ∈ J then f.υ i p else 0) (by simp) (by simp)).mem M.norm q.1 (f.convex_part J q.1)
      (fun p => ?_) ((Tests.Tower.mem_sec q).2 m))
  simpa [Product.part, Fintype.sum_prod_type, Finset.sum_add_distrib] using f.le_slope q.1 (p := f.pair (f.fst p) 0) (q := f.pair (f.fst p) fun i => if i ∈ J then f.υ i p else 0)
      (c := fun e => if e.1 ∈ J then pole f.υ e p else 0) (fun _ => by split; exacts [le_sup_right, le_rfl]) (by simp) fun i => by by_cases i ∈ J <;> simp [pole, *]

theorem mem_all (M : Moving (Y := f.hom.under Y) f Z (f.powerOn Y .univ)) (m : s ∈ X'.self.all.sec D) : M.ring s ∈ Y.wideSec D := by
  obtain rfl | ⟨U, Q, q, le, m⟩ := m
  · rw [map_zero]; exact zero_mem _
  exact wideSec_mono le ((M.follows (π := id) (by simp) (by simp)).mem M.norm q.1 q.1 le_rfl ((Tests.Tower.mem_sec q).2 m))

end Moving
end FormsAsCovers.Summit.Far.Line
