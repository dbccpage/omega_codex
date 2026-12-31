import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.IteratedAveraging.FirstCorners
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.CornerModule

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal LatticeTranslates
open Subquotient₃ (ScaledKernel Ahead)
open Second (native)
open Wide (worse)
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _
local notation "𝐩" => Tests.Space.polar

variable {P I I' J : Type} [Divisors P] {d k n o N K K' R : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {B : Diagonal.Base X} {l : Filter I} {l' : Filter I'}
  {S : Diagonal.Scales J B H.1 l} {Q : LatticeQuotientFamily (S.forwardShiftedScales o)} {δ θ t t' : ℝ} {m η e w y z size : ℝ≥0} {wide wide' : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β β' : Set (X.self.Fn →ₒ X.self.Fn)}
  {F₀ F₁ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {κ' : Diagonal.Kernel B wide' β' F₁} {f : ScaledKernel κ t} {f' : ScaledKernel κ' t'} {φ : I' → I} (lim : Tendsto φ l' l)

variable (S) in
abbrev along : Diagonal.Scales J B H.1 l' := ⟨(S.E <| φ ·), (S.h <| φ ·), (S.eq <| φ ·), S.deep.comp lim, (S.up <| φ ·), (S.T <| φ ·), (S.plain <| φ ·), (S.g <| φ ·)⟩

variable (F : ∀ i, First (φ i) Q f) (s : ℕ) (x : I' → ℝ)

abbrev again : LatticeQuotientFamily (along S lim) := ⟨fun i => (Second.exists_limit (native f (Q.L (φ i)).host)).choose, fun i => (F i).part s true, fun i => (F i).part s false, x⟩

instance (i) : Boxes.Faithful ((again lim F s x).L i) := .of (Second.exists_limit _).choose_spec.2.1
instance (i) : Second.LosProperty ((again lim F s x).L i) := (Second.exists_limit _).choose_spec.1

variable {F s x}

theorem iterated_family_estimates (h : ∀ i, (F i).IsVeryRegularQuotient (S.T (φ i)) k N δ m η size (x i)) : (again lim F (d + 2 + k) x).AreVeryRegular k N δ m η size :=
  ⟨(h · |>.1), fun i D => let ⟨_, tame, _⟩ := (h i).1.tame; (Second.exists_limit _).choose_spec.2.1 _ (tame.full D) (tame.finite D), fun j i => by cases j <;> exact (h i).2 _⟩

variable {lim} {i : I'} {c : Numbers P} {U D D' E : P → ℝ} {γ a b : Deg (S.h (φ i))} {Y Z V : ℕ → (native f (Q.L (φ i)).host).Sub}

local notation "𝐐" => again lim F s x
local notation "𝐒" => Diagonal.Scales.forwardShiftedScales S o

theorem window_of (nonneg : ∀ E ∈ B.cone, 0 ≤ E) (up : 0 ≤ H.1) (mem : γ ∈ based K S (φ i)) : γ ∈ window (along S lim) K i := by
  simpa [behind] using! behind_mem nonneg up mem 0

variable (nonneg : ∀ E ∈ B.cone, 0 ≤ E) (up : 0 ≤ H.1) (stand : (again lim F s x).Stand c U K m e i) (allow : c.Allow X (eighth H) (S.h (φ i)) y) (top : b ∈ based K S (φ i))
include nonneg up stand allow top

theorem secondCover_estimate : (F i).IsRegularTwist s (K + c.N + 1) c m e b :=
  have mem := window_of (lim := lim) nonneg up top
  ⟨fun j => by cases j; exacts [(stand false mem.1 mem.2).1, (stand true mem.1 mem.2).1], fun n l => ahead_more (S := 𝐒) mem.1 n.cast_nonneg
    (allow.small.trans' (mul_nonneg (by positivity) allow.pos.le)) (by
      have := (Nat.cast_le (α := ℝ)).2 ((le_add_right l).trans allow.far); push_cast; linarith only [this, allow.one, n.cast_nonneg (α := ℝ)])⟩

omit nonneg up stand allow top in
variable (lim F s x i c U θ γ b) in
abbrev cornerTop : ((𝐐).L i).host.Sub := (𝐐).W U true i b ⊔ ((𝐐).L i).hull ((F i).rung θ s (Q.Γ (φ i) ((F i).foot θ s γ))) (b.1 - γ.1 + (c.δ / 2) • (S.h (φ i)).1)

variable (ladders : (F i).AreHullFiltrations θ s (K + c.N + 1) c m e w γ n Y Z V) (error : (2 ^ (d + 2) + 3) * e ≤ c.η) (small : w ≤ e)
include ladders error small

omit nonneg up stand top ladders in
theorem thrice_le : e + (w + e) ≤ y ∧ e ≤ c.η := ⟨by
  grw [small, ← allow.error, ← le_add_self (a := (1 : ℝ≥0)), ← error, ← le_add_self (a := (3 : ℝ≥0))]; exact le_of_eq (by ring), (le_mul_of_one_le_left' (le_add_left (by simp))).trans error⟩

theorem isTop_dom_along : c.IsTop ((𝐐).L i) (dom (along S lim) i) m y (cornerTop θ lim F s x i c U γ b) :=
  have mem := window_of (lim := lim) nonneg up top; have k := stand true mem.1 mem.2; have le := thrice_le allow error small
  ⟨_, k.1.weaken le_rfl le.2, k.2.keeps, (k.2.under.sup (ladders.under ((𝐐).L i) allow (secondCover_estimate nonneg up stand allow top)).1).le le_rfl le.1⟩

omit allow in
theorem estimates [Boxes.Faithful (Q.L (φ i))] {p r j} {W K₁ : ((𝐐).L i).host.Sub} (g : c.Gauges f' ((𝐐).L i) (dom (along S lim) i) p y (cornerTop θ lim F s x i c U γ b)) (bound : m ≤ c.m)
    (inside : γ ∈ based K S (φ i) ∧ a ∈ based K S (φ i)) (order : γ.1 ≤ a.1 ∧ a.1 ≤ b.1) (mem : ∀ u ∈ [γ, a, b], behind (S := 𝐒) (3 * d + s) u ∈ (F i).𝒞)
    (far : c.b + 3 * d + lead d s ≤ 8 * (F i).K) (less : 30 * (F i).e ≤ e)
    (lasts : ∀ u ∈ [a - γ, b - a], ∀ v, Ahead (X.self.all.rich (S.h (φ i))) (2 * ((F i).o + (F i).K) + 3 * d) v → Double.Lasts (Q.Γ (φ i)) (Q.Z (φ i)) u v (F i).y)
    (mono : Monotone Y) (rung : r ≤ n) (narrow : E ∈ Set.Icc 0 ((c.δ / 2) • (S.h (φ i)).1)) (full : ((𝐐).L i).host.Full W) (large : ((𝐐).L i).lim (Z 0) ≤ W) (low : j ≤ c.b)
    (degree : D ∈ Set.Icc ((t' * (j + 2 * c.θ)) • (eighth H).1) ((t' * (j + c.δ / 16)) • (eighth H).1)) (loss : c.loss y ≤ z) :
    letI 𝓢 := f'.scene ((𝐐).L i).host; letI hull T := ((𝐐).L i).hull T (b.1 - γ.1 + (c.δ / 2) • (S.h (φ i)).1); letI main := ((𝐐).L i).hull (Y r) E
    K₁ ≤ hull (Z n) ⊔ hull (Y n) ⊓ hull (V n) → ∀ ⦃R T⦄, Spotted z D 𝓢 p ((𝐐).W U true i a) ((𝐐).W U false i a) R → Spotted z D 𝓢 p ((𝐐).W U true i b) ((𝐐).W U false i b) T →
    R.hi ≤ T.hi ∧ R.lo ≤ T.lo → kernel 𝓢 p ≤ R.hi → 𝓢.G (closedRow 𝓢 D' main) ⊥ ≠ ∞ ∧ 𝓢.G (closedRow 𝓢 D' K₁) ⊥ ≠ ∞ → D' ≤ D → (∀ V ∈ [main, W], 𝓢.G (𝓢.row D V) (𝓢.row D' V) ≤ z) →
      Wide.Estimates (32 * z) 𝓢 D' (kernel 𝓢 p) main W K₁ R T := fun sub => by
  obtain ⟨N, block, each⟩ := ladders.block; replace each := each ((𝐐).L i) g.toAllow; have le := (thrice_le g.toAllow error small).1
  have alike {u v : Deg (S.h (φ i))} (x : u ∈ [γ, a, b]) (y : v ∈ [γ, a, b]) (l : u.1 ≤ v.1) (o : v - u ∈ [a - γ, b - a]) : letI V (j) := corner (dom 𝐒 (φ i)) 0 ((F i).part s j)
      c.Alike e (dom 𝐒 (φ i)) (V true u) (V false u) (V true v) (V false v) := fun n k => ((F i).alike s far ⟨mem u x, mem v y⟩ l (fun n k => lasts _ o _ ((congrArg (Ahead _ _)
    (by simp only [First.first]; module)).mp (ahead_more (S := 𝐒) (x := n) (y := 3 * d) ((F i).gauges _ (mem u x)).1.1 n.cast_nonneg (by positivity)
      (by rw [(F i).numbers.2.1] at k; rify at k; push_cast; linarith only [k])))) n k).mono less
  replace sub := sub.trans (sup_le_sup_left (inf_le_inf_right _ (((𝐐).L i).hull_mono ladders.le.2)) _)
  exact LatticeQuotientFamily.estimates stand g (fun _ => inf_le_inf_left _ (Submodule.comap_mono ((F i).sub.2 _))) low degree (Second.exists_limit _).choose_spec.2.1 bound error
    ⟨window_of nonneg up inside.1, window_of nonneg up inside.2, window_of nonneg up top⟩ order.2 block (each.2 r rung E narrow) (alike (by simp) (by simp) order.1 (by simp))
    (alike (by simp) (by simp) order.2 (by simp)) full ((Gauge.anti_right _ large).trans (worse each.1 (le_self_add.trans le)))
    (((ladders.under ((𝐐).L i) g.toAllow (secondCover_estimate nonneg up stand g.toAllow top)).2.le le_rfl (le_add_self.trans le)).mono sub)
    (sup_le_sup_left (sup_le ((((𝐐).L i).hull_mono ((mono rung).trans ladders.le.2)).trans (spanned_mono (le_add_of_nonneg_of_le (sub_nonneg.2 (order.1.trans order.2)) narrow.2)))
      (sub.trans (sup_le (((𝐐).L i).hull_mono ((ladders.le.1 n).trans ladders.le.2)) inf_le_left))) _) loss

end FormsAsCovers.Summit.Far.Slow
