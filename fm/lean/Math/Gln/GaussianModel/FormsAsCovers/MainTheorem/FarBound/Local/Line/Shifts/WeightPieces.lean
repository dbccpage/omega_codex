import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.TestValue

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound Transport GenericFibreTheory.Rational Tests.Filtration Set
open Grand.Limit (Divisors IsConvex)
open Summit.Model.Over (wideSec_mono)

variable {P ι R : Type} [Divisors P] [Fintype ι] [DecidableEq ι] [Ring R] [BigLength R] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  (W : WideMod Y H R) {Z : Shifts Y.C (ι → ℚ)} {a b c : Deg H} {x y : Y.flat.Fn} {s : X.self.Ring} {A B : (ι → ℚ) → Subring.center Y.Fn}

def by' (a b : Deg H) (x : Y.flat.Fn) : W.obj a ⟶ W.obj b := W.act a b (Y.wide.of (b - a) x)

@[reassoc] theorem by_by (m : x ∈ Y.wideSec ↑(b - a)) (n : y ∈ Y.wideSec ↑(c - b)) : by' W a b x ≫ by' W b c y = by' W a c (y * x) := act_of W m n

@[simp] theorem by_one : by' W a a 1 = 𝟙 _ := by rw [by', sub_self, of_one, W.act_one]

theorem by_sum {J : Type} [Fintype J] {x : J → Y.flat.Fn} (m : ∀ j, x j ∈ Y.wideSec ↑(b - a)) : by' W a b (∑ j, x j) = ∑ j, by' W a b (x j) :=
  (congrArg _ (of_sum (F := Y.wide) fun j _ => m j)).trans (map_sum ..)

variable (Z) in
theorem indicator_const (E : Set (ι → ℚ)) : weights Z (E.indicator 1) ∈ range (Grand.Variety.emb Y.flat.C Y.flat.Fn) := compLeft_indicator_one (Y := Y) E ▸ weights_compLeft_mem_range Z _

variable (Z) in
theorem indicator_mem (E : Set (ι → ℚ)) (a : Deg H) : weights Z (E.indicator 1) ∈ Y.wideSec ↑(a - a) := by
  obtain ⟨c, e⟩ := indicator_const Z E
  rw [sub_self, ← e]; exact const_mem_wide c

variable (Z H) in
structure Piece where
  ring : X.self.Ring →+* Y.flat.Fn
  deg : Deg H → Deg H
  set : Deg H → Set (ι → ℚ)
  mem {a b : Deg H} {s} : s ∈ X.self.all.sec ↑(b - a) → ring s ∈ Y.wideSec ↑(deg b - deg a)
  keeps {a b : Deg H} {s} : s ∈ X.self.all.sec ↑(b - a) →
    weights Z ((set b).indicator 1) * ring s * weights Z ((set a).indicator 1) = ring s * weights Z ((set a).indicator 1)

namespace Piece
variable (p q : Piece H Z)

abbrev whole : GrMod (X.self.all.deg H) (Spaces R) := .mk' (W.obj <| p.deg ·) (fun _ _ x _ => by' W _ _ (p.ring (X.self.all.value x)))
  (fun _ _ _ _ m n => by rw [map_add, map_add]; exact (congrArg _ (of_add (F := Y.wide) (p.mem (value_mem m)) (p.mem (value_mem n)))).trans (map_add ..))
  (fun _ _ => by rw [map_one, map_one, by_one]) fun _ _ _ _ _ m n _ => by rw [map_mul, map_mul, by_by W (p.mem (value_mem m)) (p.mem (value_mem n))]

def corner : Corner (p.whole W) := ⟨fun a => by' W _ _ (weights Z ((p.set a).indicator 1)), fun m => by
  have k := p.mem (value_mem m)
  rw [GrMod.mk'_act m, by_by W k (indicator_mem ..), by_by W (indicator_mem ..) k, by_by W (indicator_mem ..) (Y.wide.mul_mem_sub k (indicator_mem ..)), p.keeps (value_mem m)]⟩

def mod : GrMod (X.self.all.deg H) (Spaces R) := (p.corner W).mod

def incl (a) : (p.mod W).obj a ⟶ W.obj (p.deg a) := (p.corner W).incl.app a

def proj (a) : W.obj (p.deg a) ⟶ (p.mod W).obj a := (p.corner W).proj a

instance : Mono (p.incl W a) := inferInstanceAs (Mono ((p.corner W).incl.app a))

instance : Epi (p.proj W a) := inferInstanceAs (Epi ((p.corner W).proj a))

@[reassoc (attr := simp)] theorem incl_proj : p.incl W a ≫ p.proj W a = 𝟙 _ := (p.corner W).incl_proj a

@[reassoc] theorem proj_incl : p.proj W a ≫ p.incl W a = by' W _ _ (weights Z ((p.set a).indicator 1)) := (p.corner W).proj_incl a

@[reassoc] theorem act_incl (m : s ∈ X.self.all.sec ↑(b - a)) : (p.mod W).act a b (X.self.all.of (b - a) s) ≫ p.incl W b = p.incl W a ≫ by' W _ _ (p.ring s) :=
  ((p.corner W).incl.comm ..).trans (by rw [GrMod.mk'_act (of_mem ..), value_of m]; rfl)

theorem len_mod : len ((p.mod W).obj a) = ‖weights Z ((p.set a).indicator 1)‖ * len (W.obj (p.deg a)) := by
  obtain ⟨c, e⟩ := indicator_const Z (p.set a)
  rw [← rank_of_mono (p.incl W a), ← rank_epi_comp (p.proj W a), proj_incl, ← e, by', sub_self]
  simpa [rank_id] using rank_const (𝟙 W) (p.deg a) c

variable {p q}

theorem incl_eq (m : x ∈ Y.wideSec ↑(c - p.deg a)) (n : y ∈ Y.wideSec ↑(c - p.deg a)) (e : x * weights Z ((p.set a).indicator 1) = y * weights Z ((p.set a).indicator 1)) :
    p.incl W a ≫ by' W _ c x = p.incl W a ≫ by' W _ c y := by
  rw [← cancel_epi (p.proj W a), proj_incl_assoc, proj_incl_assoc, by_by W (indicator_mem ..) m, by_by W (indicator_mem ..) n, e]

theorem incl_congr (m : weights Z A ∈ Y.wideSec ↑(c - p.deg a)) (n : weights Z B ∈ Y.wideSec ↑(c - p.deg a)) (e : ∀ v ∈ p.set a, A v = B v) :
    p.incl W a ≫ by' W _ c (weights Z A) = p.incl W a ≫ by' W _ c (weights Z B) :=
  incl_eq W m n (by rw [← map_mul, ← map_mul]; exact congrArg _ (funext fun v => by by_cases o : v ∈ p.set a <;> simp [o, e]))

theorem congr_proj (m : weights Z A ∈ Y.wideSec ↑(p.deg a - c)) (n : weights Z B ∈ Y.wideSec ↑(p.deg a - c)) (e : ∀ v ∈ p.set a, A v = B v) :
    by' W c _ (weights Z A) ≫ p.proj W a = by' W c _ (weights Z B) ≫ p.proj W a := by
  rw [← cancel_mono (p.incl W a), Category.assoc, Category.assoc, proj_incl, by_by W m (indicator_mem ..), by_by W n (indicator_mem ..), ← map_mul, ← map_mul]
  exact congrArg (by' W _ _ <| weights Z ·) (funext fun v => by by_cases o : v ∈ p.set a <;> simp [o, e])

variable (p q) in
def map (a : Deg H) (x : Y.flat.Fn) : (p.mod W).obj a ⟶ (q.mod W).obj a := p.incl W a ≫ by' W _ _ x ≫ q.proj W a

variable (p q) in
def Sends (a : Deg H) (x : Y.flat.Fn) : Prop :=
  x ∈ Y.wideSec ↑(q.deg a - p.deg a) ∧ weights Z ((q.set a).indicator 1) * x * weights Z ((p.set a).indicator 1) = x * weights Z ((p.set a).indicator 1)

theorem sends (m : weights Z A ∈ Y.wideSec ↑(q.deg a - p.deg a)) (sub : p.set a ⊆ q.set a) : Sends p q a (weights Z A) :=
  ⟨m, by simp only [← map_mul]; exact congrArg _ (funext fun v => by by_cases o : v ∈ p.set a; exacts [by simp [sub o], by simp [o]])⟩

@[reassoc] theorem Sends.incl (h : Sends p q a x) : map W p q a x ≫ q.incl W a = p.incl W a ≫ by' W _ _ x := by
  rw [map, Category.assoc, Category.assoc, proj_incl, by_by W h.1 (indicator_mem ..), incl_eq W (Y.wide.mul_mem_sub h.1 (indicator_mem ..)) h.1 h.2]

theorem Sends.comm (h : Sends p q a x) (k : Sends p q b y)
    (e : ∀ s ∈ X.self.all.sec ↑(b - a), y * p.ring s * weights Z ((p.set a).indicator 1) = q.ring s * x * weights Z ((p.set a).indicator 1))
    (z) (m : z ∈ X.self.all.deg H (b - a)) : (p.mod W).act a b z ≫ map W p q b y = map W p q a x ≫ (q.mod W).act a b z := by
  obtain ⟨s, n, rfl⟩ := exists_of m
  rw [← cancel_mono (q.incl W b), Category.assoc, Category.assoc, k.incl, act_incl W q n, h.incl_assoc, act_incl_assoc W p n, by_by W (p.mem n) k.1, by_by W h.1 (q.mem n)]
  exact incl_eq W (Y.wide.mul_mem_sub (p.mem n) k.1) (Y.wide.mul_mem_sub h.1 (q.mem n)) (e s n)

end Piece
end FormsAsCovers.Summit.Far.Line
