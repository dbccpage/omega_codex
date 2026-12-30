import Gln.GaussianModel.ArthurParameters.Trace.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Trace
open RamanujanBound Variety Chow Satake Word Cartan Set
open scoped MatrixGroups LaurentSeries
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n}
  {X X' Y Y' : Variety k} [X.Projective] [X'.Projective] [Y.Projective] [Y'.Projective]

theorem isClosed_hull {p : X.Point → Prop} {T} (c : IsClosed T) (h : ∀ x, IsMax x → (x ∈ T ↔ p x)) : IsClosed (hull p) := by
  obtain ⟨t, e⟩ := exists_finset_generic c
  convert c
  refine Subset.antisymm (fun x m => by_contra fun no => ?_) fun x m y l d => (h y d).1 ((e y).2 (((e x).1 m).imp fun _ a => ⟨a.1, a.2.trans l⟩))
  obtain ⟨y, l, d, no⟩ := Point.exists_isMax_mem c.isOpen_compl no
  exact no ((h y d).2 (m y l d))

theorem prod_G : (X.prod Y).G = (X.G × Y.G) := rfl
theorem word_G (w) : (G.B w k).G = (Fin w.length → ℤ) := rfl

abbrev OnHull (p : X.Point → Prop) := on (hull p)
abbrev Rat (p : X.Point → Prop) := rat (hull p)

theorem on_mono {p p' : X.Point → Prop} {z} (o : z ∈ OnHull p) (h : ∀ x, IsMax x → p x → p' x) : z ∈ OnHull p' := Finsupp.supported_mono (hull_mono h) o

theorem weaken {S} {p : X.Point → Prop} {z z'} (r : z ≡ z' [SMOD rat S]) (h : S ⊆ hull p) : z ≡ z' [SMOD Rat p] := r.mono (rat_mono h)

structure Mor (Y X : Variety k) where
  toFun : Y.Point → X.Point
  deg : X.G →+ Y.G
  cone : Y.Coords k → X.Coords k
  isLift : IsLift .univ toFun deg cone

namespace Mor
attribute [coe] toFun
instance : CoeFun (Mor Y X) fun _ => Y.Point → X.Point := ⟨toFun⟩

variable (f : Mor Y X) (g : Mor Y X') {y : Y.Point}

theorem lift {S} (u : IsUpperSet S) : IsLift S f f.deg f.cone :=
  ⟨f.isLift.1.mono u (subset_univ _), fun v _ => f.isLift.pt v trivial, fun s =>
    ⟨fun χ _ => (f.isLift.forms s).homog χ trivial, fun R _ _ _ _ u t h => (f.isLift.forms s).regular R u t (h.imp fun _ a => ⟨trivial, a.2⟩)⟩⟩

theorem isMap (p) : IsMap (hull p) f := (f.lift (upper_hull p)).1
@[simp] theorem isMax (c : IsMax y) : IsMax (f y) := f.isLift.1.isMax trivial c

@[simps deg cone] def of (f : Map Y X) [f.Linear] : Mor Y X := ⟨_, _, _, Chow.isLift f isUpperSet_univ⟩
@[simps] def comp (h : Mor Y' Y) : Mor Y' X := ⟨fun y => f (h y), _, fun v => f.cone (h.cone v), f.isLift.comp h.isLift (mapsTo_univ ..)⟩
@[simps deg] def pair : Mor Y (X.prod X') := ⟨_, _, _, (f.isLift.exists_pair g.isLift).choose_spec.1⟩
def fst : Mor (X.prod X') X := of (X.fst X')
def snd : Mor (X.prod X') X' := of (X.snd X')

@[simp] theorem fst_deg : (fst : Mor (X.prod X') X).deg = .inl X.G X'.G := rfl
@[simp] theorem snd_deg : (snd : Mor (X.prod X') X').deg = .inr X.G X'.G := rfl
@[simp] theorem fst_prod (x : X.Point) (y : Y.Point) : fst.toFun (x.prod y) = x := x.fst_prod y
@[simp] theorem snd_prod (x : X.Point) (y : Y.Point) : snd.toFun (x.prod y) = y := x.snd_prod y
@[simp] theorem prod_self {y : (X.prod X').Point} (c : IsMax y) : (fst.toFun y).prod (snd.toFun y) = y := Point.prod_pt c
@[simp] theorem pair_apply (c : IsMax y) : f.pair g y = (f y).prod (g y) := f.isLift.1.pair_eq g.isLift.1 trivial c
@[simp] theorem fst_cone (v) : fst.cone ((f.pair g).cone v) = f.cone v := ((f.isLift.exists_pair g.isLift).choose_spec.2 v).1
@[simp] theorem snd_cone (v) : snd.cone ((f.pair g).cone v) = g.cone v := ((f.isLift.exists_pair g.isLift).choose_spec.2 v).2
@[simp] theorem pt_cone (v) : (f.cone v).pt = f v.pt := (f.isLift.pt v trivial).symm

abbrev prod (h : Mor Y' X') : Mor (Y.prod Y') (X.prod X') := (f.comp fst).pair (h.comp snd)

theorem push_comp (h : Mor Y' Y) (z) : push (f.comp h) z = push f (push h z) := f.isLift.1.push_comp h.isLift.1 (mapsTo_univ ..) (by simp)

theorem push_congr {g : Mor Y X} (e : ∀ y, IsMax y → f y = g y) (z) : push f z = push g z := f.isLift.1.push_congr g.isLift.1 (fun y _ => e y) (by simp)

theorem degree_push (z P) : degree (push f z) P = degree z (Chow.Sym.map f.deg P) :=
  f.isLift.1.degree_push (Chow.Sym.map f.deg) (by simpa using f.isLift.pulls) (by simp) P

theorem isClosed (g : Mor Y X) : IsClosed (hull fun y => f y = g y) := by
  let d := (Map.id X).pair (.id X)
  have e : (X.fst X).comp d = .id X ∧ (X.snd X).comp d = .id X := by
    constructor <;> ext a
    exacts [mul_one a, add_zero a, one_mul a, zero_add a]
  have e (x) : fst.toFun (d.pt x) = x ∧ snd.toFun (d.pt x) = x := by
    change (X.fst X).pt _ = _ ∧ (X.snd X).pt _ = _
    simp only [← Map.pt_comp, e, Map.pt_id, and_self]
  refine isClosed_hull ((f.pair g).isLift.1.isClosed isClosed_univ d.isClosedMap.isClosed_range) fun y c => ?_
  simp only [univ_inter, mem_preimage, pair_apply f g c]
  exact ⟨fun ⟨x, h⟩ => by have := e x; simp_all, fun h => ⟨f y, by rw [← prod_self (d.isMax_pt (f.isMax c)), (e _).1, (e _).2, h]⟩⟩

end Mor

theorem meets_iff {u w : List C.Node} {i j} {y : ((G.B u k).prod (G.B w k)).Point} : Meets i j y ↔ ch i (Mor.fst.toFun y) = ch j (Mor.snd.toFun y) := .rfl

section
variable {p : Y.Point → Prop} {p' : X.Point → Prop} {f : Y.Point → X.Point} (m : IsMap (hull p) f) {z z' : Chow.Cycle Y}
include m

theorem maps (h : ∀ y, IsMax y → p y → p' (f y)) : MapsTo f (hull p) (hull p') := mapsTo_hull m fun y a c => h y c ((mem_hull c).1 a)
theorem push_on (o : z ∈ OnHull p) (h : ∀ y, IsMax y → p y → p' (f y)) : push f z ∈ OnHull p' := m.push_on (maps m h) o
theorem push_rat (r : z ≡ z' [SMOD Rat p]) (h : ∀ y, IsMax y → p y → p' (f y)) : push f z ≡ push f z' [SMOD Rat p'] := m.push_rat (maps m h) r

theorem gysin_congr {g} (n : IsMap (hull p) g) (e : ∀ y, IsMax y → p y → g y = f y) {D} (t : MapsTo f (hull p) D.dom) (o : z ∈ OnHull p) :
    gysin D g z ≡ gysin D f z [SMOD rat (hull p ∩ f ⁻¹' D.zeros)] := by
  simpa only [push_id] using m.push_gysin t (isMap_id m.upper) (mapsTo_id _) n (fun y a c => e y c ((mem_hull c).1 a)) o

theorem degree_gysin_comp (h : Mor X X') (o : z ∈ OnHull p) (g) : degree (gysin (.zero g) (h ∘ f) z) = degree (gysin (.zero (h.deg g)) f z) := by
  simpa using degree_rat (m.gysin_prod (D' := .zero g) (mapsTo_univ ..) h.isLift (mapsTo_univ ..) (fun _ : Unit => .zero (h.deg g))
    (fun _ => subset_rfl) (by simp) one_ne_zero (by simp) o)

end

namespace Localises
variable {I J : Type} [Fintype I] [Fintype J] {z z' : Chow.Cycle Y} {ev : I → Y.G →+ Frac ι} {μ μ' : I → Frac ι}

theorem linear (c : ℂ) (a : Localises z ev μ) (b : Localises z' ev μ') : Localises (c • z + z') ev fun i => c • μ i + μ' i := fun P => by
  simpa [add_mul, Finset.sum_add_distrib, Finset.smul_sum] using ((a P).smul c).add (b P)

theorem smul (c : ℂ) (a : Localises z ev μ) : Localises (c • z) ev fun i => c • μ i := fun P => by simpa [Finset.smul_sum] using (a P).smul c

theorem unique (a : Localises z ev μ) (b : Localises z' ev μ) : degree z = degree z' := LinearMap.ext fun P => (a P).unique (b P)

theorem congr (a : Localises z ev μ) {ev' : J → _} {ν} (h : ∀ F : _ → Frac ι, ∑ i, μ i * F (ev i) = ∑ j, ν j * F (ev' j)) : Localises z ev' ν :=
  fun P => h (Sym.lift · P) ▸ a P

theorem map (a : Localises z ev μ) {z' : Chow.Cycle X} {e} (h : ∀ P, degree z' P = degree z (Chow.Sym.map e P)) : Localises z' (fun i => (ev i).comp e) μ :=
  fun P => by simpa only [h, Sym.lift_map] using a (Chow.Sym.map e P)

theorem push (a : Localises z ev μ) (f : Mor Y X) : Localises (push f z) (fun i => (ev i).comp f.deg) μ := a.map (f.degree_push z)

theorem mul (a : Localises z ev μ) {g} (h : ∀ P, degree z' P = degree z (c₁ g * P)) : Localises z' ev fun i => μ i * ev i g :=
  fun P => by simpa [h, mul_assoc] using a (c₁ g * P)

theorem box (a : Localises z ev μ) {x : Chow.Cycle X} {ev' : J → _} {ν} (b : Localises x ev' ν) :
    Localises (box z x) (fun i : I × J => (ev i.1).coprod (ev' i.2)) fun i => μ i.1 * ν i.2 := fun P => by
  let p (P : Sym (Y.prod X).G) := HasValue (MvPolynomial.aeval 0) (∑ i : I × J, μ i.1 * ν i.2 * Sym.lift ((ev i.1).coprod (ev' i.2)) P) (degree (Chow.box z x) P)
  have add {P Q} (s : p P) (t : p Q) : p (P + Q) := by simpa only [p, map_add, mul_add, Finset.sum_add_distrib] using s.add t
  suffices ∀ A B, p (P * (Chow.Sym.map (Y.fst X).deg A * Chow.Sym.map (Y.snd X).deg B)) by simpa only [map_one, mul_one] using! this 1 1
  induction P using Sym.induction with intro A B
  | one =>
    simp only [p, one_mul, degree_box, map_mul, Sym.lift_map]
    convert (a A).mul (b B) using 1
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    congr! 2 with i _ j
    rw [mul_mul_mul_comm]
    erw [Sym.lift_map, Sym.lift_map]
    exact congr(_ * Sym.lift $((ev i).coprod_comp_inl (ev' j)) A * (_ * Sym.lift $((ev i).coprod_comp_inr (ev' j)) B))
  | add P Q s t => rw [add_mul]; exact add (s A B) (t A B)
  | smul c P s => simpa only [map_smul, smul_mul_assoc, mul_smul_comm] using s (c • A) B
  | mul g P s =>
    convert add (s (c₁ g.1 * A) B) (s A (c₁ g.2 * B)) using 1
    have : g = (Y.fst X).deg g.1 + (Y.snd X).deg g.2 := (Prod.fst_add_snd g).symm
    conv_lhs => rw [this, map_add]
    simp only [map_mul, Sym.map_c₁]; ring

theorem rescale (a : Localises z ev μ) {d : ℤ} (h : ∀ y ∈ z.support, y.dim = d) {c : ℂ} (ne : c ≠ 0) : Localises z (c⁻¹ • ev) (c ^ d • μ) := fun P => by
  let p (P) := HasValue (MvPolynomial.aeval 0) (∑ i, c ^ d • μ i * Sym.lift (c⁻¹ • ev i) P) (degree z P)
  suffices ∀ l : List Y.G, p (P * (l.map c₁).prod) by simpa only [List.map_nil, List.prod_nil, mul_one] using! this []
  induction P using Sym.induction with intro l
  | add P Q s t => simpa only [p, add_mul, map_add, mul_add, Finset.sum_add_distrib] using (s l).add (t l)
  | smul b P s => simpa [p, Finset.smul_sum, smul_comm b] using (s l).smul b
  | mul g P s => convert s (g :: l) using 1; simp; ring
  | one =>
    have e (i) : Sym.lift (c⁻¹ • ev i) (l.map c₁).prod = c⁻¹ ^ l.length • Sym.lift (ev i) (l.map c₁).prod := by
      induction l <;> simp [*, pow_succ, mul_smul, -inv_pow]
    simp only [p, one_mul, e, smul_mul_smul_comm, ← Finset.smul_sum]
    convert (a (l.map c₁).prod).smul (c ^ d * c⁻¹ ^ l.length)
    obtain rfl | no := eq_or_ne d l.length
    · simp [ne]
    suffices degree z (l.map c₁).prod = 0 by simp [this]
    rw [← z.sum_single, Finsupp.sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun y m => ?_
    rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, degree_single]
    simp [show l.length ≠ y.dim by have := h y m; omega]

end Localises

theorem Represents.linear {u w : List C.Node} {z z' : Chow.Cycle ((G.B u k).prod (G.B w k))} {φ ψ} (c : ℂ) (a : Represents z φ) (b : Represents z' ψ) :
    Represents (c • z + z') (c • φ + ψ) := (Localises.linear c a b).congr (by simp [add_div, smul_div_assoc])

end ArthurParameters.Trace
