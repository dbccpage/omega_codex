import Gln.GaussianModel.AllRanks.LefschetzLift.SheafOverModule
import Gln.GaussianModel.AllRanks.LefschetzLift.Tensor.SpacesToField

noncomputable section
namespace Grand.Lift
open GaussianFoundations.Laurent QuaternionForms Submodule RamanujanBound Chow CategoryTheory ToricAlg.Sheaf
open LinearMap (range)

variable {U K ι : Type} [AddCommGroup U] {𝒜 : ToricAlg U} [OpField K]

namespace Sections
variable {R : Type} {I : Type*} [Ring R] [BigLength R] {E : I → 𝒜.Sheaf R} {z : Chow U} {B : Val U → ℝ} (H : Sections E z B) (o a b c d : I)

def im (p : E a ⟶ E o) : Submodule H.R' (H.obj o) := range (H.map a o p)

variable {p : E a ⟶ E o} {q : E b ⟶ E o} {r : E c ⟶ E o} {s : E d ⟶ E o} {f : E o ⟶ E o}

theorem len_im (i : ∀ x ∈ (E a).sec B, lin p x = 0 → x = 0) : (moduleLength H.R' (H.im o a p)).toReal = (E a).chi z :=
  (congrArg _ (moduleLength_congr (.ofInjective _ (H.inj a o i))).symm).trans (H.len a)

theorem map_mem (v : E a ⟶ E b) (e : ∀ x, lin q (lin v x) = lin f (lin p x)) : ∀ y ∈ H.im o a p, H.map o o f y ∈ H.im o b q := by
  rintro _ ⟨x, rfl⟩; exact ⟨_, (H.map_comp (h := p ≫ f) e x).trans (H.map_comp (fun _ => rfl) x).symm⟩

theorem induces (u : E c ⟶ E a) (u' : E c ⟶ E b) (v : E a ⟶ E d) (v' : E b ⟶ E d) (i : ∀ x ∈ (E d).sec B, lin s x = 0 → x = 0)
    (e : (∀ x, lin v (lin u x) = lin v' (lin u' x) ∧ lin p (lin u x) = lin r x) ∧ (∀ x, lin s (lin v x) = lin f (lin p x)) ∧ ∀ x, lin s (lin v' x) = lin q x)
    (j : Function.Injective (lin u))
    (k : ∀ P, IsPolytope P → (∀ x ∈ (E a).sec P, ∀ y ∈ (E b).sec P, lin v x = lin v' y → ∃ w ∈ (E c).sec P, lin u w = x ∧ lin u' w = y) ∧
      ∀ w ∈ (E d).sec P, ∃ x ∈ (E a).sec P, ∃ y ∈ (E b).sec P, lin v x + lin v' y = w) :
    Induces (H.map o o f) (H.im o a p) (H.im o b q) (H.im o c r) (H.im o d s) := by
  obtain ⟨mid, onto⟩ := H.square a b c d u u' v v' (fun x => (e.1 x).1) j k
  have e₁ := H.map_comp fun x => (e.1 x).2
  have e₂ x : H.map d o s (H.map a d v x) = H.map o o f (H.map a o p x) := (H.map_comp (h := p ≫ f) e.2.1 x).trans (H.map_comp (fun _ => rfl) x).symm
  have e₃ := H.map_comp e.2.2
  refine ⟨le_antisymm ?_ (le_inf (fun _ ⟨x, h⟩ => ⟨_, (e₁ x).trans h⟩) (H.map_mem o c b u' fun x => ?_)),
    le_antisymm (sup_le (map_le_iff_le_comap.2 (H.map_mem o a d v e.2.1)) fun _ ⟨x, h⟩ => ⟨_, (e₃ x).trans h⟩) ?_⟩
  · rintro _ ⟨⟨x, rfl⟩, y, h⟩
    obtain ⟨w, rfl⟩ := mid x y (H.inj d o i (by rw [e₂, e₃, h]))
    exact ⟨w, (e₁ w).symm⟩
  · rw [← e.2.2, ← (e.1 x).1, e.2.1, (e.1 x).2]
  · rintro _ ⟨w, rfl⟩
    obtain ⟨x, y, rfl⟩ := onto w
    rw [map_add, e₂, e₃]; exact add_mem_sup ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨y, rfl⟩

theorem induces_iso {q : E a ⟶ E o} (e : ∀ x, lin f (lin p x) = lin q x) (i : ∀ x ∈ (E a).sec B, lin q x = 0 → x = 0) :
    Induces (H.map o o f) (H.im o a p) ⊥ ⊥ (H.im o a q) := by
  refine ⟨bot_unique ?_, by ext; simp [im, H.map_comp e]⟩
  rintro _ ⟨⟨x, rfl⟩, h⟩
  simp [H.inj a o i ((H.map_comp e x).symm.trans (.trans h (map_zero _).symm))]

theorem inf_im (o' : I) {u : E c ⟶ E a} {v : E a ⟶ E d} (h : Short u v) (p' : E c ⟶ E b) (p'' : E d ⟶ E o') (g : E o ⟶ E o')
    (e : (∀ x, lin p (lin u x) = lin r x ∧ lin q (lin p' x) = lin r x) ∧ ∀ x, lin p'' (lin v x) = lin g (lin p x)) (zero : ∀ x, lin g (lin q x) = 0)
    (i : ∀ x ∈ (E d).sec B, lin p'' x = 0 → x = 0) : H.im o a p ⊓ H.im o b q = H.im o c r := by
  refine le_antisymm ?_ fun _ ⟨x, k⟩ => ⟨⟨_, (H.map_comp (fun x => (e.1 x).1) x).trans k⟩, _, (H.map_comp (fun x => (e.1 x).2) x).trans k⟩
  rintro _ ⟨⟨x, rfl⟩, y, k⟩
  obtain ⟨w, rfl⟩ := H.exact c a d h x <| H.inj d o' i <| by
    rw [H.map_comp (h := p ≫ g) e.2, ← H.map_comp (f := p) (g := g) fun _ => rfl, ← k, H.map_comp (h := 0) zero]; simp
  exact ⟨w, (H.map_comp (fun x => (e.1 x).1) w).symm⟩

end Sections

variable {O : Set Site} {ρ : ι → 𝒜.A →+* K} (N : Source O ρ) (σ : 𝒜.A →+* K) (F : Finset ι) (B : Val U → ℝ)

structure Place where
  P : Val U → ℝ
  π : ι → K
  polytope : IsPolytope P
  lies (i) : Lies O (π i)
  comm (a i) : π i * ρ i a = σ a * π i
  inj : ∀ ξ ∈ N.sec (P + B), ∑ i ∈ F, π i * ξ i = 0 → ξ = 0

inductive Rule : K → Option (Place N σ F B) → Option (Place N σ F B) → Option (Place N σ F B) → Option (Place N σ F B) → Prop
  | act {D : Val U → ℝ} {x} (a b : Place N σ F B) : b.π = a.π → IsPolytope D → x ∈ 𝒜.sec D → D + a.P ≤ b.P → Rule (σ x) a b a b
  | square (a b c d : Place N σ F B) : b.π = a.π → c.π = a.π → d.π = a.π → c.P = a.P ⊓ b.P → d.P = a.P ⊔ b.P → Rule 1 a b c d
  | iso {x} (a b : Place N σ F B) : Lies O x → b.P = a.P → b.π = x • a.π → Rule x a none none b

variable {F B} {ν : Chow U} {ε : Chow U →ₗ[ℝ] ℝ} (e : ∀ P, IsPolytope P → ε (ch P) = 1) {R : Type} [Ring R] [BigLength R]

def Carrier.hom (M M' : Carrier K R) (f : M.V →ₗ[R] M'.V) (c : ∀ a v, f (M.φ (σ a) v) = M'.φ (σ a) (f v)) {X Y} (x : Stable _ X) (y : Stable _ Y)
    (l : ∀ v ∈ X, f v ∈ Y) : M.points σ e x ⟶ M'.points σ e y := ⟨f, c, fun _ _ => l⟩

def Carrier.incl (M : Carrier K R) {X Y} (x : Stable _ X) (y : Stable _ Y) (l : X ≤ Y) : M.points σ e x ⟶ M.points σ e y := ⟨.id, fun _ _ => rfl, fun _ _ => l⟩

structure Has (𝒮 : Set (𝒜.Sheaf R)) (M : Carrier K R) : Prop where
  sheaf {P} (p : IsPolytope P) : N.sheaf M p ∈ 𝒮
  points {X} (x : Stable _ X) : M.points σ e x ∈ 𝒮

variable {N σ}

def Place.row (t : Place N σ F B) (M : Carrier K R) : N.sheaf M t.polytope ⟶ M.points σ e .top :=
  ⟨rowOn M.φ F t.π, fun a => rowOn_act _ (t.comm a), fun _ _ _ _ => trivial⟩

theorem rowOn_compLeft (M M' : Carrier K R) (f : M.V →ₗ[R] M'.V) (h : ∀ x v, f (M.φ x v) = M'.φ x (f v)) (π : ι → K) (v) :
    rowOn M'.φ F π (f.compLeft ι v) = f (rowOn M.φ F π v) := by simp [h]

namespace Has
variable {e} {𝒮 : Set (𝒜.Sheaf R)} {M : Carrier K R} (h : Has N σ e 𝒮 M) (H : Sections (Subtype.val : 𝒮 → _) ν B) {X Y : Submodule R M.V}
  (f : Subring.centralizer (M.φ '' .range σ))

abbrev pt (x : Stable (M.φ '' .range σ) X) : 𝒮 := ⟨_, h.points x⟩

abbrev sh {P : Val U → ℝ} (p : IsPolytope P) : 𝒮 := ⟨_, h.sheaf p⟩

theorem comm (a v) : f.1 (M.φ (σ a) v) = M.φ (σ a) (f.1 v) := congr($(f.2 _ ⟨_, ⟨a, rfl⟩, rfl⟩) v).symm

variable (e) in
def top : M.points σ e .top ⟶ M.points σ e .top := M.hom σ e M f.1 (comm f) _ _ fun _ _ => trivial

def sub (x : Stable (M.φ '' .range σ) X) : Submodule H.R' (H.obj (h.pt .top)) := H.im _ (h.pt x) (M.incl σ e x .top le_top)

def op : Subring.centralizer (M.φ '' .range σ) →+* Module.End H.R' (H.obj (h.pt .top)) :=
  .mk' ⟨⟨fun f => H.map (h.pt .top) (h.pt .top) (top e f), LinearMap.ext (H.map_id _)⟩, fun f g => LinearMap.ext fun x =>
    (H.map_comp (i := h.pt .top) (j := h.pt .top) (k := h.pt .top) (f := top e g) (g := top e f) (fun _ => rfl) x).symm⟩
    fun f g => map_add (H.map (h.pt .top) (h.pt .top)) (top e f) (top e g)

def Z (t : Place N σ F B) : Submodule H.R' (H.obj (h.pt .top)) := H.im _ (h.sh t.polytope) (t.row e M)

theorem exact (x : Stable _ X) (y : Stable _ Y) :
    Induces (h.op H f) (h.sub H x) (h.sub H y) (h.sub H (x.inf (y.comap f.2))) (h.sub H ((x.map f.2).sup y)) := by
  have a := x.inf (y.comap f.2)
  have b := (x.map f.2).sup y
  refine H.induces (h.pt .top) (h.pt x) (h.pt y) (h.pt a) (h.pt b) (f := top e f) (M.incl σ e a x inf_le_left) (M.hom σ e M f.1 (comm f) a y fun _ m => m.2)
    (M.hom σ e M f.1 (comm f) x b fun v m => mem_sup_left ⟨v, m, rfl⟩) (M.incl σ e y b le_sup_right) (fun _ _ => id) ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩
    (fun _ _ => id) fun _ _ => ⟨fun v m w n (e : f.1 v = w) => ⟨v, ⟨m, mem_comap.2 (e ▸ n)⟩, rfl, e⟩, fun w m => ?_⟩
  obtain ⟨_, ⟨u, p, rfl⟩, v, q, e⟩ := mem_sup.1 m
  exact ⟨u, p, v, q, e⟩

theorem free (box : IsPolytope B) (t : Place N σ F B) {M' M'' : Carrier K R} (h' : Has N σ e 𝒮 M') (h'' : Has N σ e 𝒮 M'') {i : M'.V →ₗ[R] M.V} {g ci cg}
    (short : Short (N.hom M' M t.polytope i ci) (N.hom M M'' t.polytope g cg)) (inj : Function.Injective i) (zero : ∀ v, g (i v) = 0)
    (x : Stable _ X) (r : range i = X) : (moduleLength H.R' ↥(h.Z H t ⊓ h.sub H x)).toReal = (moduleLength R M'.V).toReal * N.chi (ch t.P * ν) := by
  let q := M'.hom σ e M i (fun _ => ci _) .top .top fun _ _ => trivial
  let v := M'.hom σ e M i (fun _ => ci _) .top x fun v _ => r.le ⟨v, rfl⟩
  have a := H.inf_im (h.pt .top) (h.sh t.polytope) (h'.pt .top) (h'.sh t.polytope) (h''.sh t.polytope) (p := t.row e M) (q := q) (r := t.row e M' ≫ q)
    (h''.pt .top) short (t.row e M') (t.row e M'') (M.hom σ e M'' g (fun _ => cg _) .top .top fun _ _ => trivial)
    ⟨fun v => ⟨rowOn_compLeft M' M i ci t.π v, rfl⟩, rowOn_compLeft M M'' g cg t.π⟩ zero (N.rowOn_inj (t.polytope.add box) t.inj)
  have b := (H.induces (h.pt .top) (h'.pt .top) (h'.pt .top) (h'.pt .top) (h.pt x) (f := 𝟙 _) (p := q) (q := q) (r := q) (s := M.incl σ e x .top le_top)
    (𝟙 _) (𝟙 _) v v (fun _ _ => id) ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩ (fun _ _ => id) fun _ _ =>
      ⟨fun v _ _ _ e => ⟨v, trivial, rfl, inj e⟩, fun w m => (r.ge m).elim fun u e => ⟨u, trivial, 0, trivial, show i u + i 0 = w by simpa⟩⟩).2
  rw [show H.map (h.pt .top) (h.pt .top) (𝟙 _) = .id from LinearMap.ext (H.map_id _), Submodule.map_id, sup_idem] at b
  rw [Z, sub, ← b, a]
  exact H.len_im _ _ fun v m z => N.rowOn_inj (t.polytope.add box) t.inj v m (inj (z.trans i.map_zero.symm))

theorem stable (t : Place N σ F B) (c : ∀ x, Commute (M.φ x) f.1) : ∀ v ∈ h.Z H t, h.op H f v ∈ h.Z H t :=
  have k x v : f.1 (M.φ x v) = M.φ x (f.1 v) := congr($(c x) v).symm
  H.map_mem (h.pt .top) (h.sh t.polytope) (h.sh t.polytope) (f := top e f) (N.hom M M t.polytope f.1 k) (rowOn_compLeft M M f.1 k t.π)

theorem rule (box : IsPolytope B) (ψ : K →+* Module.End R M.V) (same : ∀ x, Lies O x → ψ x = M.φ x) (cross : ∀ i a b, Commute (ψ (ρ i a)) (M.φ (ρ i b)))
    {y a b c d} (r : Rule N σ F B y a b c d) (k : f.1 = ψ y) :
    Induces (h.op H f) (a.elim ⊥ (h.Z H)) (b.elim ⊥ (h.Z H)) (c.elim ⊥ (h.Z H)) (d.elim ⊥ (h.Z H)) := by
  obtain @⟨D, x, a, b, π, d, m, l⟩ | ⟨a, b, c, d, π₁, π₂, π₃, p₁, p₂⟩ | ⟨a, b, x, p, π⟩ := r
  · have := H.map_mem (h.pt .top) (h.sh a.polytope) (h.sh b.polytope) (p := a.row e M) (q := b.row e M) (f := top e f) ⟨diagAct ψ ρ x,
      fun r (v : ι → M.V) => funext fun i => congr($(cross i x r) (v i)), fun Q q v n =>
        N.moduleProduct_sec_mono (φ := M.φ) (d.add (a.polytope.add q)) (b.polytope.add q) (by rw [← add_assoc]; gcongr) <|
          (N.moduleProduct_congr same (d.add (a.polytope.add q))).le (N.diagAct_mem_moduleProduct_sec d (a.polytope.add q) m ((N.moduleProduct_congr same (a.polytope.add q)).ge n))⟩
      fun v : ι → M.V => show rowOn M.φ F b.π (diagAct ψ ρ x v) = f.1 (rowOn M.φ F a.π v) by
        simpa only [π, k, rowOn, same _ (a.lies _)] using rowOn_act ψ (F := F) (a.comm x) v
    exact ⟨inf_eq_left.2 this, sup_eq_right.2 (map_le_iff_le_comap.2 this)⟩
  · obtain ⟨Q, _, q, _⟩ := b
    obtain ⟨_, _, r, _⟩ := c
    obtain ⟨_, _, s, _, _, j⟩ := d
    subst π₁ π₂ π₃ p₁ p₂
    have p := a.polytope
    let i {P Q} (p : IsPolytope P) (q : IsPolytope Q) (l : P ≤ Q) : N.sheaf M p ⟶ N.sheaf M q :=
      ⟨.id, fun _ _ => rfl, fun _ t => N.moduleProduct_sec_mono (p.add t) (q.add t) (by gcongr)⟩
    obtain rfl : f = 1 := Subtype.ext (k.trans ψ.map_one)
    refine H.induces (h.pt .top) (h.sh p) (h.sh q) (h.sh r) (h.sh s) (f := top e 1) (i r p inf_le_left) (i r q inf_le_right) (i p s le_sup_left) (i q s le_sup_right)
      (N.rowOn_inj (φ := M.φ) (s.add box) j) ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩ (fun _ _ => id) fun T t => ?_
    have := N.moduleProduct_sec_sup_inf_le (φ := M.φ) (p.add t) (q.add t) (inf_add _ _ T ▸ r.add t)
    rw [← sup_add, ← inf_add] at this
    exact ⟨fun v m w n (e : v = w) => ⟨v, this.2 ⟨m, e ▸ n⟩, rfl, e⟩, fun w m => mem_sup.1 (this.1 m)⟩
  · obtain ⟨_, _, q, _, _, j⟩ := b
    subst p π
    exact H.induces_iso (h.pt .top) (h.sh q) (f := top e f) (fun v : ι → M.V => show f.1 (rowOn M.φ F a.π v) = rowOn M.φ F (y • a.π) v by simp [k, same y x])
      (N.rowOn_inj (φ := M.φ) (q.add box) j)

end Has

variable (N σ F) in
include e in
theorem Realised.step (h : Realised 𝒜 ν B) (box : IsPolytope B) (pos : 0 < ε ν) (across : ∀ i a b, Across O (ρ i a) (ρ i b)) (W : Values) (ψ : K →+* W.End) :
    Nonempty (Step (.range σ) O (·.elim 0 fun t => N.chi (ch t.P * ν) / ε ν) (Rule N σ F B) W ψ) := by
  classical
  let M : Carrier K W.R := ⟨W.V, ψ, W.fin⟩
  obtain ⟨𝒮, ⟨H⟩, h, k⟩ : ∃ 𝒮 : Set (𝒜.Sheaf W.R), Nonempty (Sections (Subtype.val : 𝒮 → _) ν B) ∧ Has N σ e 𝒮 M ∧
      ∀ {X} (x : Stable _ X), Has N σ e 𝒮 (M.sub x) ∧ Has N σ e 𝒮 (M.quot x) := by
    have {I : Type} (M : I → Carrier K W.R) : ∃ 𝒮 : Set (𝒜.Sheaf W.R), Nonempty (Sections (Subtype.val : 𝒮 → _) ν B) ∧ ∀ i, Has N σ e 𝒮 (M i) := by
      have {α : Type} {β : I → Type} {p : α → Prop} {q : ∀ i, β i → Prop} (f : I → ∀ a, p a → 𝒜.Sheaf W.R) (g : ∀ i b, q i b → 𝒜.Sheaf W.R) :
          ∃ 𝒮 : Set (𝒜.Sheaf W.R), Nonempty (Sections (Subtype.val : 𝒮 → _) ν B) ∧ (∀ i a h, f i a h ∈ 𝒮) ∧ ∀ i b h, g i b h ∈ 𝒮 :=
        ⟨_, h.nonempty_range fun i : Σ i, Subtype p ⊕ Subtype (q i) => i.2.elim (fun a => f i.1 _ a.2) fun b => g i.1 _ b.2,
          fun i a h => ⟨⟨i, .inl ⟨a, h⟩⟩, rfl⟩, fun i b h => ⟨⟨i, .inr ⟨b, h⟩⟩, rfl⟩⟩
      obtain ⟨𝒮, a, b, c⟩ := this (fun i P (p : IsPolytope P) => N.sheaf (M i) p) fun i X (x : Stable _ X) => (M i).points σ e x
      exact ⟨𝒮, a, fun i => ⟨b i _, c i _⟩⟩
    obtain ⟨𝒮, a, b⟩ := this fun i : Option (Subtype (Stable (.range ψ)) ⊕ Subtype (Stable (.range ψ))) => i.elim M (Sum.elim (M.sub ·.2) (M.quot ·.2))
    exact ⟨𝒮, a, b none, fun x => ⟨b (some (.inl ⟨_, x⟩)), b (some (.inr ⟨_, x⟩))⟩⟩
  have len : (moduleLength H.R' (H.obj (h.pt .top))).toReal = (moduleLength W.R W.V).toReal * ε ν := (H.len _).trans (congrArg (ENNReal.toReal · * ε ν) moduleLength_top)
  refine ⟨{
    next := { R := H.R', V := H.obj (h.pt .top), pos := len ▸ mul_pos W.pos pos }
    sub X := if x : Stable (ψ '' .range σ) X then h.sub H x else ⊥
    op := h.op H
    Z t := t.elim ⊥ (h.Z H)
    sub_top := (dite_eq_left Stable.top).trans (top_unique fun x _ => ⟨x, H.map_id _ x⟩)
    sub_bot := (dite_eq_left Stable.bot).trans (bot_unique ?_)
    rel_sub {X} x := ?_
    exact f X Y x y := ?_
    free := ?_
    stable t f c := by obtain _ | t := t; simp; exact h.stable H f t c
    rule ψ' y a b c d f same cross := h.rule H f box ψ' same fun i a b => cross _ _ (across i a b) }⟩
  · rintro _ ⟨x, rfl⟩
    rw [show x = 0 from H.inj (h.pt .bot) (h.pt .top) (f := 0) (fun _ m _ => m) (by simp)]; exact map_zero _
  · rw [dite_eq_left x]
    exact congr($(H.len_im (h.pt .top) (h.pt x) (p := M.incl σ e x .top le_top) fun _ _ => id) / $len).trans (mul_div_mul_right _ _ pos.ne')
  · rw [dite_eq_left x, dite_eq_left y, dite_eq_left (x.inf (y.comap f.2)), dite_eq_left ((x.map f.2).sup y)]; exact h.exact H f x y
  rintro (_ | t) X x; rw [Option.elim_none, bot_inf_eq]; simp [Values.rel]
  rw [dite_eq_left (x.mono (Set.image_subset_range ..))]
  exact congr($(h.free H box t (k x).1 (k x).2 (N.short M t.polytope x) X.injective_subtype (fun v : X => (Quotient.mk_eq_zero X).2 v.2) _ X.range_subtype) / $len).trans
    ((mul_div_mul_comm ..).trans (mul_comm ..))

end Grand.Lift
