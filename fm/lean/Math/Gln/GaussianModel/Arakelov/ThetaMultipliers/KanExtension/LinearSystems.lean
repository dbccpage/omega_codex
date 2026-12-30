import Gln.GaussianModel.Arakelov.ThetaMultipliers.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta
open CategoryTheory Matrix
open GaussianVarieties.Jets (Idx)

variable {G A B Λ ι ι' κ κ' μ ν : Type} [AddCommGroup G] [Ring A] [Ring B] [Ring Λ] {𝒜 : Graded G A} {𝒯 : Graded G B} {r : ℕ} {ξ : 𝒯.Axes r}

variable (𝒯 𝒜) in
structure Into where
  ring : B →+* A
  mem {a : G} {f : B} : f ∈ 𝒯.deg a → ring f ∈ 𝒜.deg a

scoped notation:25 S " →ᵍ " T:25 => Into T S

instance : CoeFun (𝒯 →ᵍ 𝒜) fun _ => B → A := ⟨(·.ring)⟩

namespace Maps
variable {a : ι → G} {a' : ι' → G} {b : κ → G} {b' : κ' → G}

theorem map {m} (h : Maps 𝒯 a b m) (θ : 𝒯 →ᵍ 𝒜) : Maps 𝒜 a b (m.map θ.ring) := fun i j => θ.mem (h i j)
theorem fromRows {m n} (h : Maps 𝒯 a b m) (k : Maps 𝒯 a' b n) : Maps 𝒯 (Sum.elim a a') b (fromRows m n) := Sum.rec h k
theorem fromCols {m n} (h : Maps 𝒯 a b m) (k : Maps 𝒯 a b' n) : Maps 𝒯 a (Sum.elim b b') (fromCols m n) := fun i => Sum.rec (h i) (k i)
end Maps

structure Pres (ξ : 𝒯.Axes r) where
  {ι κ : Idx}
  src : ι → G
  tgt : κ → G
  rel : Matrix ι κ B
  maps : Maps 𝒯 src tgt rel

namespace Pres
variable (P Q : Pres ξ) {X Y : Pres ξ}

theorem mul_pow_smul [Fintype κ] (g : Matrix ι κ B) (n : Matrix κ μ B) (j) (k : ℕ) : g * (ξ.form j ^ k • n) = ξ.form j ^ k • (g * n) := by
  ext; simp [mul_apply, Finset.mul_sum, ((ξ.central j _).pow_left k).left_comm]

theorem _root_.Arakelov.Theta.Maps.pow_smul {a : ι → G} {b : κ → G} {g} (h : Maps 𝒯 a b g) (j) (k : ℕ) : Maps 𝒯 a (b · + k • ξ.unit) (ξ.form j ^ k • g) :=
  fun i l => Graded.mul_mem (Graded.pow_mem (ξ.mem j) k) (h i l)

def null (b : μ → G) : AddSubgroup (Matrix P.ι μ B) where
  carrier := {g | Maps 𝒯 P.src b g ∧ ∀ j, ∀ᶠ k : ℕ in Filter.atTop, ∃ h, Maps 𝒯 P.tgt (b · + k • ξ.unit) h ∧ P.rel * h = ξ.form j ^ k • g}
  zero_mem' := ⟨.zero, fun _ => .of_forall fun _ => ⟨0, .zero, by simp⟩⟩
  add_mem' h k := ⟨h.1.add k.1, fun j => ((h.2 j).and (k.2 j)).mono fun _ ⟨⟨_, p, e⟩, _, q, f⟩ => ⟨_, p.add q, by rw [Matrix.mul_add, e, f, smul_add]⟩⟩
  neg_mem' h := ⟨h.1.neg, fun j => (h.2 j).mono fun _ ⟨_, p, e⟩ => ⟨_, p.neg, by rw [Matrix.mul_neg, e, smul_neg]⟩⟩

section
variable {P} {b : μ → G} {c : ν → G} {g : Matrix P.ι μ B}

theorem mem_null {h} (p : Maps 𝒯 P.tgt b h) (e : P.rel * h = g) : g ∈ P.null b :=
  e ▸ ⟨P.maps.mul p, fun j => .of_forall fun k => ⟨_, p.pow_smul j k, mul_pow_smul ..⟩⟩

theorem null_of_local (m : Maps 𝒯 P.src b g) (h : ∀ j, ∃ k : ℕ, ξ.form j ^ k • g ∈ P.null (b · + k • ξ.unit)) : g ∈ P.null b := ⟨m, fun j => by
  obtain ⟨k, h⟩ := h j
  rw [← Filter.map_add_atTop_eq_nat k]
  exact (h.2 j).mono fun l ⟨u, p, e⟩ => ⟨u, p.cast, by rw [e, pow_add, mul_smul]⟩⟩

theorem mul_mem [Fintype μ] {n} (h : g ∈ P.null b) (k : Maps 𝒯 b c n) : g * n ∈ P.null c :=
  ⟨h.1.mul k, fun j => (h.2 j).mono fun _ ⟨u, p, e⟩ => ⟨u * n, p.mul k.cast, by rw [← Matrix.mul_assoc, e, smul_mul]⟩⟩

theorem fromCols_mem {n} (h : g ∈ P.null b) (k : n ∈ P.null c) : fromCols g n ∈ P.null (Sum.elim b c) :=
  ⟨h.1.fromCols k.1, fun j => ((h.2 j).and (k.2 j)).mono fun _ ⟨⟨u, p, e⟩, v, q, f⟩ =>
    ⟨fromCols u v, fun i => Sum.rec (p i) (q i), by rw [mul_fromCols, e, f]; ext _ (_ | _) <;> rfl⟩⟩
end

theorem rel_mem : P.rel ∈ P.null P.tgt := mem_null .one (by simp)

def Hom : AddSubgroup (Matrix P.ι Q.ι B) where
  carrier := {g | Maps 𝒯 P.src Q.src g ∧ g * Q.rel ∈ P.null Q.tgt}
  zero_mem' := ⟨.zero, by simp⟩
  add_mem' p q := ⟨p.1.add q.1, by rw [Matrix.add_mul]; exact add_mem p.2 q.2⟩
  neg_mem' p := ⟨p.1.neg, by simpa using p.2⟩

variable {P Q} in
theorem hom_mul_mem (g : Hom P Q) {b : μ → G} {n} (h : n ∈ Q.null b) : g.1 * n ∈ P.null b := by
  refine null_of_local (g.2.1.mul h.1) fun j => (h.2 j).exists.imp fun k ⟨u, p, e⟩ => ?_
  rw [← mul_pow_smul, ← e, ← Matrix.mul_assoc]; exact mul_mem g.2.2 p

instance instCategory : Category (Pres ξ) where
  Hom P Q := Hom P Q
  id P := ⟨1, .one, by simpa using P.rel_mem⟩
  comp f g := ⟨f.1 * g.1, f.2.1.mul g.2.1, by rw [Matrix.mul_assoc]; exact hom_mul_mem f g.2.2⟩
  id_comp _ := Subtype.ext (Matrix.one_mul _)
  comp_id _ := Subtype.ext (Matrix.mul_one _)
  assoc _ _ _ := Subtype.ext (Matrix.mul_assoc ..)

instance instPreadditive : Preadditive (Pres ξ) where
  homGroup P Q := inferInstanceAs (AddCommGroup (Hom P Q))
  add_comp _ _ _ _ _ _ := Subtype.ext (Matrix.add_mul ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Matrix.mul_add ..)

variable {P Q}

def val (g : P ⟶ Q) : Matrix P.ι Q.ι B := g.1

def homMk (g : Matrix P.ι Q.ι B) (h : Maps 𝒯 P.src Q.src g) (k : g * Q.rel ∈ P.null Q.tgt) : P ⟶ Q := ⟨g, h, k⟩

@[ext] theorem hom_ext {f g : P ⟶ Q} (h : val f = val g) : f = g := Subtype.ext h
theorem maps_val (g : P ⟶ Q) : Maps 𝒯 P.src Q.src (val g) := g.2.1
theorem val_mul_mem (g : P ⟶ Q) {b : μ → G} {n} (h : n ∈ Q.null b) : val g * n ∈ P.null b := hom_mul_mem g h
@[simp] theorem val_homMk (g : Matrix P.ι Q.ι B) (h k) : val (homMk g h k) = g := rfl
@[simp] theorem val_id : val (𝟙 P) = 1 := rfl
@[simp] theorem val_comp (f : P ⟶ Q) (g : Q ⟶ X) : val (f ≫ g) = val f * val g := rfl
@[simp] theorem val_zero : val (0 : P ⟶ Q) = 0 := rfl
@[simp] theorem val_add (f g : P ⟶ Q) : val (f + g) = val f + val g := rfl
@[simp] theorem val_sub (f g : P ⟶ Q) : val (f - g) = val f - val g := rfl
@[simp] theorem val_zsmul (n : ℤ) (g : P ⟶ Q) : val (n • g) = n • val g := rfl
@[simp] theorem val_sum (s : Finset ι) (g : ι → (P ⟶ Q)) : val (∑ i ∈ s, g i) = ∑ i ∈ s, val (g i) := map_sum (Hom P Q).subtype ..

def IsNull (g : P ⟶ Q) : Prop := val g ∈ P.null Q.src

theorem IsNull.of_eq {g : P ⟶ Q} (h : g = 0) : IsNull g := h ▸ zero_mem (P.null _)
theorem IsNull.comp {f : P ⟶ Q} (h : IsNull f) (g : Q ⟶ X) : IsNull (f ≫ g) := mul_mem h (maps_val g)
theorem IsNull.precomp {g : Q ⟶ X} (h : IsNull g) (f : P ⟶ Q) : IsNull (f ≫ g) := val_mul_mem f h

variable (ξ) in
abbrev free {ι : Idx} (a : ι → G) : Pres ξ := Pres.mk (κ := .of Empty) a Empty.elim 0 .zero

variable (P Q) in
abbrev sum : Pres ξ := Pres.mk (ι := .of (P.ι ⊕ Q.ι)) (κ := .of (P.κ ⊕ Q.κ)) (Sum.elim P.src Q.src) (Sum.elim P.tgt Q.tgt)
  (fromRows (fromCols P.rel 0) (fromCols 0 Q.rel)) ((P.maps.fromCols .zero).fromRows (Maps.zero.fromCols Q.maps))

theorem fromRows_mem {b : μ → G} {g n} (h : g ∈ P.null b) (k : n ∈ Q.null b) : fromRows g n ∈ (P.sum Q).null b :=
  ⟨h.1.fromRows k.1, fun j => ((h.2 j).and (k.2 j)).mono fun _ ⟨⟨u, p, e⟩, v, q, f⟩ =>
    ⟨fromRows u v, p.fromRows q, by ext (_ | _) <;> simp [fromBlocks_mul_fromRows, e, f]⟩⟩

def desc (f : P ⟶ X) (g : Q ⟶ X) : P.sum Q ⟶ X := homMk (fromRows (val f) (val g)) ((maps_val f).fromRows (maps_val g)) <| by
  rw [fromRows_mul]; exact fromRows_mem (val_mul_mem f X.rel_mem) (val_mul_mem g X.rel_mem)

def pair (f : X ⟶ P) (g : X ⟶ Q) : X ⟶ P.sum Q := homMk (fromCols (val f) (val g)) ((maps_val f).fromCols (maps_val g)) <| by
  simpa [fromCols_mul_fromBlocks] using fromCols_mem (val_mul_mem f P.rel_mem) (val_mul_mem g Q.rel_mem)

@[reassoc (attr := simp)] theorem pair_desc (f : X ⟶ P) (g : X ⟶ Q) (u : P ⟶ Y) (v) : pair f g ≫ desc u v = f ≫ u + g ≫ v :=
  hom_ext (fromCols_mul_fromRows ..)

abbrev ker (g : P ⟶ X) : Pres ξ := Pres.mk (κ := .of (P.κ ⊕ X.ι)) P.src (Sum.elim P.tgt X.src) (fromCols P.rel (val g)) (P.maps.fromCols (maps_val g))

def incl (g : P ⟶ X) : ker g ⟶ P := homMk 1 .one (mem_null (Maps.one.fromRows .zero) (by simp [fromCols_mul_fromRows]))

@[simp] theorem val_incl (g : P ⟶ X) : val (incl g) = 1 := rfl

theorem isNull_incl (g : P ⟶ X) : IsNull (incl g ≫ g) := mem_null (Maps.zero.fromRows .one) (by simp [fromCols_mul_fromRows])

theorem IsNull.lift {f : Q ⟶ P} {g : P ⟶ X} (h : IsNull (f ≫ g)) : ∃ l, l ≫ incl g = f :=
  ⟨homMk (val f :) (maps_val f :) (by simpa using fromCols_mem (val_mul_mem f P.rel_mem) h), hom_ext (by simp)⟩

variable (P) in
abbrev twist (d : G) : Pres ξ := ⟨(d + P.src ·), (d + P.tgt ·), P.rel, P.maps.cast⟩

theorem null_twist {b c : μ → G} {g d} (h : g ∈ P.null b) (e : ∀ j, c j = d + b j := by intros; degrees) : g ∈ (P.twist d).null c :=
  ⟨h.1.cast (by simp [e]), fun j => (h.2 j).mono fun _ => .imp fun _ h => ⟨h.1.cast (by simp [e, add_assoc]), h.2⟩⟩

def twistMap (f : P ⟶ Q) (d : G) : P.twist d ⟶ Q.twist d := homMk (val f :) (maps_val f).cast (null_twist (val_mul_mem f Q.rel_mem))

def move {a : G} (g : P ⟶ X.twist a) (b : G) : P.twist (b - a) ⟶ X.twist b :=
  homMk (val g :) (maps_val g).cast (null_twist (val_mul_mem g (X.twist a).rel_mem) fun _ => by dsimp; abel)

variable (X) in
def scalar (a b : G) (t : Subring.center B) (h : t.1 ∈ 𝒯.deg (b - a)) : X.twist a ⟶ X.twist b :=
  homMk (.diagonal fun _ => t) (fun i j => by obtain rfl | n := eq_or_ne i j <;> simp [*])
    (mem_null (h := .diagonal fun _ => t) (fun i j => by obtain rfl | n := eq_or_ne i j <;> simp [*]) (by ext; simpa using Subring.mem_center_iff.1 t.2 _))

@[simp] theorem val_twistMap (f : P ⟶ Q) (d) : val (twistMap f d) = val f := rfl
@[simp] theorem val_move {a} (g : P ⟶ X.twist a) (b) : val (move g b) = val g := rfl
@[simp] theorem val_scalar (a b t h) : val (X.scalar a b t h) = .diagonal fun _ => t.1 := rfl

end Pres
open Pres

variable (ξ) in
structure Probes where
  good : Pres ξ → Prop
  nonempty : ∃ P, good P
  sum {P Q} : good P → good Q → good (P.sum Q)

structure Steps (ξ : 𝒯.Axes r) (θ : 𝒯 →ᵍ 𝒜) (E : 𝒜.Mod Λ) where
  obj (P : Pres ξ) : Submodule Λ (∀ i, E (P.src i))
  solves {P k} {μ : Type} {b : μ → G} {g} : k ∈ obj P → g ∈ P.null b → mat E _ b (g.map θ.ring) k = 0
  mem {P Q k} (g : P ⟶ Q) : k ∈ obj P → mat E _ _ ((val g).map θ.ring) k ∈ obj Q

namespace Steps
variable {θ : 𝒯 →ᵍ 𝒜} {E : 𝒜.Mod Λ} (Φ : Steps ξ θ E) {P Q X : Pres ξ}

variable (ξ θ E) in
def Faithful : Prop := ∀ a (m : E a), (∀ j, ∃ k : ℕ, E.act a (a + k • ξ.unit) (θ (ξ.form j) ^ k) m = 0) → m = 0

theorem Faithful.mat_null (F : Faithful ξ θ E) {b : μ → G} {g k} (z : mat E P.src P.tgt (P.rel.map θ.ring) k = 0) (h : g ∈ P.null b) :
    mat E _ b (g.map θ.ring) k = 0 := funext fun l => F _ _ fun j => (h.2 j).exists.imp fun n ⟨u, p, e⟩ => by
  have := congrFun (mat_mat E (P.maps.map θ) (p.map θ) k) l
  rw [z, map_zero, ← Matrix.map_mul, e, mat_apply] at this
  rw [mat_apply, map_sum]
  refine .trans (Finset.sum_congr rfl fun i _ => ?_) this.symm
  rw [E.act_act (h.1.map θ i l) (Graded.cast (Graded.pow_mem (θ.mem (ξ.mem j)) n))]
  simp [((ξ.central j _).pow_left n).eq]

@[simps] def all (F : Faithful ξ θ E) : Steps ξ θ E := ⟨fun P => (mat E _ P.tgt (P.rel.map θ.ring)).ker, F.mat_null, fun {_ Q _} g h => by
  rw [LinearMap.mem_ker, mat_mat E ((maps_val g).map θ) (Q.maps.map θ), ← Matrix.map_mul]
  exact F.mat_null h (val_mul_mem g Q.rel_mem)⟩

def map (g : P ⟶ Q) : Φ.obj P →ₗ[Λ] Φ.obj Q := (mat E _ _ ((val g).map θ.ring)).restrict fun _ => Φ.mem g

theorem coe_map (g : P ⟶ Q) (k) : (Φ.map g k).1 = mat E _ _ ((val g).map θ.ring) k.1 := rfl

@[simp] theorem map_id (k) : Φ.map (𝟙 P) k = k := Subtype.ext (by simp [coe_map])

@[simp] theorem coe_map_incl (g : P ⟶ X) (k) : (Φ.map (incl g) k).1 = k.1 := by simp [coe_map]

@[simp] theorem map_map (f : P ⟶ Q) (g : Q ⟶ X) (k) : Φ.map g (Φ.map f k) = Φ.map (f ≫ g) k :=
  Subtype.ext ((mat_mat E ((maps_val f).map θ) ((maps_val g).map θ) _).trans (by simp [coe_map]))

theorem map_add (f g : P ⟶ Q) (k) : Φ.map (f + g) k = Φ.map f k + Φ.map g k :=
  Subtype.ext (.trans (by simp [coe_map, Matrix.map_add]) (mat_add E ((maps_val f).map θ) ((maps_val g).map θ) _))

theorem map_sub (f g : P ⟶ Q) (k) : Φ.map (f - g) k = Φ.map f k - Φ.map g k := by rw [eq_sub_iff_add_eq, ← map_add, sub_add_cancel]

theorem map_null {g : P ⟶ Q} (h : IsNull g) (k) : Φ.map g k = 0 := Subtype.ext (Φ.solves k.2 h)

@[simp] theorem map_zero (k) : Φ.map (0 : P ⟶ Q) k = 0 := Φ.map_null (.of_eq rfl) k

def rel (g : P ⟶ X) : Submodule Λ (Φ.obj P) := (Φ.map (incl g)).range

theorem mem_rel {g : P ⟶ X} {k} : k ∈ Φ.rel g ↔ k.1 ∈ Φ.obj (ker g) :=
  ⟨by rintro ⟨l, rfl⟩; rw [coe_map_incl]; exact l.2, fun h => ⟨⟨_, h⟩, Subtype.ext (Φ.coe_map_incl ..)⟩⟩

theorem map_mem_rel {f : Q ⟶ P} {g : P ⟶ X} (h : IsNull (f ≫ g)) (k) : Φ.map f k ∈ Φ.rel g := by
  obtain ⟨l, rfl⟩ := h.lift
  exact ⟨_, Φ.map_map ..⟩

theorem rel_le (f : Q ⟶ P) (g : P ⟶ X) : Φ.rel (f ≫ g) ≤ (Φ.rel g).comap (Φ.map f) := by
  rintro _ ⟨k, rfl⟩
  simpa using Φ.map_mem_rel (f := incl _ ≫ f) (by simpa using isNull_incl (f ≫ g)) k

end Steps
end Arakelov.Theta
