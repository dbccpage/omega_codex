import Gln.GaussianModel.Arakelov.ThetaMultipliers.KanExtension.LinearSystems
import Mathlib.Algebra.Colimit.Module

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta
open CategoryTheory Pres
open scoped Classical

variable {G A B Λ M : Type} [AddCommGroup G] [Ring A] [Ring B] [Ring Λ] [AddCommGroup M] [Module Λ M] {𝒜 : Graded G A} {𝒯 : Graded G B} {r : ℕ} {ξ : 𝒯.Axes r}
  {θ : 𝒯 →ᵍ 𝒜} {E : 𝒜.Mod Λ} (Φ : Steps ξ θ E) (𝒢 : Probes ξ) {P Q X Y Z : Pres ξ}

variable (𝒯) in
abbrev Code := Σ (m n : ℕ) (a : Fin m → G) (b : Fin n → G), {g // Maps 𝒯 a b g}

variable (ξ) in
abbrev Code.pres (c : Code 𝒯) : Pres ξ := Pres.mk (ι := .of _) (κ := .of _) _ _ _ c.2.2.2.2.2

theorem exists_code (P : Pres ξ) : ∃ (c : Code 𝒯) (i : P ⟶ c.pres ξ) (p : _), i ≫ p = 𝟙 P := by
  let e := (Fintype.equivFin P.ι).symm
  let f := (Fintype.equivFin P.κ).symm
  have o := Maps.one (𝒜 := 𝒯) (a := P.src)
  have o' := Maps.one (𝒜 := 𝒯) (a := P.tgt)
  refine ⟨⟨_, _, P.src ∘ e, P.tgt ∘ f, P.rel.submatrix e f, fun _ _ => P.maps _ _⟩,
    homMk (.submatrix (1 : Matrix P.ι P.ι B) id e) (fun _ _ => o _ _) (mem_null (h := .submatrix (1 : Matrix P.κ P.κ B) id f) (fun _ _ => o' _ _) ?_),
    homMk (.submatrix (1 : Matrix P.ι P.ι B) e id) (fun _ _ => o _ _) (mem_null (h := .submatrix (1 : Matrix P.κ P.κ B) f id) (fun _ _ => o' _ _) ?_), hom_ext ?_⟩
  · exact .trans (by ext; simp [Matrix.mul_apply, Matrix.one_apply]) (Matrix.submatrix_mul_equiv _ _ _ e _).symm
  · exact (Matrix.submatrix_mul_equiv _ _ _ f _).trans (by ext; simp [Matrix.mul_apply, Matrix.one_apply])
  · exact (Matrix.submatrix_mul_equiv _ _ _ e _).trans (by simp)

namespace Probes

variable (X) in
def Over := {c : Σ c : Code 𝒯, c.pres ξ ⟶ X // ∃ i : Σ P, P ⟶ X, 𝒢.good i.1 ∧ ∃ f, f ≫ i.2 = c.2}

variable {𝒢}

def Over.pres (i : 𝒢.Over X) : Pres ξ := i.2.choose.1
def Over.hom (i : 𝒢.Over X) : i.pres ⟶ X := i.2.choose.2
theorem Over.good (i : 𝒢.Over X) : 𝒢.good i.pres := i.2.choose_spec.1

theorem exists_over (h : 𝒢.good P) (g : P ⟶ X) : ∃ (i : 𝒢.Over X) (f : _), f ≫ i.hom = g := by
  obtain ⟨c, i, p, e⟩ := exists_code P
  let j : 𝒢.Over X := ⟨⟨c, p ≫ g⟩, ⟨P, g⟩, h, p, rfl⟩
  obtain ⟨f, k : f ≫ j.hom = p ≫ g⟩ := j.2.choose_spec.2
  exact ⟨j, i ≫ f, by simp [k, reassoc_of% e]⟩

instance : Preorder (𝒢.Over X) where
  le i j := ∃ f, f ≫ j.hom = i.hom
  le_refl _ := ⟨𝟙 _, by simp⟩
  le_trans _ _ _ := fun ⟨f, p⟩ ⟨g, q⟩ => ⟨f ≫ g, by simp [p, q]⟩

instance : Nonempty (𝒢.Over X) := have ⟨_, h⟩ := 𝒢.nonempty; (exists_over h 0).nonempty

instance : IsDirectedOrder (𝒢.Over X) := ⟨fun i j =>
  have ⟨k, f, e⟩ := exists_over (𝒢.sum i.good j.good) (desc i.hom j.hom)
  ⟨k, ⟨pair (𝟙 _) 0 ≫ f, by simp [e]⟩, pair 0 (𝟙 _) ≫ f, by simp [e]⟩⟩

instance [Countable G] [Countable B] : Countable (𝒢.Over X) :=
  have (ι κ : Type) [Finite ι] [Finite κ] : Countable (Matrix ι κ B) := inferInstanceAs (Countable (ι → κ → B))
  have (P : Pres ξ) : Countable (P ⟶ X) := inferInstanceAs (Countable (Hom P X))
  Subtype.countable

variable (𝒢 X) in
structure Tower where
  pres : ℕ → Pres ξ
  good (n) : 𝒢.good (pres n)
  hom (n) : pres n ⟶ X
  next (n) : pres n ⟶ pres (n + 1)
  next_hom (n) : next n ≫ hom (n + 1) = hom n
  cofinal {P : Pres ξ} : 𝒢.good P → ∀ g : P ⟶ X, ∀ᶠ n in Filter.atTop, ∃ f, f ≫ hom n = g

instance [Countable G] [Countable B] : Nonempty (𝒢.Tower X) := by
  obtain ⟨u, m, t⟩ := Filter.exists_seq_monotone_tendsto_atTop_atTop (𝒢.Over X)
  refine ⟨(u · |>.pres), (u · |>.good), (u · |>.hom), _, fun n => (m n.le_succ).choose_spec, fun h g => ?_⟩
  obtain ⟨i, f, rfl⟩ := exists_over h g
  exact (t.eventually_ge_atTop i).mono fun _ ⟨l, e⟩ => ⟨f ≫ l, by simp [e]⟩

end Probes

namespace Steps
open Probes

variable (X) in
def link (i j : 𝒢.Over X) (l : i ≤ j) : (Φ.obj i.pres ⧸ Φ.rel i.hom) →ₗ[Λ] Φ.obj j.pres ⧸ Φ.rel j.hom :=
  Submodule.mapQ _ _ (Φ.map l.choose) ((congrArg Φ.rel l.choose_spec).ge.trans (Φ.rel_le ..))

variable {𝒢}

theorem link_mk {i j : 𝒢.Over X} (l) {f} (e : f ≫ j.hom = i.hom) (k) : Φ.link 𝒢 X i j l (Submodule.mkQ _ k) = Submodule.mkQ _ (Φ.map f k) :=
  (Submodule.Quotient.eq _).2 (by rw [← map_sub]; exact Φ.map_mem_rel (.of_eq (by simp [l.choose_spec, e])) k)

instance : DirectedSystem _ (Φ.link 𝒢 X · · ·) where
  map_self _ := (Submodule.mkQ_surjective _).forall.2 fun _ => by rw [Φ.link_mk _ (Category.id_comp _), map_id]
  map_map _ _ _ p q := (Submodule.mkQ_surjective _).forall.2 fun _ => by
    obtain ⟨f, e⟩ := id p
    obtain ⟨g, e'⟩ := id q
    rw [Φ.link_mk _ e, Φ.link_mk _ e', Φ.link_mk _ (f := f ≫ g) (by simp [e, e']), map_map]

variable (𝒢 X) in
def Kan : Type := Module.DirectLimit _ (Φ.link 𝒢 X)

instance : AddCommGroup (Φ.Kan 𝒢 X) := Module.addCommMonoidToAddCommGroup Λ (M := Module.DirectLimit _ (Φ.link 𝒢 X))
instance : Module Λ (Φ.Kan 𝒢 X) := Module.DirectLimit.module _ (Φ.link 𝒢 X)

def of (i : 𝒢.Over X) : Φ.obj i.pres →ₗ[Λ] Φ.Kan 𝒢 X := Module.DirectLimit.of Λ _ _ (Φ.link 𝒢 X) i ∘ₗ Submodule.mkQ _

theorem of_map {i j : 𝒢.Over X} {f} (e : f ≫ j.hom = i.hom) (k) : Φ.of j (Φ.map f k) = Φ.of i k :=
  (congrArg (Module.DirectLimit.of Λ _ _ (Φ.link 𝒢 X) j) (Φ.link_mk ⟨f, e⟩ e k)).symm.trans Module.DirectLimit.of_f

theorem of_rel {i : 𝒢.Over X} {k} (h : k ∈ Φ.rel i.hom) : Φ.of i k = 0 := by simp [of, (Submodule.Quotient.mk_eq_zero _).2 h]

variable (𝒢) in
def cls (g : P ⟶ X) : Φ.obj P →ₗ[Λ] Φ.Kan 𝒢 X := if h : 𝒢.good P then Φ.of _ ∘ₗ Φ.map (exists_over h g).choose_spec.choose else 0

theorem cls_eq_of (h : 𝒢.good P) {g : P ⟶ X} {i : 𝒢.Over X} {f} (e : f ≫ i.hom = g) (k) : Φ.cls 𝒢 g k = Φ.of i (Φ.map f k) := by
  obtain ⟨l, ⟨u, p⟩, v, q⟩ := exists_ge_ge (exists_over h g).choose i
  rw [cls, dite_eq_left h, LinearMap.comp_apply, ← Φ.of_map p, ← Φ.of_map q, map_map, map_map, ← sub_eq_zero, ← _root_.map_sub, ← map_sub]
  exact Φ.of_rel (Φ.map_mem_rel (.of_eq (by simp [p, q, e, (exists_over h g).choose_spec.choose_spec])) k)

theorem cls_hom (i : 𝒢.Over X) (k) : Φ.cls 𝒢 i.hom k = Φ.of i k := by rw [Φ.cls_eq_of i.good (Category.id_comp _), map_id]

theorem cls_comp (p : 𝒢.good P) (q : 𝒢.good Q) (f : P ⟶ Q) (g : Q ⟶ X) (k) : Φ.cls 𝒢 (f ≫ g) k = Φ.cls 𝒢 g (Φ.map f k) := by
  obtain ⟨i, u, rfl⟩ := exists_over q g
  rw [Φ.cls_eq_of p (Category.assoc ..), Φ.cls_eq_of q rfl, map_map]

theorem cls_rel {g : P ⟶ X} {k} (m : k ∈ Φ.rel g) : Φ.cls 𝒢 g k = 0 := by
  by_cases h : 𝒢.good P
  · obtain ⟨i, u, rfl⟩ := exists_over h g
    rw [Φ.cls_eq_of h rfl, Φ.of_rel (Φ.rel_le _ _ m)]
  · simp [cls, h]

theorem cls_null {g : P ⟶ X} (h : IsNull g) (k) : Φ.cls 𝒢 g k = 0 := Φ.cls_rel (by simpa using Φ.map_mem_rel (h.precomp (𝟙 P)) k)

theorem cls_add (g g' : P ⟶ X) (k) : Φ.cls 𝒢 (g + g') k = Φ.cls 𝒢 g k + Φ.cls 𝒢 g' k := by
  by_cases h : 𝒢.good P
  · have this (f) := Φ.cls_comp h (𝒢.sum h h) f (desc g g') k
    have e := this (pair (𝟙 _) 0 + pair 0 (𝟙 _))
    rw [map_add, _root_.map_add, ← this, ← this] at e
    simpa using e
  · simp [cls, h]

variable (𝒢 X) in
@[simps! apply] def clsHom (k : Φ.obj P) : (P ⟶ X) →+ Φ.Kan 𝒢 X := .mk' (Φ.cls 𝒢 · k) (Φ.cls_add · · k)

theorem cls_congr {g g' : P ⟶ X} (h : IsNull (g - g')) (k) : Φ.cls 𝒢 g k = Φ.cls 𝒢 g' k :=
  sub_eq_zero.1 (((Φ.clsHom 𝒢 X k).map_sub ..).symm.trans (Φ.cls_null h k))

theorem exists_cls₂ (m m' : Φ.Kan 𝒢 X) : ∃ P, 𝒢.good P ∧ ∃ (g : P ⟶ X) (k k' : _), Φ.cls 𝒢 g k = m ∧ Φ.cls 𝒢 g k' = m' := by
  obtain ⟨i, ⟨k⟩, ⟨k'⟩, p, q⟩ := Module.DirectLimit.exists_of₂ m m'
  exact ⟨_, i.good, i.hom, k, k', (Φ.cls_hom i k).trans p, (Φ.cls_hom i k').trans q⟩

theorem exists_cls (m : Φ.Kan 𝒢 X) : ∃ P, 𝒢.good P ∧ ∃ (g : P ⟶ X) (k : _), Φ.cls 𝒢 g k = m :=
  have ⟨P, h, g, k, _, e, _⟩ := Φ.exists_cls₂ m m; ⟨P, h, g, k, e⟩

theorem cls_eq_zero (h : 𝒢.good P) {g : P ⟶ X} {k} : Φ.cls 𝒢 g k = 0 ↔ ∃ Q, 𝒢.good Q ∧ ∃ (f : P ⟶ Q) (z : _), f ≫ z = g ∧ Φ.map f k ∈ Φ.rel z := by
  refine ⟨fun z => ?_, fun ⟨Q, q, f, z, e, m⟩ => by rw [← e, Φ.cls_comp h q, Φ.cls_rel m]⟩
  obtain ⟨i, u, rfl⟩ := exists_over h g
  rw [Φ.cls_eq_of h rfl] at z
  obtain ⟨j, ⟨v, e⟩, z⟩ := Module.DirectLimit.of.zero_exact z
  exact ⟨_, j.good, u ≫ v, j.hom, by simp [e], by simpa using (Φ.link_mk _ e _).symm.trans z⟩

theorem exists_lift (F : ∀ {P}, (P ⟶ X) → Φ.obj P →ₗ[Λ] M) (comp : ∀ {P Q}, 𝒢.good P → 𝒢.good Q → ∀ (f : P ⟶ Q) g k, F (f ≫ g) k = F g (Φ.map f k))
    (rel : ∀ {P} (g : P ⟶ X) k, F g (Φ.map (incl g) k) = 0) : ∃ L : Φ.Kan 𝒢 X →ₗ[Λ] M, ∀ {P}, 𝒢.good P → ∀ (g : P ⟶ X) k, L (Φ.cls 𝒢 g k) = F g k := by
  refine ⟨Module.DirectLimit.lift Λ _ _ _ (fun i : 𝒢.Over X => Submodule.liftQ _ (F i.hom) (by rintro _ ⟨k, rfl⟩; exact rel _ k)) ?_, fun h g k => ?_⟩
  · rintro i j l ⟨k⟩
    exact (comp i.good j.good ..).symm.trans (congrArg (F · k) l.choose_spec)
  obtain ⟨i, u, rfl⟩ := exists_over h g
  rw [Φ.cls_eq_of h rfl, comp h i.good]
  exact Module.DirectLimit.lift_of ..

theorem exists_push (q : X ⟶ Y) : ∃ L : Φ.Kan 𝒢 X →ₗ[Λ] Φ.Kan 𝒢 Y, ∀ {P} (g : P ⟶ X) k, L (Φ.cls 𝒢 g k) = Φ.cls 𝒢 (g ≫ q) k :=
  (Φ.exists_lift (𝒢 := 𝒢) (fun g => Φ.cls 𝒢 (g ≫ q)) (fun p q _ _ _ => by rw [Category.assoc, Φ.cls_comp p q])
    fun g k => Φ.cls_rel (Φ.map_mem_rel (by simpa using (isNull_incl g).comp q) k)).imp fun _ e P g k => (em (𝒢.good P)).elim (e · g k) (by simp +contextual [cls])

variable (𝒢) in
def push (q : X ⟶ Y) := (Φ.exists_push (𝒢 := 𝒢) q).choose

@[simp] theorem push_cls (q : X ⟶ Y) (g : P ⟶ X) (k) : Φ.push 𝒢 q (Φ.cls 𝒢 g k) = Φ.cls 𝒢 (g ≫ q) k := (Φ.exists_push q).choose_spec g k

@[simp] theorem push_id (m) : Φ.push 𝒢 (𝟙 X) m = m := by obtain ⟨_, -, g, k, rfl⟩ := Φ.exists_cls m; simp

@[simp] theorem push_push (p : X ⟶ Y) (q : Y ⟶ Z) (m) : Φ.push 𝒢 q (Φ.push 𝒢 p m) = Φ.push 𝒢 (p ≫ q) m := by
  obtain ⟨_, -, g, k, rfl⟩ := Φ.exists_cls m; simp

theorem push_add (p q : X ⟶ Y) (m) : Φ.push 𝒢 (p + q) m = Φ.push 𝒢 p m + Φ.push 𝒢 q m := by
  obtain ⟨_, -, g, k, rfl⟩ := Φ.exists_cls m; simp [cls_add]

variable (Y) in
@[simps! apply] def pushHom (m : Φ.Kan 𝒢 X) : (X ⟶ Y) →+ Φ.Kan 𝒢 Y := .mk' (Φ.push 𝒢 · m) (Φ.push_add · · m)

variable (𝒢 X) in
theorem exists_value : ∃ L : Φ.Kan 𝒢 X →ₗ[Λ] Φ.obj X, ∀ {P}, 𝒢.good P → ∀ (g : P ⟶ X) k, L (Φ.cls 𝒢 g k) = Φ.map g k :=
  Φ.exists_lift Φ.map (by simp) fun g k => by rw [map_map, Φ.map_null (isNull_incl g)]

variable (𝒢 X) in
def value := (Φ.exists_value 𝒢 X).choose

theorem value_cls (h : 𝒢.good P) (g : P ⟶ X) (k) : Φ.value 𝒢 X (Φ.cls 𝒢 g k) = Φ.map g k := (Φ.exists_value 𝒢 X).choose_spec h g k

variable (𝒢) in
def _root_.Arakelov.Theta.Probes.Kernels (q : X ⟶ Y) {F} (e : F ⟶ X) : Prop := ∀ P, 𝒢.good P → ∀ g : P ⟶ X, 𝒢.good (ker (desc g e ≫ q))

theorem exact {d : X ⟶ X} (dd : d ≫ d = 0) {F} {e : F ⟶ X} (all : 𝒢.Kernels (𝟙 X) e) (cycles : 𝒢.Kernels d e)
    (lift : ∀ P, 𝒢.good P → ∀ g : P ⟶ X, IsNull (g ≫ d) → ∃ l, IsNull (l ≫ d - g)) : (Φ.push 𝒢 d).ker ≤ (Φ.push 𝒢 d).range := by
  have key {P} (h : 𝒢.good P) {g : P ⟶ X} (z : IsNull (g ≫ d)) (k) : Φ.cls 𝒢 g k ∈ (Φ.push 𝒢 d).range :=
    have ⟨l, n⟩ := lift P h g z; ⟨Φ.cls 𝒢 l k, by rw [push_cls, Φ.cls_congr n]⟩
  intro m z
  obtain ⟨P, p, g, k, rfl⟩ := Φ.exists_cls m
  obtain ⟨Q, q, f, z, w, k', v⟩ := (Φ.cls_eq_zero p).1 ((Φ.push_cls d g k).symm.trans z)
  have q₁ := cycles Q q z
  obtain ⟨l, n⟩ := lift _ q₁ (incl _ ≫ desc z e) (by simpa using isNull_incl (desc z e ≫ d))
  obtain ⟨u, hu⟩ := (IsNull.of_eq (g := pair f 0 ≫ desc z e ≫ d) (by simp [reassoc_of% w, dd])).lift
  obtain ⟨s, hs⟩ := IsNull.lift (f := pair (incl z) 0) (g := desc z e ≫ 𝟙 X) (by simpa using isNull_incl z)
  obtain ⟨t, ht⟩ := IsNull.lift (f := incl (desc z e ≫ 𝟙 X)) (g := desc z e ≫ d) (by simpa using (isNull_incl (desc z e ≫ 𝟙 X)).comp d)
  have : Φ.map u k = Φ.map t (Φ.map s k') := Subtype.ext <| by
    have this (Y) (a : Y ⟶ Q) : pair a (0 : _ ⟶ F) = a ≫ pair (𝟙 _) 0 := hom_ext (by simp [pair])
    rw [← coe_map_incl, ← Φ.coe_map_incl _ (Φ.map t _), map_map, hu, map_map, ht, map_map, hs, this _ f, this _ (incl z), ← map_map, ← v, map_map]
  rw [← sub_add_cancel g (u ≫ l), cls_add, Φ.cls_comp p q₁, this, ← Φ.cls_comp (all Q q z) q₁]
  refine add_mem (key p ?_ _) (key (all Q q z) ?_ _)
  · have := neg_mem (n.precomp u)
    simpa [IsNull, reassoc_of% hu, w, -val_comp] using this
  · have := add_mem (n.precomp t) (isNull_incl _)
    simpa [IsNull, reassoc_of% ht, -val_comp] using this

end Steps
end Arakelov.Theta
