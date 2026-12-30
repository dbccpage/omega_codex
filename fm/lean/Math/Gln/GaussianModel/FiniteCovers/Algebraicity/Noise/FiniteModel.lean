import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.SylvesterRank
import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Main

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter FinAb

section
variable {I : Index} {J H : I → Type}

def Index.N.capped (n : I.N) (k : I → ℕ) : I.N :=
  .mk (fun i => min (k i) (n.out i)) (n.is_out.tame.of_le (.of_forall fun i => by rw [Nat.abs_cast]; simp))

theorem Index.N.capped_out {n j : I.N} (h : j < n) : n.capped j.out = j :=
  eq_iff_out.2 <| ((out_mk _).and (lt_iff_out.1 h)).mono fun _ h => h.1.trans (min_eq_left h.2.le)

theorem Indexed.capped {T : Type*} [Plots I T] {k : T → I → ℕ} (h : Indexed k) (n : I.N) : Internal fun x => n.capped (k x) :=
  (h.map fun i k => min k (n.out i)).internalN fun _ => Index.N.out_mk _

theorem Index.N.internal_pairs (n : I.N) (J : I → Type) :
    Internal (Y := I.Seq J × I.N) fun x : I.Seq (fun i => J i × ℕ) => (fun i => (x i).1, n.capped fun i => (x i).2) :=
  (indexed_id.map fun _ => Prod.fst).internal.prodMk ((indexed_id.map fun _ => Prod.snd).capped n)

end

structure FinModel (I : Index) (κ : Type) [Plots I κ] extends FinElements I where
  Noise : FinAb I → Type 1
  [setLike : ∀ A, SetLike (Noise A) (E A)]
  [subgroup : ∀ A, AddSubgroupClass (Noise A) (E A)]
  [plots : ∀ A, Plots I (Noise A)]
  bot (A) : Noise A
  sup {A} : Noise A → Noise A → Noise A
  map {A B : FinAb I} : A.Hom B → Noise A → Noise B
  pull {A B : FinAb I} : A.Hom B → Noise A → Noise B → Noise A
  mem_bot {A x} : x ∈ bot A → x = 0
  mem_sup {A} {Y Z : Noise A} {x} : x ∈ sup Y Z ↔ ∃ y ∈ Y, ∃ z ∈ Z, y + z = x
  mem_map {A B : FinAb I} {f : A.Hom B} {Y x} : x ∈ map f Y ↔ ∃ y ∈ Y, hom f y = x
  mem_pull {A B : FinAb I} {f : A.Hom B} {Y Z x} : x ∈ pull f Y Z ↔ x ∈ Y ∧ hom f x ∈ Z
  app_eq_zero {A B C : FinAb I} {f : A.Hom B} {g : A.Hom C} {Y : Noise A} {x} : x ∈ Y → hom f x = 0 →
    (∀ᶠ i in I.𝒰, ∀ a, f i a = 0 → g i a = 0) → hom g x = 0
  generic {A B : FinAb I} {J : I → Type} [∀ i, Fintype (J i)] {f : ∀ i, J i → A i →+ B i} {V : Noise A} {Z : Noise B} {x} :
    (I.Tame fun i => Fintype.card (J i)) → x ∈ V → (∀ j : ∀ i, Option (J i), hom (fun i => (j i).elim 0 (f i)) x ∈ Z) →
    (∀ Y : Noise A, (∀ j : ∀ i, Option (J i), ∀ y ∈ Y, hom (fun i => (j i).elim 0 (f i)) y ∈ Z) →
      ∀ y ∈ Y, hom (fun i => ∑ j, f i j) y ∈ Z) → hom (fun i => ∑ j, f i j) x ∈ Z
  plot_sup {A J} {Y Z : I.Seq J → Noise A} : Internal Y → Internal Z → Internal fun j => sup (Y j) (Z j)
  plot_map {A B : FinAb I} {J} {f : I.Seq J → A.Hom B} {Y : I.Seq J → Noise A} : Indexed f → Internal Y →
    Internal fun j => map (f j) (Y j)
  plot_pull {A B : FinAb I} {J} {f : I.Seq J → A.Hom B} {Y : I.Seq J → Noise A} {Z : I.Seq J → Noise B} : Indexed f →
    Internal Y → Internal Z → Internal fun j => pull (f j) (Y j) (Z j)
  exists_pi {A : FinAb I} {J} (n) {Y : I.Seq J → I.N → Noise A} : (Internal fun x : I.Seq J × I.N => Y x.1 x.2) →
    ∃ P : I.Seq J → Noise (A.pow n), Internal P ∧ ∀ s, ∀ j < n,
      (∀ x ∈ P s, hom (.eval A n j) x ∈ Y s j) ∧ ∀ x ∈ Y s j, hom (.single A n j) x ∈ P s
  dim {A} : κ → Noise A → I.K
  dim_mono {A} {Y Z : Noise A} (k) : (∀ x ∈ Y, x ∈ Z) → dim k Y ≤ dim k Z
  dim_map {A B : FinAb I} (k) (f : A.Hom B) (Y) : dim k (map f Y) + dim k (pull f Y (bot B)) = dim k Y
  faithful {A} {Y Z : Noise A} : (∀ x ∈ Y, x ∈ Z) → (∀ k, dim k Z ≤ dim k Y) → Y = Z
  plot_dim {A J} {k : I.Seq J → κ} {Y : I.Seq J → Noise A} : Internal k → Internal Y → Internal fun j => dim (k j) (Y j)

attribute [instance] FinModel.setLike FinModel.subgroup FinModel.plots

variable {I : Index} {κ : Type} [Plots I κ] {A B C : FinAb I} {T : Type*} [Plots I T]

namespace FinModel.Noise
variable {M : FinModel I κ}

instance : PartialOrder (M.Noise A) := .ofSetLike (M.Noise A) (M.E A)

def map (Y : M.Noise A) (f : A.Hom B) : M.Noise B := M.map f Y

def pull (Y : M.Noise A) (f : A.Hom B) (Z : M.Noise B) : M.Noise A := M.pull f Y Z

instance : Lattice (M.Noise A) where
  sup := M.sup
  inf := M.pull (.id A)
  le_sup_left _ Z x h := M.mem_sup.2 ⟨x, h, 0, zero_mem Z, add_zero x⟩
  le_sup_right Y _ x h := M.mem_sup.2 ⟨0, zero_mem Y, x, h, zero_add x⟩
  sup_le _ _ _ h k _ m := let ⟨_, a, _, b, e⟩ := M.mem_sup.1 m; e ▸ add_mem (h a) (k b)
  inf_le_left _ _ _ m := (M.mem_pull.1 m).1
  inf_le_right _ _ x m := M.hom_id x ▸ (M.mem_pull.1 m).2
  le_inf _ _ _ h k x m := M.mem_pull.2 ⟨h m, (M.hom_id x).symm ▸ k m⟩

instance : OrderBot (M.Noise A) where
  bot := M.bot A
  bot_le Y _ m := M.mem_bot m ▸ zero_mem Y

variable {Y Y' : M.Noise A} {Z Z' : M.Noise B} {f g : A.Hom B} {x : M.E A}

theorem le_iff : Y ≤ Y' ↔ ∀ x ∈ Y, x ∈ Y' := .rfl
@[ext] theorem ext (h : ∀ x, x ∈ Y ↔ x ∈ Y') : Y = Y' := SetLike.ext h
@[simp] theorem mem_bot : x ∈ (⊥ : M.Noise A) ↔ x = 0 := ⟨M.mem_bot, (· ▸ zero_mem _)⟩
@[simp] theorem mem_pull : x ∈ Y.pull f Z ↔ x ∈ Y ∧ f.app x ∈ Z := M.mem_pull
@[simp] theorem mem_inf : x ∈ Y ⊓ Y' ↔ x ∈ Y ∧ x ∈ Y' := mem_pull.trans (by simp)
@[simp] theorem mem_map {z} : z ∈ Y.map f ↔ ∃ y ∈ Y, f.app y = z := M.mem_map
theorem mem_sup : x ∈ Y ⊔ Y' ↔ ∃ y ∈ Y, ∃ z ∈ Y', y + z = x := M.mem_sup
theorem app_mem_map (f : A.Hom B) (h : x ∈ Y) : f.app x ∈ Y.map f := mem_map.2 ⟨x, h, rfl⟩
theorem map_le_iff : Y.map f ≤ Z ↔ ∀ x ∈ Y, f.app x ∈ Z := by simp [le_iff]
@[gcongr] theorem map_mono (h : Y ≤ Y') : Y.map f ≤ Y'.map f := map_le_iff.2 fun _ m => app_mem_map f (h m)
theorem map_map (g : B.Hom C) : (Y.map f).map g = Y.map (g.comp f) := by ext; simp
@[simp] theorem map_id : Y.map (.id A) = Y := by ext; simp
theorem map_congr (h : ∀ᶠ i in I.𝒰, ∀ a, f i a = g i a) : Y.map f = Y.map g := by ext; simp [Hom.app_congr h]

end FinModel.Noise

namespace Internal
variable {M : FinModel I κ} {Y Y' : T → M.Noise A} {Z : T → M.Noise B}

theorem fin_map' {f : T → A.Hom B} (h : Internal Y) (hf : Indexed f) : Internal fun x => (Y x).map (f x) :=
  .of_seq fun _ p => M.plot_map (hf.comp p) (h.comp p)
theorem fin_pull' {f : T → A.Hom B} (h : Internal Y) (hf : Indexed f) (k : Internal Z) : Internal fun x => (Y x).pull (f x) (Z x) :=
  .of_seq fun _ p => M.plot_pull (hf.comp p) (h.comp p) (k.comp p)
@[fun_prop] theorem fin_map (f : A.Hom B) (h : Internal Y) : Internal fun x => (Y x).map f := h.fin_map' (indexed_const f)
@[fun_prop] theorem fin_pull (f : A.Hom B) (h : Internal Y) (k : Internal Z) : Internal fun x => (Y x).pull f (Z x) :=
  h.fin_pull' (indexed_const f) k
@[fun_prop] theorem fin_sup (h : Internal Y) (k : Internal Y') : Internal fun x => Y x ⊔ Y' x :=
  .of_seq fun _ p => M.plot_sup (h.comp p) (k.comp p)
@[fun_prop] theorem fin_inf (h : Internal Y) (k : Internal Y') : Internal fun x => Y x ⊓ Y' x := h.fin_pull (.id A) k
@[fun_prop] theorem fin_dim {k : T → κ} (hk : Internal k) (h : Internal Y) : Internal fun x => M.dim (k x) (Y x) :=
  .of_seq fun _ p => M.plot_dim (hk.comp p) (h.comp p)

end Internal

structure BoxModel (I : Index) (κ : Type) [Plots I κ] extends FinModel I κ where
  ray {A : FinAb I} : (∀ i, A i) → I.K → Noise A
  ray_congr {A : FinAb I} {α α' : ∀ i, A i} (w) : (∀ᶠ i in I.𝒰, α i = α' i) → ray α w = ray α' w
  map_ray {A B : FinAb I} (f : A.Hom B) (α w) : map f (ray α w) = ray (fun i => f i (α i)) w
  ray_smul {A : FinAb I} (α : ∀ i, A i) {N : I.Z} {w w'} : w + N.size ≤ w' → ∀ x ∈ ray (fun i => N.out i • α i) w, x ∈ ray α w'
  ray_divide {A : FinAb I} (α : ∀ i, A i) {N : I.Z} (w) : N ≠ 0 →
    ∀ x ∈ ray α (w + N.size), x ∈ sup (ray (fun i => N.out i • α i) w) (ray α N.size)
  dim_ray {A : FinAb I} {α : ∀ i, A i} {w n} (k) : 0 ≤ w → I.IsTameRepresentative (fun i => Real.log (addOrderOf (α i)) / I.U i) n →
    dim k (ray α w) = min w n
  plot_ray {A : FinAb I} {J} {α : I.Seq J → ∀ i, A i} {w : I.Seq J → I.K} : Indexed α → Internal w →
    Internal fun j => ray (α j) (w j)

namespace Nullity
variable (S : Nullity I κ) [∀ A, Plots I (S.Obj A)]

structure HasFamilies : Prop where
  nonempty (A : FinAb I) : Nonempty (S.Obj A)
  prod {A B : FinAb I} {J} {Y : I.Seq J → S.Obj A} {Z : I.Seq J → S.Obj B} : Internal Y → Internal Z → Internal fun j => S.prod (Y j) (Z j)
  null {A : FinAb I} {J} {k : I.Seq J → κ} {Y : I.Seq J → S.Obj A} {H : I.Seq J → ∀ i, AddSubgroup (A i)} :
    Internal k → Internal Y → Indexed H → Internal fun j => S.null (k j) (Y j) (H j)
  pi {A : FinAb I} {J} (n) {Y : I.Seq J → I.N → S.Obj A} : (Internal fun x : I.Seq J × I.N => Y x.1 x.2) →
    ∃ P : I.Seq J → S.Obj (A.pow n), Internal P ∧ ∀ s, ∀ j < n, S.Mor (.eval A n j) (P s) (Y s j) ∧ S.Mor (.single A n j) (Y s j) (P s)

def Definable (A : FinAb I) : Type 1 := {X : AddSubgroup (S.E A) // S.Def X}

def Presented (X : T → AddSubgroup (S.E A)) : Prop := ∃ (B : FinAb I) (Y : T → S.Obj B) (H : T → ∀ i, AddSubgroup (B i))
  (f : T → B.Hom A), Internal Y ∧ Indexed H ∧ Indexed f ∧ ∀ j, X j = Probe.image ⟨Y j, H j⟩ (f j)

instance : SetLike (S.Definable A) (S.E A) := ⟨fun X => X.1, fun _ _ e => Subtype.ext (SetLike.coe_injective e)⟩

instance : AddSubgroupClass (S.Definable A) (S.E A) where
  zero_mem X := X.1.zero_mem
  add_mem {X} := X.1.add_mem
  neg_mem {X} := X.1.neg_mem

instance : Plots I (S.Definable A) where
  IsPlot X := S.Presented fun j => (X j).1
  const X := let ⟨P, f, e⟩ := def_iff.1 X.2; ⟨_, _, _, _, internal_const P.Y, indexed_const P.H, indexed_const f, fun _ => e⟩
  comp {_ _ _ q} φ h := fun ⟨_, _, _, _, a, b, c, e⟩ =>
    have k : Internal q := ((indexed_id.map φ).congr h).internal
    ⟨_, _, _, _, a.comp k, b.comp k, c.comp k, fun _ => e _⟩

variable {S}

theorem HasFamilies.exists_pi (h : S.HasFamilies) {J} (n) {X : I.Seq J → I.N → S.Definable A}
    (k : Internal fun x : I.Seq J × I.N => X x.1 x.2) : ∃ P : I.Seq J → S.Definable (A.pow n), Internal P ∧ ∀ s, ∀ j < n,
      (P s).1.map (S.elements.hom (.eval A n j)) ≤ (X s j).1 ∧ (X s j).1.map (S.elements.hom (.single A n j)) ≤ (P s).1 := by
  obtain ⟨B, Y, H, F, a, b, c, e⟩ := (k.comp (n.internal_pairs J)).isPlot
  obtain ⟨⟨K, b⟩, f, c⟩ := And.intro b.internal.isPlot c.internal.isPlot
  obtain ⟨P, p, m⟩ := h.pi n (Y := fun (s : I.Seq J) j => Y fun i => (s i, j.out i))
    (a.comp (internal_id.fst.indexed.pair internal_id.snd.indexedN).internal)
  let K' (i) (s : J i) : AddSubgroup (B.pow n i) := .pi .univ fun l => K i (s, l.1)
  let f' (i) (s : J i) : B.pow n i →+ A.pow n i := .mk' (fun x l => f i (s, l.1) (x l)) fun _ _ => by ext; simp
  refine ⟨fun s => ⟨Probe.image ⟨P s, fun i => K' i (s i)⟩ fun i => f' i (s i), def_iff.2 ⟨_, _, rfl⟩⟩,
    Plots.IsPlot.internal ⟨_, _, _, _, p, indexed_id.map K', indexed_id.map f', fun _ => rfl⟩, fun s j lt => ?_⟩
  have e : (X s (n.capped j.out)).1 = _ := e fun i => (s i, j.out i)
  rw [Index.N.capped_out lt] at e
  dsimp only
  rw [e, Probe.map_image, Probe.map_image]
  have ev := (Index.N.lt_iff_out.1 lt).and ((b fun i => (s i, j.out i)).and (c fun i => (s i, j.out i)))
  refine ⟨Probe.Lifts.image_le ⟨.eval B n j, ⟨(m s j lt).1, ?_⟩, ?_⟩, Probe.Lifts.image_le ⟨.single B n j, ⟨(m s j lt).2, ?_⟩, ?_⟩⟩ <;>
    refine ev.mono fun i ⟨lt, b, c⟩ z m => ?_ <;> dsimp only at m ⊢ <;> simp only [Hom.comp_apply, Hom.eval, Hom.single, lt, dite_true]
  · exact b ▸ m ⟨_, lt⟩ trivial
  · rw [c]; rfl
  · intro l _
    obtain rfl | ne := eq_or_ne l ⟨_, lt⟩
    · simpa [b] using m
    · simp [ne]
  · funext l
    obtain rfl | ne := eq_or_ne l ⟨_, lt⟩
    · simp [f', c]
    · simp [f', ne]

def HasFamilies.model (h : S.HasFamilies) : FinModel I κ where
  toFinElements := S.elements
  Noise := S.Definable
  bot A := ⟨⊥, let ⟨Y⟩ := h.nonempty A; by convert (def_sub Y).ker (.id A); ext; simp +contextual⟩
  sup X Y := ⟨_, X.2.sup Y.2⟩
  map f X := ⟨_, X.2.map f⟩
  pull f X Y := ⟨_, X.2.pull f Y.2⟩
  mem_bot := id
  mem_sup := AddSubgroup.mem_sup
  mem_map := .rfl
  mem_pull := .rfl
  app_eq_zero _ := app_eq_zero
  generic {_ _ _ _ f V Z _} _ m a k := And.right <| (V.2.pull (fun i => ∑ j, f i j) Z.2).mem_of_generic fun X d le y hy =>
    ⟨le (.id _) V.2 (by rwa [Hom.id_app]) ⟨y, hy, Hom.id_app y⟩, k ⟨X, d⟩ (fun j _ y => le _ Z.2 (a j) ⟨_, y, rfl⟩) y hy⟩
  plot_sup y z := by
    obtain ⟨⟨_, _, _, _, a, b, c, e⟩, _, _, _, _, a', b', c', e'⟩ := And.intro y.isPlot z.isPlot
    exact Plots.IsPlot.internal ⟨_, _, _, _, h.prod a a', b.map₂ b' fun _ => .prod, c.map₂ c' fun _ => .coprod,
      fun j => (congrArg₂ (· ⊔ ·) (e j) (e' j)).trans (Probe.image_coprod ..).symm⟩
  plot_map k y := by
    obtain ⟨_, _, _, _, a, b, c, e⟩ := y.isPlot
    exact Plots.IsPlot.internal ⟨_, _, _, _, a, b, k.map₂ c fun _ => .comp,
      fun j => (congrArg (AddSubgroup.map _) (e j)).trans (Probe.map_image ..)⟩
  plot_pull {_ _ _ f _ _} k y z := by
    obtain ⟨⟨B, _, _, _, a, b, c, e⟩, C, _, _, _, a', b', c', e'⟩ := And.intro y.isPlot z.isPlot
    exact Plots.IsPlot.internal ⟨B.prod C, _, _, _, h.prod a a',
      (b.pair b').map₂ (k.pair (c.pair c')) fun _ x y => x.1.prod x.2 ⊓ ((y.1.comp y.2.1).coprod y.2.2).ker,
      c.map fun i x => x.comp (.fst _ (C i)), fun j =>
      (congrArg₂ (fun X V => X ⊓ AddSubgroup.comap (S.elements.hom (f j)) V) (e j) (e' j)).trans (Probe.image_pull ..)⟩
  exists_pi n _ k := (h.exists_pi n k).imp fun _ => .imp_right fun k s j lt =>
    (k s j lt).imp AddSubgroup.map_le_iff_le_comap.1 AddSubgroup.map_le_iff_le_comap.1
  dim k X := S.dim k X.1
  dim_mono {_ Y Z} k le := Y.2.dim_mono Z.2 le k
  dim_map k f Y := Y.2.dim_map f k
  faithful {_ Y Z} le e := Subtype.ext (Y.2.eq_of_dim Z.2 le e)
  plot_dim {_ _ k _} hk y := by
    obtain ⟨_, _, _, _, a, b, c, e⟩ := y.isPlot
    exact ((h.null hk a b).sub (h.null hk a (b.map₂ c fun _ H f => H ⊓ f.ker))).congr fun j =>
      ((congrArg (S.dim (k j)) (e j)).trans (Probe.dim_image ..)).symm

def HasFamilies.selfPairedStateNoiseOfObj (h : S.HasFamilies) (Y : S.Obj A) : h.model.Noise A := ⟨_, def_sub Y⟩

namespace HasFamilies
variable (h : S.HasFamilies)

theorem mem_modelSubobject_prod_for_noise {Y : S.Obj A} {Z : S.Obj B} {x} :
    x ∈ h.selfPairedStateNoiseOfObj (S.prod Y Z) ↔ (Hom.fst A B).app x ∈ h.selfPairedStateNoiseOfObj Y ∧ (Hom.snd A B).app x ∈ h.selfPairedStateNoiseOfObj Z := mem_sub_prod
theorem noise_map_modelSubobject_le {f : A.Hom B} {Y Z} (k : S.Mor f Y Z) : (h.selfPairedStateNoiseOfObj Y).map f ≤ h.selfPairedStateNoiseOfObj Z :=
  FinModel.Noise.map_le_iff.2 fun _ => app_mem_sub k
theorem noise_dim_modelSubobject_eq_null (k) (Y : S.Obj A) : h.model.dim k (h.selfPairedStateNoiseOfObj Y) = S.null k Y fun _ => ⊤ := dim_sub k Y
theorem dim_ker (k) (Y : S.Obj A) (f : A.Hom B) : h.model.dim k ((h.selfPairedStateNoiseOfObj Y).pull f ⊥) = S.null k Y fun i => (f i).ker :=
  Nullity.dim_ker k Y f
@[fun_prop] theorem noise_internal_modelSubobject {Y : T → S.Obj A} (k : Internal Y) : Internal fun x => h.selfPairedStateNoiseOfObj (Y x) :=
  ⟨fun p => ⟨_, _, _, _, k.comp p.internal, indexed_const fun _ => ⊤, indexed_const (Hom.id A),
    fun _ => (Probe.image_id (P := ⟨_, _⟩)).symm⟩⟩

end HasFamilies
end Nullity
end FiniteCoverTheory.DivisibilityMarkings
