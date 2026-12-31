import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Defs

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Function Orders

variable {G G' ι : Type} {V V' : Values} {S T : Set G} {X Y Z : Ops G V} {y : FreeRing G} {f g : X.M →ₗ[V.R] Y.M}

namespace System

variable (p q : System G)

abbrev map (y : FreeRing G) : System G := ⟨(y * p.a ·), p.b⟩
abbrev sup : System G := ⟨Sum.elim p.a q.a, Sum.elim (fun k => Sum.elim (p.b k) 0) fun k => Sum.elim 0 (q.b k)⟩

abbrev inf (y : FreeRing G) : System G := ⟨Sum.elim p.a 0, fun k : Option _ => k.elim (Sum.elim (y * p.a ·) (-q.a)) (p.sup q).b⟩

abbrev subst (φ : FreeRing G →+* FreeRing G') : System G' := ⟨(φ <| p.a ·), fun k i => φ (p.b k i)⟩

end System

namespace Ops

@[simp] theorem act_of (g : G) : X.act (.of g) = X.op g := FreeRing.lift_of ..

theorem mem_solved {p : System G} {v} : v ∈ X.solved p ↔ ∃ x : p.ι → X.M, (∀ k, ∑ i, X.act (p.b k i) (x i) = 0) ∧ ∑ i, X.act (p.a i) (x i) = v := by
  simp [solved, row]

@[simp] theorem solved_image : X.solved (.image y) = (X.act y).range := by
  ext; simp [mem_solved, (Equiv.funUnique Unit X.M).symm.surjective.exists]

theorem type_image : X.type (.image y) = X.space.dim (X.act y).range := by simp [type]

@[simp] theorem type_one : X.type (.image 1) = X.space.len := by simp [type, Module.End.one_eq_id]

theorem solved_map (p : System G) : X.solved (p.map y) = (X.solved p).map (X.act y) := by
  ext; simp [mem_solved]

theorem exists_elim {α β γ : Type} {P : (α ⊕ β → γ) → Prop} : (∃ x, P x) ↔ ∃ a b, P (Sum.elim a b) :=
  (Equiv.sumArrowEquivProdArrow ..).symm.surjective.exists.trans Prod.exists

theorem solved_sup (p q : System G) : X.solved (p.sup q) = X.solved p ⊔ X.solved q := by
  ext; simp [mem_solved, Submodule.mem_sup, exists_elim, and_assoc]

theorem solved_inf (p q : System G) : X.solved (p.inf q y) = X.solved p ⊓ (X.solved q).comap (X.act y) := by
  ext v
  simp only [Submodule.mem_inf, Submodule.mem_comap, mem_solved, exists_elim]
  constructor
  · rintro ⟨a, b, h, rfl⟩
    exact ⟨⟨a, fun k => by simpa using h (some (.inl k)), by simp⟩, b, fun k => by simpa using h (some (.inr k)), .symm (by simpa [add_neg_eq_zero] using h none)⟩
  · rintro ⟨⟨a, h, rfl⟩, b, k, e⟩
    exact ⟨a, b, by rintro (_ | _ | _) <;> simp [h, k, e], by simp⟩

theorem exists_system {U : Formula G} (h : Made S U) : ∃ p, ∀ ⦃V⦄ (X : Ops G V), U X.tuple = X.solved p := by
  induction h with
  | bot => exact ⟨.image 0, by simp⟩
  | top => exact ⟨.image 1, by simp [Module.End.one_eq_id]⟩
  | sup _ _ a b => obtain ⟨⟨p, a⟩, q, b⟩ := And.intro a b; exact ⟨p.sup q, by simp [solved_sup, a, b]⟩
  | inf _ _ a b => obtain ⟨⟨p, a⟩, q, b⟩ := And.intro a b; exact ⟨p.inf q 1, fun _ _ => by rw [solved_inf]; simp [a, b, Module.End.one_eq_id]⟩
  | @map _ y _ _ a => obtain ⟨p, a⟩ := a; exact ⟨p.map y, by simp [solved_map, Formula.map, a]⟩
  | @comap _ y _ _ a => obtain ⟨p, a⟩ := a; exact ⟨.inf (.image 1) p y, fun _ _ => by rw [solved_inf]; simp [Formula.comap, a, Module.End.one_eq_id]⟩

theorem type_subst (X : Ops G V) {ω : G' → Module.End V.R X.M} (φ : G' → FreeRing G) (h : ∀ g, X.act (φ g) = ω g) (p) :
    type ⟨_, ω⟩ p = X.type (p.subst (FreeRing.lift φ)) := by
  have e (a) : act ⟨_, ω⟩ a = X.act (FreeRing.lift φ a) := congr($(FreeRing.hom_ext (f := act ⟨_, ω⟩) (g := X.act.comp (FreeRing.lift φ)) (by simp [h])) a)
  simp only [type, solved, row, e]

namespace IsHom

theorem mono (h : X.IsHom Y S f) (l : T ⊆ S := by exact Set.subset_univ _) : X.IsHom Y T f := fun g m => h g (l m)
theorem zero : X.IsHom Y S 0 := by simp [IsHom]
theorem one : X.IsHom X S 1 := fun _ _ _ => rfl
theorem add (h : X.IsHom Y S f) (k : X.IsHom Y S g) : X.IsHom Y S (f + g) := fun a m v => by simp [h a m, k a m]
theorem comp {g} (k : Y.IsHom Z S g) (h : X.IsHom Y S f) : X.IsHom Z S (g ∘ₗ f) := fun a m v => by simp [h a m, k a m]

theorem act_of_mem (h : X.IsHom Y S f) (m : y ∈ polys S) (v) : f (X.act y v) = Y.act y (f v) := by
  induction m using Subring.closure_induction generalizing v with
  | mem _ m => obtain ⟨g, m, rfl⟩ := m; simpa using h g m v
  | _ => simp [*]

theorem act (h : X.IsHom Y .univ f) (y v) : f (X.act y v) = Y.act y (f v) := by
  induction y generalizing v with
  | of g => simpa using h g trivial v
  | _ => simp [*]

theorem solved_le (h : X.IsHom Y .univ f) (p) : (X.solved p).map f ≤ Y.solved p := by
  rintro _ ⟨v, m, rfl⟩
  obtain ⟨x, z, rfl⟩ := mem_solved.1 m
  exact mem_solved.2 ⟨(f <| x ·), fun k => by simpa [h.act] using congr(f $(z k)), by simp [h.act]⟩

end IsHom

structure Like (Y : Ops G V') (r : ℝ) (X : Ops G V) : Prop where
  type : Y.type = r • X.type
  zero (y : FreeRing G) : X.act y = 0 → Y.act y = 0

theorem Like.len {Y : Ops G V'} {r} (h : Y.Like r X) : Y.space.len = r * X.space.len := by simpa using congrFun h.type (.image 1)

def Stable (X : Ops G V) (U : Submodule V.R X.M) : Prop := ∀ g, ∀ v ∈ U, X.op g v ∈ U

variable {U U' : Submodule V.R X.M}

theorem stable_int (W : Mod ℤ V) (U) : W.Stable U := fun a _ m => by simpa using zsmul_mem m a

abbrev Stable.sub (h : X.Stable U) : Ops G V := ⟨(stable_int X.space U).sub, fun g => (X.op g).restrict (h g)⟩
abbrev Stable.quot (h : X.Stable U) : Ops G V := ⟨(stable_int X.space U).quot, fun g => U.mapQ U (X.op g) (h g)⟩

theorem Stable.subtype (h : X.Stable U) : h.sub.IsHom X S U.subtype := fun _ _ _ => rfl
theorem Stable.mkQ (h : X.Stable U) : X.IsHom h.quot S U.mkQ := fun _ _ _ => rfl
theorem Stable.top : X.Stable ⊤ := fun _ _ => id
theorem Stable.bot : X.Stable ⊥ := by simp [Stable]
theorem Stable.inf (h : X.Stable U) (k : X.Stable U') : X.Stable (U ⊓ U') := fun g v m => ⟨h g v m.1, k g v m.2⟩

theorem Stable.sup (h : X.Stable U) (k : X.Stable U') : X.Stable (U ⊔ U') := fun g =>
  show U ⊔ U' ≤ (U ⊔ U').comap (X.op g) from sup_le (fun v m => Submodule.mem_sup_left (h g v m)) fun v m => Submodule.mem_sup_right (k g v m)

theorem Stable.map (h : X.Stable U) (k : X.IsHom Y .univ f) : Y.Stable (U.map f) := by
  rintro g _ ⟨v, m, rfl⟩; exact ⟨_, h g v m, k g trivial v⟩

theorem Stable.comap {U} (h : Y.Stable U) (k : X.IsHom Y .univ f) : X.Stable (U.comap f) := fun g v m => by
  rw [Submodule.mem_comap, k g trivial]; exact h g _ m

abbrev Stable.piece (h : X.Stable U) (k : X.Stable U') : Ops G V := (h.map k.mkQ).sub

theorem IsHom.corank_eq (h : X.IsHom Y .univ f) (s : Surjective f) (y) :
    Y.space.len - Y.space.dim (Y.act y).range = X.space.len - X.space.dim (f.ker ⊔ (X.act y).range) :=
  Mod.corank_of_onto (B := X.tuple.X) (Q := Y.tuple.X) f s h.act y

theorem IsHom.corank_le (h : X.IsHom Y .univ f) (y) :
    Y.space.dim f.range - Y.space.dim (f.range.map (Y.act y)) ≤ X.space.len - X.space.dim (X.act y).range := by
  rw [← LinearMap.range_comp, show Y.act y ∘ₗ f = f ∘ₗ X.act y from LinearMap.ext fun v => (h.act y v).symm, LinearMap.range_comp, ← Submodule.map_top f,
    Mod.dim_map, Mod.dim_map, Mod.dim_top]
  linarith [X.space.dim_mono (inf_le_inf_right f.ker (le_top (a := (X.act y).range)))]

end Ops

namespace Layout.Valid

variable {A B : Type} {L : Layout G A B} {U : Submodule V.R X.M}

theorem like {Y : Ops G V'} {r} (v : L.Valid X) (h : Y.Like r X) : L.Valid Y := fun m g n a =>
  sub_eq_zero.1 <| by simpa using h.zero (.of g * .of (L.arr m a) - .of (L.arr m a) * .of g) (by simp [(v m g n a).eq])

theorem sub (v : L.Valid X) (h : X.Stable U) : L.Valid h.sub := fun m g n a => LinearMap.ext fun x => Subtype.ext congr($((v m g n a).eq) x)

theorem quot (v : L.Valid X) (h : X.Stable U) : L.Valid h.quot := fun m g n a =>
  LinearMap.ext <| U.mkQ_surjective.forall.2 fun x => congr(U.mkQ ($((v m g n a).eq) x))

end Layout.Valid

end FormsAsCovers.Summit.Far.Words
