import Mathlib

namespace ArtinSoluble.R
open TensorProduct

structure T2 (A : Type) [CommRing A] where
  (C Z : Type)
  [addC : AddCommGroup C]
  [addZ : AddCommGroup Z]
  [modC : Module A C]
  [modZ : Module A Z]
  d : C →ₗ[A] Z

attribute [instance] T2.addC T2.addZ T2.modC T2.modZ

namespace T2
variable {A : Type} [CommRing A] {N N' N'' : T2 A}

structure Hom (N N' : T2 A) where
  c : N.C →ₗ[A] N'.C
  z : N.Z →ₗ[A] N'.Z
  comm : ∀ x, z (N.d x) = N'.d (c x)

theorem Hom.ext {f g : N.Hom N'} (hc : ∀ x, f.c x = g.c x) (hz : ∀ x, f.z x = g.z x) : f = g := by
  cases f; cases g; congr; exacts [LinearMap.ext hc, LinearMap.ext hz]

@[simps] def Hom.id (N : T2 A) : N.Hom N := ⟨.id, .id, fun _ => rfl⟩
@[simps] def Hom.comp (g : N'.Hom N'') (f : N.Hom N') : N.Hom N'' :=
  ⟨g.c ∘ₗ f.c, g.z ∘ₗ f.z, fun x => by simp [f.comm, g.comm]⟩

structure Hom.IsQuasiIso (f : N.Hom N') : Prop where
  inj : ∀ c, N.d c = 0 → f.c c = 0 → c = 0
  mid : ∀ z c', f.z z = N'.d c' → ∃ c, N.d c = z ∧ f.c c = c'
  surj : ∀ z', ∃ z c', f.z z = z' + N'.d c'

structure Res (N : T2 A) where
  (P0 P1 P2 : Type)
  [add0 : AddCommGroup P0]
  [add1 : AddCommGroup P1]
  [add2 : AddCommGroup P2]
  [mod0 : Module A P0]
  [mod1 : Module A P1]
  [mod2 : Module A P2]
  d0 : P0 →ₗ[A] P1
  d1 : P1 →ₗ[A] P2
  a1 : P1 →ₗ[A] N.C
  a2 : P2 →ₗ[A] N.Z
  dd : ∀ x, d1 (d0 x) = 0
  a1_d0 : ∀ x, a1 (d0 x) = 0
  comm : ∀ x, a2 (d1 x) = N.d (a1 x)
  inj : Function.Injective d0
  ex1 : ∀ x, d1 x = 0 → a1 x = 0 → ∃ y, d0 y = x
  ex2 : ∀ x c, a2 x = N.d c → ∃ y, d1 y = x ∧ a1 y = c
  surj : ∀ z, ∃ x c, a2 x = z + N.d c

attribute [instance] Res.add0 Res.add1 Res.add2 Res.mod0 Res.mod1 Res.mod2

structure Chain (P : N.Res) (X : N'.Res) where
  φ0 : P.P0 →ₗ[A] X.P0
  φ1 : P.P1 →ₗ[A] X.P1
  φ2 : P.P2 →ₗ[A] X.P2
  comm0 : ∀ x, X.d0 (φ0 x) = φ1 (P.d0 x)
  comm1 : ∀ x, X.d1 (φ1 x) = φ2 (P.d1 x)

structure Over (f : N.Hom N') (P : N.Res) (X : N'.Res) extends Chain P X where
  h : P.P2 →ₗ[A] N'.C
  e1 : ∀ x, X.a1 (φ1 x) = f.c (P.a1 x) + h (P.d1 x)
  e2 : ∀ x, X.a2 (φ2 x) = f.z (P.a2 x) + N'.d (h x)

variable {P : N.Res} {X : N'.Res} {Y : N''.Res} {f f' : N.Hom N'} {g : N'.Hom N''}

def Over.id (P : N.Res) : Over (.id N) P P :=
  ⟨⟨.id, .id, .id, fun _ => rfl, fun _ => rfl⟩, 0, by simp, by simp⟩

def Over.comp (ψ : Over g X Y) (φ : Over f P X) : Over (g.comp f) P Y where
  φ0 := ψ.φ0 ∘ₗ φ.φ0
  φ1 := ψ.φ1 ∘ₗ φ.φ1
  φ2 := ψ.φ2 ∘ₗ φ.φ2
  comm0 x := by simp [ψ.comm0, φ.comm0]
  comm1 x := by simp [ψ.comm1, φ.comm1]
  h := g.c ∘ₗ φ.h + ψ.h ∘ₗ φ.φ2
  e1 x := by simp [ψ.e1, φ.e1, φ.comm1, add_assoc]
  e2 x := by simp [ψ.e2, φ.e2, g.comm, add_assoc]

def ProjMod (u : A) (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∀ (V W : Type) [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] (π : V →ₗ[A] W) (f : M →ₗ[A] W),
    (∀ v : V, u • v = 0) → (∀ x, ∃ v, π v = f x) → ∃ g : M →ₗ[A] V, ∀ x, π (g x) = f x

theorem projMod (u : A) (M : Type) [AddCommGroup M] [Module A M] [Module.Projective A M] : ProjMod u M := by
  intro V W _ _ _ _ π f _ h
  obtain ⟨g, hg⟩ := Module.projective_lifting_property π.rangeRestrict (f.codRestrict _ h) π.surjective_rangeRestrict
  exact ⟨g, fun x => congrArg Subtype.val (LinearMap.congr_fun hg x)⟩

theorem exists_factor {M V W : Type} [AddCommGroup M] [Module A M] [AddCommGroup V] [Module A V] [AddCommGroup W]
    [Module A W] {π : V →ₗ[A] W} (hπ : Function.Injective π) (f : M →ₗ[A] W) (h : ∀ x, ∃ v, π v = f x) :
    ∃ g : M →ₗ[A] V, ∀ x, π (g x) = f x := by
  choose g hg using h
  exact ⟨⟨⟨g, fun _ _ => hπ (by simp [hg])⟩, fun _ _ => hπ (by simp [hg])⟩, hg⟩

theorem Over.nonempty_mod (f : N.Hom N') {u : A} (h1 : ProjMod u P.P1) (h2 : ProjMod u P.P2)
    (k1 : ∀ x : X.P1, u • x = 0) (k2 : ∀ x : X.P2, u • x = 0) (kC : ∀ x : N'.C, u • x = 0) :
    Nonempty (Over f P X) := by
  obtain ⟨s, hs⟩ := h2 _ _ (X.a2.coprod (-N'.d)) (f.z ∘ₗ P.a2) (fun v => Prod.ext (k2 _) (kC _)) fun x => by
    obtain ⟨y, c, h⟩ := X.surj (f.z (P.a2 x))
    exact ⟨(y, c), by simp [h]⟩
  have e2 x : X.a2 (s x).1 = f.z (P.a2 x) + N'.d (s x).2 := by
    simpa [add_neg_eq_iff_eq_add] using hs x
  obtain ⟨t, ht⟩ := h1 _ _ (X.d1.prod X.a1) (LinearMap.inr _ _ _ ∘ₗ f.c ∘ₗ P.a1 + s ∘ₗ P.d1) k1 fun x => by
    simpa [Prod.ext_iff] using X.ex2 (s (P.d1 x)).1 (f.c (P.a1 x) + (s (P.d1 x)).2) (by simp [e2, P.comm, f.comm])
  simp [Prod.ext_iff] at ht
  obtain ⟨r, hr⟩ := exists_factor X.inj (t ∘ₗ P.d0) fun x => X.ex1 _ (by simp [ht, P.dd]) (by simp [ht, P.dd, P.a1_d0])
  exact ⟨⟨r, t, LinearMap.fst _ _ _ ∘ₗ s, hr, fun x => (ht x).1⟩, LinearMap.snd _ _ _ ∘ₗ s, fun x => (ht x).2, e2⟩

noncomputable def Over.some (f : N.Hom N') (P : N.Res) (X : N'.Res) [Module.Projective A P.P1]
    [Module.Projective A P.P2] : Over f P X :=
  (Over.nonempty_mod f (projMod 0 _) (projMod 0 _) (by simp) (by simp) (by simp)).some

theorem Over.homotopic (φ : Over f P X) (ψ : Over f' P X) (hf : f = f') {u : A} (h2 : ProjMod u P.P2)
    (k1 : ∀ x : X.P1, u • x = 0) : ∃ (r : P.P1 →ₗ[A] X.P0) (t : P.P2 →ₗ[A] X.P1),
      φ.φ0 = ψ.φ0 + r ∘ₗ P.d0 ∧ φ.φ1 = ψ.φ1 + X.d0 ∘ₗ r + t ∘ₗ P.d1 := by
  subst hf
  obtain ⟨t, ht⟩ := h2 _ _ (X.d1.prod X.a1) ((φ.φ2 - ψ.φ2).prod (φ.h - ψ.h)) k1 fun x => by
    simpa using X.ex2 (φ.φ2 x - ψ.φ2 x) (φ.h x - ψ.h x) (by simp [Over.e2])
  simp at ht
  obtain ⟨r, hr⟩ := exists_factor X.inj (φ.φ1 - ψ.φ1 - t ∘ₗ P.d1) fun x =>
    X.ex1 _ (by simp [ht, Chain.comm1]) (by simp [ht, Over.e1])
  refine ⟨r, t, ?_, ?_⟩ <;> ext x
  · exact X.inj (by simp [hr, Chain.comm0, P.dd])
  · simp [hr]; abel

section coh
variable (E : Type) [AddCommGroup E] [Module A E]

theorem Res.d1_rTensor_d0_rTensor_eq_zero (P : N.Res) (x) : P.d1.rTensor E (P.d0.rTensor E x) = 0 := by
  induction x <;> simp [P.dd, *]
theorem Chain.d0_rTensor_comm (φ : Chain P X) (x) :
    X.d0.rTensor E (φ.φ0.rTensor E x) = φ.φ1.rTensor E (P.d0.rTensor E x) := by
  induction x <;> simp [φ.comm0, *]
theorem Chain.comm1_tensor (φ : Chain P X) (x) :
    X.d1.rTensor E (φ.φ1.rTensor E x) = φ.φ2.rTensor E (P.d1.rTensor E x) := by
  induction x <;> simp [φ.comm1, *]

noncomputable def Res.H (P : N.Res) (i : Bool) (E : Type) [AddCommGroup E] [Module A E] : ModuleCat.{0} A :=
  match i with
  | false => .of A (LinearMap.ker (P.d0.rTensor E))
  | true => .of A (LinearMap.ker (P.d1.rTensor E) ⧸
      (LinearMap.range (P.d0.rTensor E)).comap (LinearMap.ker (P.d1.rTensor E)).subtype)

noncomputable def Res.cl0 (P : N.Res) : LinearMap.ker (P.d0.rTensor E) ≃ₗ[A] P.H false E := LinearEquiv.refl _ _
noncomputable def Res.cl1 (P : N.Res) : LinearMap.ker (P.d1.rTensor E) →ₗ[A] P.H true E := Submodule.mkQ _

theorem Res.cl1_surjective (P : N.Res) : Function.Surjective (P.cl1 E) := Submodule.mkQ_surjective _
theorem Res.cl1_eq_zero_iff (P : N.Res) (x) : P.cl1 E x = 0 ↔ ∃ y, P.d0.rTensor E y = x.1 :=
  Submodule.Quotient.mk_eq_zero _
theorem Res.cl1_eq_iff (P : N.Res) (x x') : P.cl1 E x = P.cl1 E x' ↔ ∃ y, P.d0.rTensor E y = x.1 - x'.1 :=
  Submodule.Quotient.eq _

noncomputable def Chain.z0 (φ : Chain P X) : LinearMap.ker (P.d0.rTensor E) →ₗ[A] LinearMap.ker (X.d0.rTensor E) :=
  (φ.φ0.rTensor E).restrict fun x (hx : _ = _) => by simp [φ.d0_rTensor_comm E, hx]
noncomputable def Chain.z1 (φ : Chain P X) : LinearMap.ker (P.d1.rTensor E) →ₗ[A] LinearMap.ker (X.d1.rTensor E) :=
  (φ.φ1.rTensor E).restrict fun x (hx : _ = _) => by simp [φ.comm1_tensor E, hx]
@[simp] theorem Chain.z0_val (φ : Chain P X) (x) : (φ.z0 E x).1 = φ.φ0.rTensor E x.1 := rfl
@[simp] theorem Chain.z1_val (φ : Chain P X) (x) : (φ.z1 E x).1 = φ.φ1.rTensor E x.1 := rfl

noncomputable def Chain.H (φ : Chain P X) (i : Bool) (E : Type) [AddCommGroup E] [Module A E] :
    P.H i E →ₗ[A] X.H i E :=
  match i with
  | false => φ.z0 E
  | true => Submodule.mapQ _ _ (φ.z1 E) fun x ⟨y, hy⟩ => ⟨φ.φ0.rTensor E y, by simp [φ.d0_rTensor_comm E, hy]⟩

@[simp] theorem Chain.cohomologyMap_cl0 (φ : Chain P X) (x) : φ.H false E (P.cl0 E x) = X.cl0 E (φ.z0 E x) := rfl
@[simp] theorem Chain.cohomologyMap_cl1 (φ : Chain P X) (x) : φ.H true E (P.cl1 E x) = X.cl1 E (φ.z1 E x) := rfl

variable {E} {i : Bool}

@[elab_as_elim] theorem Res.H.ind {motive : ∀ i, P.H i E → Prop} (h0 : ∀ x, motive false (P.cl0 E x))
    (h1 : ∀ x, motive true (P.cl1 E x)) : ∀ i x, motive i x
  | false => h0
  | true => (P.cl1_surjective E).forall.2 h1

theorem Over.H_id (x : P.H i E) : (Over.id P).H i E x = x := by
  induction i, x using Res.H.ind <;> simp only [Chain.cohomologyMap_cl0, Chain.cohomologyMap_cl1] <;> congr 1 <;> ext <;> simp [Over.id]

theorem Over.H_comp (ψ : Over g X Y) (φ : Over f P X) (x : P.H i E) :
    (ψ.comp φ).H i E x = ψ.H i E (φ.H i E x) := by
  induction i, x using Res.H.ind <;> simp only [Chain.cohomologyMap_cl0, Chain.cohomologyMap_cl1] <;> congr 1 <;> ext <;>
    simp [Over.comp, LinearMap.rTensor_comp]

theorem Over.H_unique_mod (φ : Over f P X) (ψ : Over f' P X) (hf : f = f') {u : A} (h2 : ProjMod u P.P2)
    (k1 : ∀ x : X.P1, u • x = 0) (x : P.H i E) : φ.H i E x = ψ.H i E x := by
  obtain ⟨r, t, e0, e1⟩ := φ.homotopic ψ hf h2 k1
  induction i, x using Res.H.ind with
  | h0 x => simp only [Chain.cohomologyMap_cl0]; congr 1; ext; simp [e0, LinearMap.rTensor_comp]
  | h1 x => exact (X.cl1_eq_iff E _ _).2 ⟨r.rTensor E x, by simp [e1, LinearMap.rTensor_comp]⟩

theorem Over.H_unique [Module.Projective A P.P2] (φ : Over f P X) (ψ : Over f' P X) (hf : f = f') (x : P.H i E) :
    φ.H i E x = ψ.H i E x := φ.H_unique_mod ψ hf (projMod 0 _) (by simp) x

end coh

theorem exists_free (N : T2 A) : ∃ P : N.Res, Module.Projective A P.P1 ∧ Module.Projective A P.P2 := by
  let a2 : (N.Z →₀ A) →ₗ[A] N.Z := Finsupp.linearCombination A id
  let I := {x : (N.Z →₀ A) × N.C // a2 x.1 = N.d x.2}
  let d1 : (I →₀ A) →ₗ[A] N.Z →₀ A := Finsupp.linearCombination A fun x => x.1.1
  let a1 : (I →₀ A) →ₗ[A] N.C := Finsupp.linearCombination A fun x => x.1.2
  have h : a2 ∘ₗ d1 = N.d ∘ₗ a1 := by ext x; simpa [d1, a1] using x.2
  exact ⟨{ P0 := ↥(LinearMap.ker d1 ⊓ LinearMap.ker a1), P1 := I →₀ A, P2 := N.Z →₀ A, d0 := Submodule.subtype _, d1, a1, a2
           dd := fun x => x.2.1, a1_d0 := fun x => x.2.2, comm := LinearMap.congr_fun h, inj := Subtype.val_injective
           ex1 := fun x h1 h2 => ⟨⟨x, h1, h2⟩, rfl⟩
           ex2 := fun x c h => ⟨.single ⟨(x, c), h⟩ 1, by simp [d1, a1]⟩
           surj := fun z => ⟨.single z 1, 0, by simp [a2]⟩ },
    (inferInstance : Module.Projective A (I →₀ A)), (inferInstance : Module.Projective A (N.Z →₀ A))⟩

noncomputable def free (N : T2 A) : N.Res := N.exists_free.choose
instance : Module.Projective A N.free.P1 := N.exists_free.choose_spec.1
instance : Module.Projective A N.free.P2 := N.exists_free.choose_spec.2

structure Fn (A : Type) [CommRing A] where
  obj : T2 A → Type
  [add : ∀ N, AddCommGroup (obj N)]
  [mod : ∀ N, Module A (obj N)]
  map : ∀ {N N' : T2 A}, N.Hom N' → obj N →ₗ[A] obj N'
  map_id : ∀ {N} (x : obj N), map (.id N) x = x
  map_map : ∀ {N N' N'' : T2 A} (g : N'.Hom N'') (f : N.Hom N') (x), map g (map f x) = map (g.comp f) x

attribute [instance] Fn.add Fn.mod

variable (i : Bool) (E : Type) [AddCommGroup E] [Module A E]

variable (A) in
noncomputable def tor : Fn A where
  obj N := N.free.H i E
  map f := (Over.some f _ _).H i E
  map_id x := (Over.H_unique _ (.id _) rfl x).trans (Over.H_id x)
  map_map _ _ x := (Over.H_comp _ _ x).symm.trans (Over.H_unique _ _ rfl x)

noncomputable def Res.cmp (P : N.Res) : (tor A i E).obj N →ₗ[A] P.H i E := (Over.some (.id N) N.free P).H i E

variable {i E}

theorem Over.H_cmp (φ : Over f P X) (x : (tor A i E).obj N) :
    φ.H i E (P.cmp i E x) = X.cmp i E ((tor A i E).map f x) :=
  (Over.H_comp φ (Over.some (.id N) N.free P) x).symm.trans
    ((Over.H_unique _ _ rfl x).trans (Over.H_comp (Over.some (.id N') N'.free X) (Over.some f N.free _) x))

end T2
end ArtinSoluble.R
