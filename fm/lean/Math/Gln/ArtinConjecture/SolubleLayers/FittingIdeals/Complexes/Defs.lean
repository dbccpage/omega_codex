import Mathlib

namespace ArtinSoluble.R
open TensorProduct

structure Sys (A : Type) [CommRing A] (G : Type) [Group G] (ι : Type) [Preorder ι] where
  obj : ι → Type
  [add : ∀ L, AddCommGroup (obj L)]
  [mod : ∀ L, Module A (obj L)]
  ρ : ∀ L, Representation A G (obj L)
  res : ∀ {L L'}, L ≤ L' → obj L →ₗ[A] obj L'
  res_refl : ∀ {L} (x : obj L), res le_rfl x = x
  res_res : ∀ {L L' L''} (h : L ≤ L') (h' : L' ≤ L'') (x : obj L), res h' (res h x) = res (h.trans h') x
  res_ρ : ∀ {L L'} (h : L ≤ L') (g : G) (x : obj L), res h (ρ L g x) = ρ L' g (res h x)

attribute [instance] Sys.add Sys.mod

variable {A : Type} [CommRing A] {G : Type} [Group G] {ι : Type} [Preorder ι]

namespace Sys

structure Hom (M N : Sys A G ι) where
  app : ∀ L, M.obj L →ₗ[A] N.obj L
  app_res : ∀ {L L'} (h : L ≤ L') (x : M.obj L), app L' (M.res h x) = N.res h (app L x)
  app_ρ : ∀ {L} (g : G) (x : M.obj L), app L (M.ρ L g x) = N.ρ L g (app L x)

@[reducible] noncomputable def tensor (M : Sys A G ι) (E : Type) [AddCommGroup E] [Module A E] : Sys A G ι where
  obj L := M.obj L ⊗[A] E
  ρ L :=
    { toFun := fun g => (M.ρ L g).rTensor E
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  res h := (M.res h).rTensor E
  res_refl x := by induction x <;> simp [M.res_refl, *]
  res_res h h' x := by induction x <;> simp [M.res_res, *]
  res_ρ h g x := by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    induction x <;> simp [M.res_ρ, *]

@[reducible] noncomputable def Hom.tensor {M N : Sys A G ι} (f : M.Hom N) (E : Type) [AddCommGroup E] [Module A E] :
    (M.tensor E).Hom (N.tensor E) where
  app L := (f.app L).rTensor E
  app_res h x := by
    dsimp only
    induction x using TensorProduct.induction_on <;> simp [f.app_res, *]
  app_ρ g x := by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    induction x using TensorProduct.induction_on <;> simp [f.app_ρ, *]

@[reducible] def Hom.ker {M N : Sys A G ι} (f : M.Hom N) : Sys A G ι where
  obj L := LinearMap.ker (f.app L)
  ρ L :=
    { toFun := fun g => (M.ρ L g).restrict fun x (hx : f.app L x = 0) => by simp [f.app_ρ, hx]
      map_one' := by ext; simp
      map_mul' := fun a b => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun ((M.ρ L).map_mul a b) x.1) }
  res {L _} h := (M.res h).restrict fun x (hx : f.app L x = 0) => by simp [f.app_res, hx]
  res_refl x := Subtype.ext (M.res_refl x.1)
  res_res h h' x := Subtype.ext (M.res_res h h' x.1)
  res_ρ h g x := Subtype.ext (M.res_ρ h g x.1)

end Sys

structure Cplx (A : Type) [CommRing A] (G : Type) [Group G] (ι : Type) [Preorder ι] where
  (C0 C1 C2 : Sys A G ι)
  d0 : C0.Hom C1
  d1 : C1.Hom C2
  dd : ∀ {L} (x : C0.obj L), d1.app L (d0.app L x) = 0

namespace Cplx

structure Hom (X Y : Cplx A G ι) where
  f0 : X.C0.Hom Y.C0
  f1 : X.C1.Hom Y.C1
  f2 : X.C2.Hom Y.C2
  comm0 : ∀ {L} (x : X.C0.obj L), Y.d0.app L (f0.app L x) = f1.app L (X.d0.app L x)
  comm1 : ∀ {L} (x : X.C1.obj L), Y.d1.app L (f1.app L x) = f2.app L (X.d1.app L x)

@[reducible] noncomputable def tensor (X : Cplx A G ι) (E : Type) [AddCommGroup E] [Module A E] : Cplx A G ι where
  C0 := X.C0.tensor E
  C1 := X.C1.tensor E
  C2 := X.C2.tensor E
  d0 := X.d0.tensor E
  d1 := X.d1.tensor E
  dd x := by
    dsimp only
    induction x using TensorProduct.induction_on <;> simp [X.dd, *]

@[reducible] noncomputable def Hom.tensor {X Y : Cplx A G ι} (f : X.Hom Y) (E : Type) [AddCommGroup E] [Module A E] :
    (X.tensor E).Hom (Y.tensor E) where
  f0 := f.f0.tensor E
  f1 := f.f1.tensor E
  f2 := f.f2.tensor E
  comm0 x := by
    dsimp only
    induction x using TensorProduct.induction_on <;> simp [f.comm0, *]
  comm1 x := by
    dsimp only
    induction x using TensorProduct.induction_on <;> simp [f.comm1, *]

def Hom.z0 {X Y : Cplx A G ι} (f : X.Hom Y) : X.d0.ker.Hom Y.d0.ker where
  app L := (f.f0.app L).restrict fun x (hx : X.d0.app L x = 0) => by simp [f.comm0, hx]
  app_res h x := Subtype.ext (f.f0.app_res h x.1)
  app_ρ g x := Subtype.ext (f.f0.app_ρ g x.1)

def Hom.z1 {X Y : Cplx A G ι} (f : X.Hom Y) : X.d1.ker.Hom Y.d1.ker where
  app L := (f.f1.app L).restrict fun x (hx : X.d1.app L x = 0) => by simp [f.comm1, hx]
  app_res h x := Subtype.ext (f.f1.app_res h x.1)
  app_ρ g x := Subtype.ext (f.f1.app_ρ g x.1)

end Cplx

structure Frame (G : Type) [Group G] where
  ι : Type
  [ord : Preorder ι]
  grp : ι → Subgroup G
  Bot : ι → ι → Prop
  M : Subgroup G
  Lam : ι → G → G → Prop
  tame : Set G
  Pl : Type
  [act : MulAction G Pl]
  strict : Bool → Set Pl

attribute [instance] Frame.ord Frame.act

variable (F : Frame G)

structure Sys.Descends (M : Sys A G F.ι) : Prop where
  inj : ∀ {B L} (h : B ≤ L), F.Bot B L → Function.Injective (M.res h)
  inv : ∀ {B L} (h : B ≤ L), F.Bot B L → ∀ x : M.obj L, (∀ g ∈ F.grp B, M.ρ L g x = x) → ∃ y, M.res h y = x
  h1 : ∀ {B L}, F.Bot B L → ∀ c : G → M.obj L, (∀ g ∈ F.grp L, c g = 0) →
    (∀ g ∈ F.grp B, ∀ h ∈ F.grp B, c (g * h) = c g + M.ρ L g (c h)) → ∃ x, ∀ g ∈ F.grp B, c g = M.ρ L g x - x

structure Sys.Good (𝔫 : Ideal A) (M : Sys A G F.ι) : Prop where
  flat : ∀ L, Module.Flat A (M.obj L)
  fix : ∀ L, ∀ g ∈ F.grp L, ∀ x, M.ρ L g x = x
  descends : ∀ (E : Type) [AddCommGroup E] [Module A E], Module.IsTorsionBySet A E 𝔫 → (M.tensor E).Descends F

structure Cplx.Good (𝔫 : Ideal A) (X : Cplx A G F.ι) : Prop where
  g0 : X.C0.Good F 𝔫
  g1 : X.C1.Good F 𝔫
  g2 : X.C2.Good F 𝔫
  span : ∀ {B}, F.Bot B B → ∀ (E : Type) [AddCommGroup E] [Module A E], Module.IsTorsionBySet A E 𝔫 →
    LinearMap.ker ((X.d1.app B).rTensor E) ≤ ⨆ φ : (A ⧸ 𝔫) →ₗ[A] E,
      (LinearMap.ker ((X.d1.app B).rTensor (A ⧸ 𝔫))).map (φ.lTensor _)

structure Sys.Exact {M N P : Sys A G ι} (f : M.Hom N) (g : N.Hom P) : Prop where
  inj : ∀ L, Function.Injective (f.app L)
  exact : ∀ L, Function.Exact (f.app L) (g.app L)
  surj : ∀ L, Function.Surjective (g.app L)

structure Realises (Z : Sys A G F.ι) (null : ∀ B, Z.obj B → Prop) (k : Type) [AddCommGroup k] [Module A k]
    {Ω : Type} (act : G → Ω → Ω) (dom : F.ι → Ω → Prop) (ok : F.ι → (Ω → k) → Prop) where
  j : ∀ B, Z.obj B →ₗ[A] Ω → k
  condition_apply_j : ∀ {B}, F.Bot B B → ∀ x, ok B (j B x)
  surj : ∀ {B}, F.Bot B B → ∀ f, ok B f → ∃ x, ∀ ω, dom B ω → j B x ω = f ω
  null_iff : ∀ {B}, F.Bot B B → ∀ x, null B x ↔ ∀ ω, dom B ω → j B x ω = 0
  j_res : ∀ {B B'} (h : B ≤ B'), F.Bot B B → F.Bot B' B' → ∀ x ω, dom B' ω → j B' (Z.res h x) ω = j B x ω
  j_ρ : ∀ {B}, F.Bot B B → ∀ g ∈ F.M, ∀ g', F.Lam B g g' → ∀ x ω, dom B ω → j B (Z.ρ B g' x) (act g ω) = j B x ω

variable [TopologicalSpace G]

structure IsCharOn {k : Type} [AddCommGroup k] (H : Subgroup G) (f : G → k) : Prop where
  mul : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g + f h
  smooth : ∃ U ∈ nhds (1 : G), ∀ g ∈ H, g ∈ U → f g = 0

namespace Frame
variable {k : Type} [AddCommGroup k]

def IsH1 (B : F.ι) (f : G → k) : Prop :=
  IsCharOn (F.grp B ⊓ F.M) f ∧ ∀ g ∈ F.grp B ⊓ F.M, g ∈ F.tame → f g = 0

def IsLoc0 (t : Bool) (B : F.ι) (f : F.Pl → k) : Prop :=
  ∀ v ∈ F.strict t, ∀ g ∈ F.grp B ⊓ F.M, f (g • v) = f v

def LocDom (t : Bool) (B : F.ι) (ω : F.Pl × G) : Prop :=
  ω.1 ∈ F.strict t ∧ ω.2 ∈ MulAction.stabilizer G ω.1 ⊓ (F.grp B ⊓ F.M)

def IsLoc1 (t : Bool) (B : F.ι) (f : F.Pl × G → k) : Prop :=
  (∀ v ∈ F.strict t, IsCharOn (MulAction.stabilizer G v ⊓ (F.grp B ⊓ F.M)) fun x => f (v, x)) ∧
    ∀ ω, F.LocDom t B ω → ∀ g ∈ F.grp B ⊓ F.M, f (g • ω.1, g * ω.2 * g⁻¹) = f ω

end Frame

structure GlobalTruth (X : Cplx A G F.ι) (k : Type) [AddCommGroup k] [Module A k] where
  t0 : Realises F X.d0.ker (fun _ x => x = 0) k (fun _ (ω : Unit) => ω) (fun _ _ => True) (fun _ _ => True)
  t1 : Realises F X.d1.ker (fun B x => ∃ y, X.d0.app B y = x.1) k (fun g x => g * x * g⁻¹)
    (fun B x => x ∈ F.grp B ⊓ F.M) F.IsH1

structure LocalTruth (t : Bool) {X Y : Cplx A G F.ι} (loc : X.Hom Y) {k : Type} [AddCommGroup k] [Module A k]
    (T : GlobalTruth F X k) where
  t0 : Realises F Y.d0.ker (fun _ x => x = 0) k (fun g v => g • v) (fun _ v => v ∈ F.strict t) (F.IsLoc0 t)
  t1 : Realises F Y.d1.ker (fun B x => ∃ y, Y.d0.app B y = x.1) k (fun g ω => (g • ω.1, g * ω.2 * g⁻¹))
    (F.LocDom t) (F.IsLoc1 t)
  loc0 : ∀ {B}, F.Bot B B → ∀ x, ∀ v ∈ F.strict t, t0.j B (loc.z0.app B x) v = T.t0.j B x ()
  loc1 : ∀ {B}, F.Bot B B → ∀ x ω, F.LocDom t B ω → t1.j B (loc.z1.app B x) ω = T.t1.j B x ω.2

structure Cplx.Matrix (S : Cplx A G ι) (L : ι) where
  (n1 n2 : ℕ)
  d : (Fin n1 → A) →ₗ[A] (Fin n2 → A)
  a1 : (Fin n1 → A) →ₗ[A] S.C1.obj L
  a2 : (Fin n2 → A) →ₗ[A] S.C2.obj L
  comm : ∀ x, S.d1.app L (a1 x) = a2 (d x)
  inj : ∀ (E : Type) [AddCommGroup E] [Module A E] x y, d.rTensor E x = 0 →
    a1.rTensor E x = (S.d0.app L).rTensor E y → x = 0 ∧ y = 0
  surj : ∀ (E : Type) [AddCommGroup E] [Module A E] z, (S.d1.app L).rTensor E z = 0 →
    ∃ x y, d.rTensor E x = 0 ∧ z = a1.rTensor E x + (S.d0.app L).rTensor E y
  g1 : G → Module.End A (Fin n1 → A)
  g2 : G → Module.End A (Fin n2 → A)
  g_comm : ∀ g x, d (g1 g x) = g2 g (d x)
  g_a1 : ∀ g, ∃ (h1 : (Fin n1 → A) →ₗ[A] S.C0.obj L) (h2 : (Fin n2 → A) →ₗ[A] S.C1.obj L),
    ∀ x, S.C1.ρ L g (a1 x) = a1 (g1 g x) + S.d0.app L (h1 x) + h2 (d x)

structure Complexes (𝔫 : Ideal A) where
  X : Cplx A G F.ι
  (S Y : Bool → Cplx A G F.ι)
  inc : ∀ t, (S t).Hom X
  loc : ∀ t, X.Hom (Y t)
  goodX : X.Good F 𝔫
  goodS : ∀ t, (S t).Good F 𝔫
  goodY : ∀ t, (Y t).Good F 𝔫
  exact0 : ∀ t, Sys.Exact (inc t).f0 (loc t).f0
  exact1 : ∀ t, Sys.Exact (inc t).f1 (loc t).f1
  exact2 : ∀ t, Sys.Exact (inc t).f2 (loc t).f2
  matrix : ∀ t L, (S t).Matrix L
  truthX : GlobalTruth F (X.tensor (A ⧸ 𝔫)) (A ⧸ 𝔫)
  truthY : ∀ t, LocalTruth F t ((loc t).tensor (A ⧸ 𝔫)) truthX
  truthS : ∀ t {B B'} (h : B ≤ B'), F.Bot B B → F.Bot B' B' → ∀ x, ((S t).tensor (A ⧸ 𝔫)).d1.app B x = 0 →
    (∃ y, ((S t).tensor (A ⧸ 𝔫)).d0.app B' y = ((S t).tensor (A ⧸ 𝔫)).C1.res h x) →
    ∃ y, ((S t).tensor (A ⧸ 𝔫)).d0.app B y = x

end ArtinSoluble.R
