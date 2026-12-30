import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.TwoTermComplexes
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.HigmanCriterion

namespace ArtinSoluble.R
open TensorProduct T2
variable {A : Type} [CommRing A] {G : Type} [Group G] {ι : Type} [Preorder ι]

structure Two (A : Type) [CommRing A] (G : Type) [Group G] (ι : Type) [Preorder ι] where
  (C Z : Sys A G ι)
  d : C.Hom Z

namespace Two
variable (N : Two A G ι)

@[reducible] def obj (a : ι) : T2 A := { C := N.C.obj a, Z := N.Z.obj a, d := N.d.app a }
@[reducible] def ρ (a : ι) (g : G) : (N.obj a).Hom (N.obj a) := ⟨N.C.ρ a g, N.Z.ρ a g, fun x => (N.d.app_ρ g x).symm⟩
@[reducible] def res {a b : ι} (h : a ≤ b) : (N.obj a).Hom (N.obj b) :=
  ⟨N.C.res h, N.Z.res h, fun x => (N.d.app_res h x).symm⟩

structure Hom (N N' : Two A G ι) where
  c : N.C.Hom N'.C
  z : N.Z.Hom N'.Z
  comm : ∀ {a} x, z.app a (N.d.app a x) = N'.d.app a (c.app a x)

@[reducible] def Hom.app {N N' : Two A G ι} (f : N.Hom N') (a : ι) : (N.obj a).Hom (N'.obj a) :=
  ⟨f.c.app a, f.z.app a, f.comm⟩

@[reducible] def sys (Φ : Fn A) : Sys A G ι where
  obj a := Φ.obj (N.obj a)
  ρ a :=
    { toFun := fun g => Φ.map (N.ρ a g)
      map_one' := LinearMap.ext fun x => by
        rw [show N.ρ a 1 = .id _ from T2.Hom.ext (by simp) (by simp)]; exact Φ.map_id x
      map_mul' := fun g h => LinearMap.ext fun x => by
        rw [show N.ρ a (g * h) = (N.ρ a g).comp (N.ρ a h) from T2.Hom.ext (by simp) (by simp)]
        exact (Φ.map_map _ _ x).symm }
  res h := Φ.map (N.res h)
  res_refl {a} x := by
    rw [show N.res (le_refl a) = .id _ from T2.Hom.ext N.C.res_refl N.Z.res_refl]; exact Φ.map_id x
  res_res h h' x := by
    rw [Φ.map_map]; congr 2; exact T2.Hom.ext (N.C.res_res h h') (N.Z.res_res h h')
  res_ρ h g x := by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Φ.map_map]; congr 2
    exact T2.Hom.ext (N.C.res_ρ h g) (N.Z.res_ρ h g)

end Two

structure Tri (A : Type) [CommRing A] (G : Type) [Group G] (ι : Type) [Preorder ι] where
  X : Two A G ι
  (S Y : Bool → Two A G ι)
  inc : ∀ t, (S t).Hom X
  loc : ∀ t, X.Hom (Y t)

structure Probing (ι : Type) [Preorder ι] where
  κ : Type
  [ord : Preorder κ]
  good : ι → κ → Prop
  anti : ∀ {L L' Q}, L ≤ L' → good L' Q → good L Q
  exists_good : ∀ L, ∃ Q, good L Q
  directed : ∀ {L Q Q'}, good L Q → good L Q' → ∃ Q'', good L Q'' ∧ Q ≤ Q'' ∧ Q' ≤ Q''

attribute [instance] Probing.ord

structure Probing.Stage (P : Probing ι) where
  L : ι
  Q : P.κ
  good : P.good L Q

instance (P : Probing ι) : Preorder P.Stage where
  le a b := a.L ≤ b.L ∧ a.Q ≤ b.Q
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

@[reducible] def Frame.stages (F : Frame G) (P : Probing F.ι) : Frame G where
  ι := P.Stage
  grp a := F.grp a.L
  Bot b a := F.Bot b.L a.L
  M := F.M
  Lam a := F.Lam a.L
  tame := F.tame
  Pl := F.Pl
  strict := F.strict

variable (p : ℕ) {F : Frame G} {P : Probing F.ι}

structure Sys.Raw (M : Sys A G P.Stage) : Prop where
  tf : ∀ a, IsAddTorsionFree (M.obj a)
  fix : ∀ a, ∀ g ∈ F.grp a.L, ∀ x, M.ρ a g x = x
  inj : ∀ {B L Q} (h : B ≤ L) (hQ : P.good L Q), F.Bot B L →
    Function.Injective (M.res (L := ⟨B, Q, P.anti h hQ⟩) (L' := ⟨L, Q, hQ⟩) ⟨h, le_rfl⟩)
  inv : ∀ {B L Q} (h : B ≤ L) (hQ : P.good L Q), F.Bot B L → ∀ x, (∀ g ∈ F.grp B, M.ρ _ g x = x) →
    ∃ y, M.res (L := ⟨B, Q, P.anti h hQ⟩) (L' := ⟨L, Q, hQ⟩) ⟨h, le_rfl⟩ y = x

structure Two.Raw (N : Two A G P.Stage) : Prop where
  C : N.C.Raw
  Z : N.Z.Raw
  qis : ∀ {a b : P.Stage} (h : a ≤ b), a.L = b.L → (N.res h).IsQuasiIso
  perf : ∀ a, ∃ R : (N.obj a).Res, Module.Flat A R.P0 ∧ Module.Flat A R.P1 ∧ Module.Flat A R.P2
  indC : ∀ {B} (a : P.Stage), F.Bot B a.L → Induced ((F.grp a.L).subgroupOf (F.grp B)) ((N.C.ρ a).comp (F.grp B).subtype)
  indZ : ∀ {B} (a : P.Stage), F.Bot B a.L →
    InducedMod p ((F.grp a.L).subgroupOf (F.grp B)) ((N.Z.ρ a).comp (F.grp B).subtype)

structure Tri.Raw (N : Tri A G P.Stage) : Prop where
  X : N.X.Raw p
  S : ∀ t, (N.S t).Raw p
  Y : ∀ t, (N.Y t).Raw p
  exactC : ∀ t, Sys.Exact (N.inc t).c (N.loc t).c
  exactZ : ∀ t, Sys.Exact (N.inc t).z (N.loc t).z
  matrix : ∀ t a, ∃ (n1 n2 : ℕ) (d : (Fin n1 → A) →ₗ[A] Fin n2 → A)
    (f : T2.Hom { C := Fin n1 → A, Z := Fin n2 → A, d := d } ((N.S t).obj a)), f.IsQuasiIso

structure T2.Hom.IsRed (u : A) {N N' : T2 A} (f : N.Hom N') : Prop where
  tfC : ∀ x : N.C, u • x = 0 → x = 0
  tfZ : ∀ x : N.Z, u • x = 0 → x = 0
  surjC : Function.Surjective f.c
  surjZ : Function.Surjective f.z
  kerC : ∀ x, f.c x = 0 ↔ ∃ y, u • y = x
  kerZ : ∀ x, f.z x = 0 ↔ ∃ y, u • y = x

def T2.Res.Spans (𝔫 : Ideal A) {N : T2 A} (R : N.Res) : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module A E], Module.IsTorsionBySet A E 𝔫 →
    LinearMap.ker (R.d1.rTensor E) ≤ ⨆ φ : (A ⧸ 𝔫) →ₗ[A] E, (LinearMap.ker (R.d1.rTensor (A ⧸ 𝔫))).map (φ.lTensor _)

structure Tri.Truth [TopologicalSpace G] (F : Frame G) (𝔫 : Ideal A) (N : Tri A G F.ι) where
  X0 : Realises F (N.X.sys (tor A false (A ⧸ 𝔫))) (fun _ x => x = 0) (A ⧸ 𝔫) (fun _ (ω : Unit) => ω)
    (fun _ _ => True) (fun _ _ => True)
  X1 : Realises F (N.X.sys (tor A true (A ⧸ 𝔫))) (fun _ x => x = 0) (A ⧸ 𝔫) (fun g x => g * x * g⁻¹)
    (fun B x => x ∈ F.grp B ⊓ F.M) F.IsH1
  Y0 : ∀ t, Realises F ((N.Y t).sys (tor A false (A ⧸ 𝔫))) (fun _ x => x = 0) (A ⧸ 𝔫) (fun g v => g • v)
    (fun _ v => v ∈ F.strict t) (F.IsLoc0 t)
  Y1 : ∀ t, Realises F ((N.Y t).sys (tor A true (A ⧸ 𝔫))) (fun _ x => x = 0) (A ⧸ 𝔫)
    (fun g ω => (g • ω.1, g * ω.2 * g⁻¹)) (F.LocDom t) (F.IsLoc1 t)
  loc0 : ∀ t {B}, F.Bot B B → ∀ x, ∀ v ∈ F.strict t,
    (Y0 t).j B ((tor A false (A ⧸ 𝔫)).map ((N.loc t).app B) x) v = X0.j B x ()
  loc1 : ∀ t {B}, F.Bot B B → ∀ x ω, F.LocDom t B ω →
    (Y1 t).j B ((tor A true (A ⧸ 𝔫)).map ((N.loc t).app B) x) ω = X1.j B x ω.2
  S : ∀ t {B B'} (h : B ≤ B'), F.Bot B B → F.Bot B' B' → Function.Injective ((tor A true (A ⧸ 𝔫)).map ((N.S t).res h))
  spanX : ∀ {B}, F.Bot B B → (N.X.obj B).free.Spans 𝔫
  spanS : ∀ t {B}, F.Bot B B → ((N.S t).obj B).free.Spans 𝔫
  spanY : ∀ t {B}, F.Bot B B → ((N.Y t).obj B).free.Spans 𝔫

end ArtinSoluble.R
