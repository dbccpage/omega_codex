import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.DerivedTensor
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.FreeOverGroupRing

namespace ArtinSoluble.R.T2
open TensorProduct Function
variable {A : Type} [CommRing A]

def Fr (A : Type) [CommRing A] (M : Type) [AddCommGroup M] : Type := A ⊗[ℤ] M

namespace Fr
variable {M M' M'' V : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M''] [AddCommGroup V] [Module A V]

noncomputable instance instAddCommGroup : AddCommGroup (Fr A M) := (inferInstance : AddCommGroup (A ⊗[ℤ] M))
noncomputable instance instModule : Module A (Fr A M) := (inferInstance : Module A (A ⊗[ℤ] M))
instance flat [IsAddTorsionFree M] : Module.Flat A (Fr A M) := (inferInstance : Module.Flat A (A ⊗[ℤ] M))

instance tf [IsAddTorsionFree A] [IsAddTorsionFree M] : IsAddTorsionFree (Fr A M) := ⟨fun n hn x y h =>
  Module.Flat.isSMulRegular_of_isRegular (r := (n : A))
    (isLeftRegular_iff_isRegular.1 fun a b h => nsmul_right_injective hn (by simpa using h))
    (by simpa [Nat.cast_smul_eq_nsmul] using h)⟩

variable (A) in
noncomputable def of : M →+ Fr A M := (TensorProduct.mk ℤ A M 1).toAddMonoidHom
variable (A) in
noncomputable def lift (f : M →+ V) : Fr A M →ₗ[A] V := f.toIntLinearMap.liftBaseChange A
variable (A) in
noncomputable def map (f : M →+ M') : Fr A M →ₗ[A] Fr A M' := f.toIntLinearMap.baseChange A

@[simp] theorem lift_of (f : M →+ V) (x) : lift A f (of A x) = f x := one_smul A (f x)
@[simp] theorem map_of (f : M →+ M') (x) : map A f (of A x) = of A (f x) := rfl

@[elab_as_elim] theorem ind {motive : Fr A M → Prop} (of : ∀ (a : A) x, motive (a • of A x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (x) : motive x :=
  TensorProduct.induction_on (motive := motive) x (show motive 0 by simpa using of 0 0)
    (fun a x => (congrArg motive (show a • (1 : A) ⊗ₜ[ℤ] x = a ⊗ₜ x by simp [smul_tmul'])).mp (of a x)) add

theorem map_inj {f : M →+ M'} [IsAddTorsionFree A] (h : Injective f) : Injective (map A f) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := A) f.toIntLinearMap h
theorem map_surj {f : M →+ M'} (h : Surjective f) : Surjective (map A f) :=
  LinearMap.lTensor_surjective A (g := f.toIntLinearMap) h
theorem map_exact {f : M →+ M'} {g : M' →+ M''} [IsAddTorsionFree A] (h : Exact f g) : Exact (map A f) (map A g) :=
  Module.Flat.lTensor_exact A (f := f.toIntLinearMap) (g := g.toIntLinearMap) h

end Fr

variable (A) in
@[reducible] def Fn.C : Fn A := { obj N := N.C, map f := f.c, map_id _ := rfl, map_map _ _ _ := rfl }
variable (A) in
@[reducible] def Fn.Z : Fn A := { obj N := N.Z, map f := f.z, map_id _ := rfl, map_map _ _ _ := rfl }

@[reducible] noncomputable def Fn.fr (Φ : Fn A) : Fn A where
  obj N := Fr A (Φ.obj N)
  map f := Fr.map A (Φ.map f).toAddMonoidHom
  map_id x := by induction x using Fr.ind <;> simp [Φ.map_id, *]
  map_map g f x := by induction x using Fr.ind <;> simp [Φ.map_map, *]

@[reducible] def Fn.prod (Φ Ψ : Fn A) : Fn A where
  obj N := Φ.obj N × Ψ.obj N
  map f := (Φ.map f).prodMap (Ψ.map f)
  map_id x := by simp [Fn.map_id]
  map_map g f x := by simp [Fn.map_map]

namespace Bar
variable (N : T2 A)

variable (A) in noncomputable abbrev F2 : Fn A := (Fn.Z A).fr
variable (A) in noncomputable abbrev F1 : Fn A := ((F2 A).prod (Fn.C A)).fr

noncomputable def a2 : Fr A N.Z →ₗ[A] N.Z := Fr.lift A (.id _)
noncomputable def a1 : Fr A (Fr A N.Z × N.C) →ₗ[A] N.C := Fr.lift A (.snd _ _)
noncomputable def d1 : Fr A (Fr A N.Z × N.C) →ₗ[A] Fr A N.Z :=
  Fr.lift A (.mk' (fun x => x.1 + Fr.of A (N.d x.2 - a2 N x.1)) fun x y => by simp; abel)

@[simp] theorem a2_of (x) : a2 N (Fr.of A x) = x := Fr.lift_of _ _
@[simp] theorem a1_of (x) : a1 N (Fr.of A x) = x.2 := Fr.lift_of _ _
@[simp] theorem d1_of (x) : d1 N (Fr.of A x) = x.1 + Fr.of A (N.d x.2 - a2 N x.1) := Fr.lift_of _ _
theorem a2_d1 (x) : a2 N (d1 N x) = N.d (a1 N x) := by induction x using Fr.ind <;> simp [smul_sub, *]

noncomputable def K : Submodule A (Fr A (Fr A N.Z × N.C)) := LinearMap.ker (d1 N) ⊓ LinearMap.ker (a1 N)

noncomputable def ret : Fr A (Fr A N.Z × N.C) →+ K N :=
  (AddMonoidHom.id _ - (Fr.of A).comp ((d1 N).prod (a1 N)).toAddMonoidHom).codRestrict (K N) fun x => by simp [K, a2_d1]

theorem ret_val (x) : (ret N x).1 = x - Fr.of A (d1 N x, a1 N x) := rfl
theorem ret_self (x : K N) : ret N x = x := Subtype.ext <| by
  rw [ret_val, show (d1 N x, a1 N x) = 0 from Prod.ext x.2.1 x.2.2]; simp

variable {N} {N' : T2 A} (f : N.Hom N')

theorem a2_map (x) : a2 N' (Fr.map A f.z.toAddMonoidHom x) = f.z (a2 N x) := by induction x using Fr.ind <;> simp [*]
theorem a1_map (x) : a1 N' ((F1 A).map f x) = f.c (a1 N x) := by
  induction x using Fr.ind with
  | of a x => simp
  | add x y hx hy => simp only [map_add, hx, hy]
theorem d1_map (x) : d1 N' ((F1 A).map f x) = (F2 A).map f (d1 N x) := by
  induction x using Fr.ind with
  | of a x => simp [a2_map, f.comm]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (A) in
@[reducible] noncomputable def F0 : Fn A where
  obj N := K N
  map f := ((F1 A).map f).restrict fun x hx =>
    ⟨(d1_map f x).trans ((congrArg _ hx.1).trans (map_zero _)), (a1_map f x).trans ((congrArg _ hx.2).trans (map_zero _))⟩
  map_id x := Subtype.ext ((F1 A).map_id x.1)
  map_map g f x := Subtype.ext ((F1 A).map_map g f x.1)

theorem ret_map (x) : ret N' ((F1 A).map f x) = (F0 A).map f (ret N x) := Subtype.ext <| by
  show _ = (F1 A).map f (ret N x).1
  rw [ret_val, ret_val, d1_map, a1_map, map_sub]; rfl

variable (N) in
@[reducible] noncomputable def res : N.Res where
  P0 := (F0 A).obj N
  P1 := (F1 A).obj N
  P2 := (F2 A).obj N
  d0 := (K N).subtype
  d1 := d1 N
  a1 := a1 N
  a2 := a2 N
  dd x := x.2.1
  a1_d0 x := x.2.2
  comm := a2_d1 N
  inj := Subtype.val_injective
  ex1 x h h' := ⟨⟨x, h, h'⟩, rfl⟩
  ex2 x c h := ⟨Fr.of A (x, c), by simp [h]⟩
  surj z := ⟨Fr.of A z, 0, by simp⟩

@[reducible] noncomputable def hom : Over f (res N) (res N') :=
  ⟨⟨(F0 A).map f, (F1 A).map f, (F2 A).map f, fun _ => rfl, d1_map f⟩, 0, fun x => (a1_map f x).trans (by simp),
    fun x => (a2_map f x).trans (by simp)⟩

end Bar

section exact
variable {N N' N'' : T2 A} {f : N.Hom N'} {g : N'.Hom N''} {Φ Ψ : Fn A}

def Fn.MapsToShortExact (Φ : Fn A) (f : N.Hom N') (g : N'.Hom N'') : Prop :=
  Injective (Φ.map f) ∧ Exact (Φ.map f) (Φ.map g) ∧ Surjective (Φ.map g)

theorem Fn.MapsToShortExact.fr [IsAddTorsionFree A] (h : Φ.MapsToShortExact f g) : Φ.fr.MapsToShortExact f g :=
  ⟨Fr.map_inj h.1, Fr.map_exact h.2.1, Fr.map_surj h.2.2⟩

theorem Fn.MapsToShortExact.prod (h : Φ.MapsToShortExact f g) (h' : Ψ.MapsToShortExact f g) : (Φ.prod Ψ).MapsToShortExact f g :=
  ⟨h.1.prodMap h'.1, fun x => by simp [Prod.ext_iff, h.2.1 _, h'.2.1 _], h.2.2.prodMap h'.2.2⟩

theorem Fn.MapsToShortExact.mapsToShortExact_bar_degree_zero (h : (Bar.F1 A).MapsToShortExact f g) : (Bar.F0 A).MapsToShortExact f g := by
  refine ⟨fun x y e => Subtype.ext (h.1 (congrArg Subtype.val e)), fun x => ⟨fun e => ?_, ?_⟩, fun x => ?_⟩
  · obtain ⟨y, hy⟩ := (h.2.1 x.1).1 (congrArg Subtype.val e)
    exact ⟨Bar.ret _ y, by rw [← Bar.ret_map, hy, Bar.ret_self]⟩
  · rintro ⟨y, rfl⟩
    exact Subtype.ext (h.2.1.apply_apply_eq_zero y.1)
  · obtain ⟨y, hy⟩ := h.2.2 x.1
    exact ⟨Bar.ret _ y, by rw [← Bar.ret_map, hy, Bar.ret_self]⟩

end exact
end T2

open T2 Function
variable {A G : Type} [CommRing A] [Group G] {ι : Type} [Preorder ι]

@[reducible] noncomputable def Two.bar (N : Two A G ι) : Cplx A G ι where
  C0 := N.sys (Bar.F0 A)
  C1 := N.sys (Bar.F1 A)
  C2 := N.sys (Bar.F2 A)
  d0 := ⟨fun L => (Bar.res (N.obj L)).d0, fun _ _ => rfl, fun _ _ => rfl⟩
  d1 := ⟨fun L => (Bar.res (N.obj L)).d1, fun h => Bar.d1_map (N.res h), fun g => Bar.d1_map (N.ρ _ g)⟩
  dd x := x.2.1

@[reducible] def Two.Hom.sys {N N' : Two A G ι} (f : N.Hom N') (Φ : Fn A) : (N.sys Φ).Hom (N'.sys Φ) where
  app L := Φ.map (f.app L)
  app_res h x := by simp only [Φ.map_map]; congr 2; exact T2.Hom.ext (f.c.app_res h) (f.z.app_res h)
  app_ρ g x := by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Φ.map_map]; congr 2; exact T2.Hom.ext (f.c.app_ρ g) (f.z.app_ρ g)

@[reducible] noncomputable def Two.Hom.bar {N N' : Two A G ι} (f : N.Hom N') : N.bar.Hom N'.bar :=
  ⟨f.sys _, f.sys _, f.sys _, fun _ => rfl, fun {L} => Bar.d1_map (f.app L)⟩

structure Frame.Ok (p : ℕ) (F : Frame G) : Prop where
  normal : ∀ L, (F.grp L).Normal
  finite : ∀ L, (F.grp L).FiniteIndex
  le : ∀ {B L}, F.Bot B L → B ≤ L
  pgroup : ∀ {B L}, F.Bot B L → IsPGroup p (F.grp B ⧸ (F.grp L).subgroupOf (F.grp B))

structure Sys.Nice (p : ℕ) (F : Frame G) (M : Sys A G F.ι) : Prop where
  tf : ∀ L, IsAddTorsionFree (M.obj L)
  fix : ∀ L, ∀ g ∈ F.grp L, ∀ x, M.ρ L g x = x
  inj : ∀ {B L} (h : B ≤ L), F.Bot B L → Injective (M.res h)
  norm : ∀ {B L} (h : B ≤ L), F.Bot B L → ∀ [Fintype (F.grp B ⧸ (F.grp L).subgroupOf (F.grp B))] x,
    ∃ y, M.res h y = ∑ q : F.grp B ⧸ (F.grp L).subgroupOf (F.grp B), M.ρ L q.out x
  ind : ∀ {B L}, F.Bot B L → InducedMod p ((F.grp L).subgroupOf (F.grp B)) ((M.ρ L).comp (F.grp B).subtype)

namespace Sys.Nice
variable {p : ℕ} [Fact p.Prime] {F : Frame G} (hF : F.Ok p) {N : Two A G F.ι} {Φ Ψ : Fn A}
include hF

theorem fr [IsAddTorsionFree A] (h : (N.sys Φ).Nice p F) : (N.sys Φ.fr).Nice p F := by
  have := hF.normal; have := hF.finite
  refine ⟨fun L => have := h.tf L; Fr.tf, fun L g hg x => ?_, fun l b => Fr.map_inj (h.inj l b), fun l b _ x => ?_,
    fun {B L} b => (h.ind b).tensor (((N.sys Φ.fr).ρ L).comp (F.grp B).subtype) fun _ _ _ => rfl⟩
  · induction x using Fr.ind with
    | of a x => rw [map_smul]; exact congrArg (a • Fr.of A ·) (h.fix L g hg x)
    | add x y hx hy => rw [map_add, hx, hy]
  · induction x using Fr.ind with
    | of a x =>
      obtain ⟨y, hy⟩ := h.norm l b x
      exact ⟨a • Fr.of A y, by simpa [Finset.smul_sum] using congrArg (a • Fr.of A ·) hy⟩
    | add x y hx hy =>
      obtain ⟨⟨x', hx⟩, y', hy⟩ := And.intro hx hy
      exact ⟨x' + y', by rw [map_add, hx, hy]; simp only [map_add, Finset.sum_add_distrib]⟩

theorem prod (h : (N.sys Φ).Nice p F) (h' : (N.sys Ψ).Nice p F) : (N.sys (Φ.prod Ψ)).Nice p F := by
  have := hF.normal; have := hF.finite
  refine ⟨fun L => have := h.tf L; have := h'.tf L; inferInstance,
    fun L g hg x => Prod.ext (h.fix L g hg _) (h'.fix L g hg _), fun l b => (h.inj l b).prodMap (h'.inj l b),
    fun l b _ x => ?_, fun b => (h.ind b).prod (h'.ind b)⟩
  obtain ⟨y, hy⟩ := h.norm l b x.1
  obtain ⟨z, hz⟩ := h'.norm l b x.2
  exact ⟨(y, z), Prod.ext (by rw [Prod.fst_sum]; exact hy) (by rw [Prod.snd_sum]; exact hz)⟩

theorem nice_sys_bar_degree_zero (h : (N.sys (Bar.F1 A)).Nice p F) : (N.sys (Bar.F0 A)).Nice p F := by
  have := hF.normal; have := hF.finite
  refine ⟨fun L => ⟨fun n hn x y e => Subtype.ext ((h.tf L).1 hn (congrArg Subtype.val e))⟩,
    fun L g hg x => Subtype.ext (h.fix L g hg x.1), fun l b x y e => Subtype.ext (h.inj l b (congrArg Subtype.val e)),
    fun {B L} l b _ x => ?_, fun {B L} b => (h.ind b).retract (Bar.K (N.obj L)).subtype.toAddMonoidHom (Bar.ret (N.obj L))
      (fun _ _ => rfl) (fun g => Bar.ret_map (N.ρ L g)) (Bar.ret_self _)⟩
  obtain ⟨y, hy⟩ := h.norm l b x.1
  refine ⟨Bar.ret _ y, (Bar.ret_map (N.res l) y).symm.trans <| (congrArg _ hy).trans <| (map_sum _ _ _).trans ?_⟩
  exact Finset.sum_congr rfl fun q _ => (Bar.ret_map (N.ρ L q.out) x.1).trans (congrArg _ (Bar.ret_self _ x))

theorem good [IsAddTorsionFree A] {M : Sys A G F.ι} (h : M.Nice p F) (fl : ∀ L, Module.Flat A (M.obj L)) {𝔫 : Ideal A}
    (hp : (p : A) ∈ 𝔫) : M.Good F 𝔫 := by
  have := hF.normal; have := hF.finite
  refine ⟨fl, h.fix, fun E _ _ hE => ?_⟩
  have key {B L} (b : F.Bot B L) := (h.ind b).descends (hF.pgroup b) (M.res (hF.le b)) (h.inj _ b)
    (fun g y => (M.res_ρ _ g.1 y).symm.trans (congrArg _ (h.fix B g g.2 y)))
    (fun x => by
      have := Fintype.ofFinite (F.grp B ⧸ (F.grp L).subgroupOf (F.grp B))
      rw [finsum_eq_sum_of_fintype]; exact h.norm _ b x) E
    (fun e => (Nat.cast_smul_eq_nsmul A p e).symm.trans (@hE e ⟨_, hp⟩))
  exact ⟨fun _ b => (key b).1, fun _ b x hx => (key b).2.1 x fun g => hx g g.2, fun b c h0 hc =>
    ((key b).2.2 (fun g => c g) (fun g hg => h0 g hg) fun g k => hc g g.2 k k.2).imp fun x hx g hg => hx ⟨g, hg⟩⟩

end Sys.Nice
end ArtinSoluble.R
