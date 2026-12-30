import Gln.GaussianModel.ArthurParameters.Tower.Defs
import Gln.GaussianModel.ArthurParameters.Tower.Matching.LinearSystems
import Gln.GaussianModel.Ramanujan.Averaging.FaceClosure

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Limits Variety Average GrMod Spectator Descent

noncomputable section

variable {k K : Type} [Field k] [Field K] {P X : Variety k} {𝒜 : P.Alg} {f : Variety.Map X P} {D : LenCat K} {r s : ℕ} {ℜ : (base k r).Alg}

@[reducible] def moduleMap {M N : X.Sheaf D} {α : 𝒜.Action f M} {β : 𝒜.Action f N} {u : M ⟶ N} (h : Respects α β u) : α.comap.module ⟶ β.comap.module :=
  α.comap.hom β.comap u (α.comap_comm β u.el.hom h)

theorem under_module {M : X.Sheaf D} (α : 𝒜.Action f M) : Lift.under α.comap.module = M := by
  have (act h₁ h₂ h₃) (h : act = M.act) : GrMod.mk M.obj act @h₁ h₂ @h₃ = M := by subst h; rfl
  exact this _ _ _ _ (funext₂ fun a b => AddMonoidHom.ext fun x => α.comap.act_algebraMap x)

variable {M N : GrMod ℜ.deg (X.Sheaf D)}

variable (𝒜 f M) in
structure Acts where
  on (j) : 𝒜.Action f (M.obj j)
  act (a b x) : Respects (on a) (on b) (M.act a b x)

@[reducible] def Acts.module (α : Acts 𝒜 f M) : GrMod ℜ.deg (GrMod (𝒜.comap f).deg D) where
  obj j := (α.on j).comap.module
  act a b := .mk' (fun x => moduleMap (α.act a b x)) fun x y => GrMod.hom_ext (GrMod.congr_app ((M.act a b).map_add x y) :)
  act_of_ne h n := GrMod.hom_ext (GrMod.congr_app (M.act_of_ne h n) :)
  act_one a := GrMod.hom_ext (GrMod.congr_app (M.act_one a) :)
  act_mul c y h e := GrMod.hom_ext (GrMod.congr_app (M.act_mul c y h e) :)

def Acts.IsHom (α : Acts 𝒜 f M) (β : Acts 𝒜 f N) (u : M ⟶ N) : Prop := ∀ j, Respects (α.on j) (β.on j) (u.app j)

@[reducible] def Acts.IsHom.module {α : Acts 𝒜 f M} {β : Acts 𝒜 f N} {u : M ⟶ N} (h : α.IsHom β u) : α.module ⟶ β.module :=
  ⟨fun j => moduleMap (h j), fun a b x => GrMod.hom_ext (GrMod.congr_app (u.comm a b x) :)⟩

theorem Acts.IsHom.iso {α : Acts 𝒜 f M} {β : Acts 𝒜 f N} {u : M ⟶ N} [IsIso u] (h : α.IsHom β u) : Nonempty (α.module ≅ β.module) :=
  have : IsIso h.module := (isIso_iff _).2 fun j => (isIso_iff _).2 fun g => (inferInstance : IsIso ((u.app j).app g))
  ⟨asIso h.module⟩

section

variable (N : Cube s ⥤ GrMod ℜ.deg (X.Sheaf D)) (α : ∀ v, Acts 𝒜 f (N.obj v)) (hom : ∀ {u v} (g : u ⟶ v), (α u).IsHom (α v) (N.map g))

theorem module_ext {M N : GrMod ℜ.deg (X.Sheaf D)} {α : Acts 𝒜 f M} {β : Acts 𝒜 f N} {u v} (h : α.IsHom β u) (e : u = v) {w : α.module ⟶ β.module}
    (q : ∀ j g, (v.app j).app g = (w.app j).app g) : h.module = w := GrMod.hom_ext fun j => GrMod.hom_ext fun g => (e ▸ q j g : (u.app j).app g = _)

def cube : Cube s ⥤ GrMod ℜ.deg (GrMod (𝒜.comap f).deg D) :=
  ⟨fun v => (α v).module, fun g => (hom g).module, fun v => module_ext _ (N.map_id v) fun _ _ => rfl, fun a b => module_ext _ (N.map_comp a b) fun _ _ => rfl⟩

theorem cube_eq (j) : cube N α hom ⋙ eval _ _ j ⋙ restrictF (𝒜' := X.deg) D (.id _) (algebraMap X.A (𝒜.comap f).B) (fun _ _ => (𝒜.comap f).algebraMap_mem) =
    N ⋙ eval _ _ j := by
  have same {M N M' N' : X.Sheaf D} (a : M = M') (b : N = N') {u : M ⟶ N} {v : M' ⟶ N'} (e : u.app ≍ v.app) : u ≍ v := by
    subst a b; exact heq_of_eq (Hom.ext (eq_of_heq e))
  exact Functor.hext (fun v => ((α v).on j).comap.module_restrict) fun u v _ => same ((α u).on j).comap.module_restrict ((α v).on j).comap.module_restrict .rfl

end

theorem respects_comp {L M N : X.Sheaf D} {α : 𝒜.Action f L} {β : 𝒜.Action f M} {γ : 𝒜.Action f N} {u v} (a : Respects α β u) (b : Respects β γ v) :
    Respects α γ (u ≫ v) := fun x m => by simpa using (congrArg v.el (a x m)).trans (b x _)

structure Full (M : GrMod ℜ.deg (X.Sheaf D)) : Prop where
  scalar (c : k) (j g) : (M.act j j (algebraMap k _ c)).app g = (M.obj j).act g g (algebraMap k _ c)
  glued (j n : ℕ) : GluedAt (coord ℜ · ^ n) (j : ℤ) (j + n : ℤ) (j + n + n : ℤ) M

theorem Full.glues (h : Full M) (α : Acts 𝒜 f M) : Glues α.module := by
  refine ⟨fun c j g => (h.scalar c j g).trans (((α.on j).comap.act_algebraMap _).symm.trans (congrArg _ (IsScalarTower.algebraMap_apply ..).symm)),
    fun e j n g => ?_⟩
  have G := (h.glued j n).map (eval _ _ g ⋙ e.F)
  have key {ι : Type} {U V W : ModuleCat.{0} e.R} {u : ι → (U ⟶ V)} {v : ι → (V ⟶ W)} (G : Glued u v) :
      Set.BijOn (fun x i => u i x) .univ {y | ∀ i j, v i (y j) = v j (y i)} := by
    refine ⟨fun x _ i j => congr($(G.comm i j) x), fun x _ y _ q => ?_, fun y q => ?_⟩
    · have := G.ext (x := ModuleCat.ofHom (.toSpanSingleton e.R _ x)) (y := ModuleCat.ofHom (.toSpanSingleton e.R _ y)) fun i => by ext; simpa using congrFun q i
      simpa using congr($(this).hom 1)
    · obtain ⟨x, h⟩ := G.lift (fun i => ModuleCat.ofHom (.toSpanSingleton e.R _ (y i))) fun i j => by ext; simpa using q i j
      exact ⟨x.hom 1, trivial, funext fun i => by simpa using congr($(h i).hom 1)⟩
  exact key G

variable {F : Frame s (GrMod ℜ.deg (X.Sheaf D))}

theorem Full.face {v} {x : F.Fork v N} (h : x.Universal) (M : ∀ c, Full (F.M c)) (J : ∀ c, Full (F.J c)) (W : ∀ e, Full (F.W e)) : Full N := by
  refine ⟨fun c j g => ?_, fun j n => gluedAt_face h (M · |>.glued j n) (J · |>.glued j n) (W · |>.glued j n)⟩
  have {E} (e : Full E) (u : N ⟶ E) : (N.act j j (algebraMap k _ c)).app g ≫ (u.app j).app g = (N.obj j).act g g (algebraMap k _ c) ≫ (u.app j).app g := by
    rw [← comp_app, u.comm, comp_app, e.scalar, Hom.comm]
  exact (h.map (eval _ _ j ⋙ eval _ _ g)).ext (fun c => this (M c) _) fun e => this (W e) _

theorem exists_modules [X.Projective] {N} (h : F.Faces N) (M : ∀ c, Acts 𝒜 f (F.M c)) (J : ∀ c, Acts 𝒜 f (F.J c)) (W : ∀ e, Acts 𝒜 f (F.W e))
    (jet : ∀ c, (M c).IsHom (J c) (F.jet c)) (src : ∀ e, (W e).IsHom (J _) (F.src e)) (tgt : ∀ e, (W e).IsHom (J _) (F.tgt e)) (full : ∀ v, Full (N.obj v))
    {L S c η ρ T} {j₀ : ℕ} (roofs : ∀ j : ℤ, IsRoofCube L (if 0 ≤ j ∧ j ≤ j₀ then S else ∅) c η ρ T (N ⋙ eval _ _ j)) :
    ∃ Y, IsCube L S j₀ c η ρ T Y ∧ Nonempty (Y.obj .corner ≅ (M fun _ => true).module) := by
  choose α p q using fun v j => ((h.universal v).map (eval _ _ j)).exists_action (M := (M · |>.on j)) (J := (J · |>.on j)) (W := (W · |>.on j))
    (jet · j) (src · j) (tgt · j)
  have key {v j E} {β : 𝒜.Action f E} (u : E ⟶ (N.obj v).obj j) (a : ∀ c : Corners v, Respects β ((M c).on j) (u ≫ ((h.fork v).m c).app j))
      (b : ∀ e : Arrows v, Respects β ((W e).on j) (u ≫ ((h.fork v).w e).app j)) : Respects β (α v j) u := fun y m =>
    ((h.universal v).map (eval _ _ j)).el_ext_of_corners_edges (fun c => (p v j c).of_comp rfl (a c) y m) fun e => (q v j e).of_comp rfl (b e) y m
  let A (v) : Acts 𝒜 f (N.obj v) := ⟨α v, fun a b x => key _ (fun c => by rw [Hom.comm]; exact respects_comp (p v a c) ((M c).act a b x))
    fun e => by rw [Hom.comm]; exact respects_comp (q v a e) ((W e).act a b x)⟩
  have hom {u v} (g : u ⟶ v) : (A u).IsHom (A v) (N.map g) := fun j =>
    key _ (fun c => by rw [← comp_app, h.map_m]; exact p u j _) fun e => by rw [← comp_app, h.map_w]; exact q u j _
  have top : (A _).IsHom (M _) h.top := fun j => p _ j _
  exact ⟨cube N A hom, ⟨fun v => (full v).glues _, fun j => (congrArg _ (cube_eq N A hom j)).mpr (roofs j)⟩, top.iso⟩

end

end ArthurParameters.Tower.Match
