import Gln.GaussianModel.ArthurParameters.Tower.ExternalProduct02
import Gln.GaussianModel.ArthurParameters.Tower.SheafBundleProduct
import Gln.GaussianModel.Ramanujan.Lifting.SpecialFibreLength

namespace ArthurParameters.Tower

open CategoryTheory Limits RamanujanBound Variety Spectator Function Pairing GrMod
open RamanujanBound.Lift (Nil Sequence Resolves ShortOn Sections Fam Tors)
open scoped PowerSeries LaurentSeries

noncomputable section

set_option linter.unusedSectionVars false

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] {q : ℕ} {X : Variety k} [X.Projective] {𝒜 : X.Alg} {𝔏 : (base k q).Alg} [Nonneg 𝔏] {τ : Set 𝒜.B} {b : ℕ}

def HasFunctor (c : Coords X) (τ : Set 𝒜.B) (b : ℕ) (ν : ∀ C : LenCat k, GrMod 𝒜.deg C → ℝ) : Prop := ∀ C : LenCat k, ∃ (D : LenCat k)
  (Φ : ObjectProperty.FullSubcategory (fun M : GrMod 𝒜.deg C => (Lift.under M).el.Regular c.S.deg 0 ∧ Nil τ M) ⥤ D), Φ.Additive ∧ (∀ M, len (Φ.obj M) = ν C M.obj) ∧
    ∀ K : Sequence (ObjectProperty.FullSubcategory _), (∀ j, K.d j ≫ K.d (j + 1) = 0) →
      (∀ n ≤ b, Resolves K.m (X := fun j => GrMod.obj (K.X j).obj (n • c.S.deg)) fun j => GrMod.Hom.app (K.d j).hom _) →
      Resolves K.m (X := fun j => Φ.obj (K.X j)) fun j => Φ.map (K.d j)

abbrev HasFunctor.sections {c : Coords X} {ν} (h : HasFunctor c τ b ν) : Sections k 𝒜.deg τ where
  Δ := .range fun n : ℕ => n • c.S.deg
  box := _
  box_le := Set.image_subset_range _ (.Iic b)
  Reg M := (Lift.under M).el.Regular c.S.deg 0
  ν := ν _
  reg_map F := regular_map F.toFunctor c.polarises
  reg₀ {C M} z _ := by
    have zero (m : (Lift.under M).el) : m = 0 := by
      simpa using congr(modMap (FreydMitchellEmbedding C) $((isZero_iff (E := Lift.under M)).2 ((isZero_iff (E := M)).1 z) |>.eq_of_src (𝟙 _) 0) m)
    exact (Mod.good_of_null fun m => zero m ▸ zero_mem _).2 (eq_bot_iff.2 fun m _ => zero m)
  reg₁ s a b := (s.regular_iff c b).2 a
  reg₂ s a b := (s.regular_iff c b).1 a
  exists_functor C := by
    obtain ⟨D, Φ, _, val, res⟩ := h C
    refine ⟨D, Φ, ‹_›, val, fun {M N Q} f g h => ?_, fun K z h => res K z fun n l => h _ ⟨n, l, rfl⟩⟩
    let Y : ℕ → _ := fun | 0 => M | 1 => N | _ + 2 => Q
    let d : ∀ j, Y j ⟶ Y (j + 1) := fun | 0 => f | 1 => g | _ + 2 => 0
    obtain ⟨mono, ex⟩ := res ⟨2, Y, d⟩ (fun | 0 => ObjectProperty.hom_ext _ h.zero | _ + 1 => comp_zero) fun n _ =>
      have s := h.short _ ⟨n, rfl⟩
      ⟨s.mono, fun | 0, _ => s.exact | 1, _ => ⟨comp_zero, (ShortComplex.exact_iff_epi _ rfl).2 s.epi⟩⟩
    exact ⟨mono, ex 0 two_pos, (ex 1 one_lt_two).2.epi_f (Φ.map_zero ..)⟩

variable {N N' N'' : Spectator.Sheaf 𝔏}

section

variable {C : Type} [SmallCategory C] [Abelian C] {M M' M'' : GrMod 𝒜.deg C} {Z : GrMod (box 𝒜 𝔏).deg C} {f : M ⟶ M'} {g : M' ⟶ M''}

theorem Boxed.regular (h : Boxed M N Z) (c : Segre q X) (r : (Lift.under M).el.Regular c.S.deg 0) : (Lift.under Z).el.Regular c.coords.S.deg 0 := fun n => by
  have i := (elF (FreydMitchellEmbedding C)).mapIso (h.iso (isBoxed M N))
  rw [zero_add, c.nsmul_deg]
  exact (Mod.good_congr i.hom (Mod.equiv i).bijective).2 (((tens _ M).nonempty_slices N.second (FreydMitchellEmbedding C)).some.good (splits_tens M _) (good_tens M _ (zero_add (n • c.S.deg) ▸ r n) _))

theorem Boxed.nil (h : Boxed M N Z) (n : Nil τ M) : Nil (inl 𝒜 𝔏 '' τ) Z := Set.forall_mem_image.2 fun x m => (n x m).mono fun d z a b => (h.at' a).ext fun v => by
  rw [← map_pow, ← mul_one (inl 𝒜 𝔏 _), ← map_one (inr 𝒜 𝔏), h.act, z, zero_comp, comp_zero]

theorem iota_comp_externalProductFunctor_map (f : M ⟶ M') (a v) : ((isBoxed M N).at' a).ι v ≫ ((externalProductFunctor 𝒜 C N).map f).app a = f.app a.1 ≫ ((isBoxed M' N).at' a).ι v := by simp

theorem ι_boxNat (M : GrMod 𝒜.deg C) (u : N ⟶ N') (a v) :
    ((isBoxed M N).at' a).ι v ≫ ((boxNat 𝒜 C u).app M).app a = ((isBoxed M N').at' a).ι (Sheaf.partMap u a.2 v) := by simp

theorem mono_box {a} (h : Mono (f.app a.1)) : Mono (((externalProductFunctor 𝒜 C N).map f).app a) := Copies.mono _ _ (fun _ => f.comm ..) (iota_comp_externalProductFunctor_map f a)

theorem exact_box {a} (h : Lift.Exact (f.app a.1) (g.app a.1)) : Lift.Exact (((externalProductFunctor 𝒜 C N).map f).app a) (((externalProductFunctor 𝒜 C N).map g).app a) :=
  Copies.exact _ _ _ h (fun _ => g.comm ..) (iota_comp_externalProductFunctor_map f a) (iota_comp_externalProductFunctor_map g a)

theorem zero_boxNat {u : N ⟶ N'} {v : N' ⟶ N''} (z : u ≫ v = 0) (M) : (boxNat 𝒜 C u).app M ≫ (boxNat 𝒜 C v).app M = 0 := (isBoxed M N).ext fun a x => by
  have : Sheaf.partMap (0 : N ⟶ N'') a.2 x = 0 := by simpa using Sheaf.partMap_add (0 : N ⟶ N'') 0 a.2 x
  simp [← Sheaf.partMap_comp, z, this]

theorem zero_box (z : f ≫ g = 0) : (externalProductFunctor 𝒜 C N).map f ≫ (externalProductFunctor 𝒜 C N).map g = 0 := by rw [← Functor.map_comp, z, Functor.map_zero]

end

namespace HasFunctor

variable {c : Segre q X} {ν : ∀ C : LenCat k, GrMod (box 𝒜 𝔏).deg C → ℝ} (h : HasFunctor c.coords (inl 𝒜 𝔏 '' τ) b ν) (N)
include h

theorem small : HasFunctor c.toCoords τ b fun C M => ν C (boxed M N) := fun C => by
  obtain ⟨D, Φ, _, val, res⟩ := h C
  let F := ObjectProperty.lift (fun M : GrMod (box 𝒜 𝔏).deg C => (Lift.under M).el.Regular c.coords.S.deg 0 ∧ Nil (inl 𝒜 𝔏 '' τ) M)
    (ObjectProperty.ι (fun M : GrMod 𝒜.deg C => (Lift.under M).el.Regular c.S.deg 0 ∧ Nil τ M) ⋙ externalProductFunctor 𝒜 C N) fun M =>
    ⟨(isBoxed M.obj N).regular c M.2.1, (isBoxed M.obj N).nil M.2.2⟩
  exact ⟨D, F ⋙ Φ, inferInstance, fun _ => val _, fun K z h => res ⟨K.m, _, fun j => F.map (K.d j)⟩
    (fun j => ObjectProperty.hom_ext _ (zero_box congr(($(z j)).hom))) fun n l => ⟨mono_box (h n l).1, fun j lt => exact_box ((h n l).2 j lt)⟩⟩

theorem congr {C : LenCat k} {M M' : GrMod (box 𝒜 𝔏).deg C} (a : h.sections.Reg M ∧ Nil (inl 𝒜 𝔏 '' τ) M) (a' : h.sections.Reg M' ∧ Nil (inl 𝒜 𝔏 '' τ) M') (i : M ≅ M') :
    ν C M = ν C M' :=
  let ⟨_, Φ, _, val, _⟩ := h C
  (val ⟨M, a⟩).symm.trans ((len_congr (Φ.mapIso (ObjectProperty.isoMk _ (X := ⟨M, a⟩) (Y := ⟨M', a'⟩) i))).trans (val _))

variable {N} {C : ℕ → LenCat k} {D : LenCat k⸨X⸩} {M : GrMod 𝒜.deg (Fam C)}

theorem weighs {C : LenCat k} {M : GrMod 𝒜.deg C} {Z w} (x : Boxed M N Z) (e : (h.small N).sections.Weighs M w) : h.sections.Weighs Z w :=
  ⟨x.regular c e.reg, x.nil e.nil, fun F => (h.congr ⟨(x.map _).regular c (e.map F).reg, (x.map _).nil (e.map F).nil⟩
    ⟨(isBoxed ..).regular c (e.map F).reg, (isBoxed ..).nil (e.map F).nil⟩ ((x.map F.toFunctor).iso (isBoxed _ N))).trans (e.eq F)⟩

theorem isLattice {w} (l : (h.small N).sections.IsLattice M w) : h.sections.IsLattice (boxed M N) w :=
  ⟨Set.forall_mem_range.2 fun n => let x := (isBoxed M N).at' (n • c.coords.S.deg)
    Fam.flat_retract (biproduct.lift_desc.trans x.total) (Fam.flat_sum fun _ => l.flat _ ⟨n, rfl⟩), fun n U => h.weighs ((isBoxed M N).map (Fam.ev U)) (l.weighs n U)⟩

theorem lattice (l : (h.small N).sections.lattice M) : h.sections.lattice (boxed M N) := l.imp fun _ => h.isLattice

variable (𝓣 : h.sections.Lifted C D) (N)

def lifted : (h.small N).sections.Lifted C D where
  T := externalProductFunctor 𝒜 (Fam C) N ⋙ 𝓣.T
  iso {M _} l := (𝓣.iso (h.isLattice l)).imp fun _ => .imp fun e => .imp_right fun w a => (w a).trans (e.hom ≫= 𝓣.T.congr_map ((isBoxed M N).ext (by simp)))
  short s a b d := 𝓣.short ⟨zero_box s.zero, Set.forall_mem_range.2 fun n => have ⟨m, x, _⟩ := s.short (n • c.coords.S.deg).1 ⟨n, rfl⟩
    ⟨mono_box m, exact_box x, Copies.epi _ _ surjective_id (iota_comp_externalProductFunctor_map _ _)⟩⟩ (h.lattice a) (h.lattice b) (h.lattice d)
  resolves K l z x := 𝓣.resolves ⟨K.m, _, fun j => (externalProductFunctor 𝒜 _ N).map (K.d j)⟩ (fun j => h.lattice (l j)) (fun j => zero_box (z j))
    (Set.forall_mem_image.2 fun n le => ⟨mono_box (x _ ⟨n, le, rfl⟩).1, fun j lt => exact_box ((x _ ⟨n, le, rfl⟩).2 j lt)⟩)

variable {N} {u : N ⟶ N'} {v : N' ⟶ N''}

def liftedMap (u : N ⟶ N') : (h.lifted N 𝓣).T ⟶ (h.lifted N' 𝓣).T := Functor.whiskerRight (boxNat 𝒜 _ u) 𝓣.T

theorem liftedMap_id (M) : (h.liftedMap 𝓣 (𝟙 N)).app M = 𝟙 _ := (𝓣.T.congr_map ((isBoxed M N).ext (by simp))).trans (𝓣.T.map_id _)

theorem liftedMap_comp (u : N ⟶ N') (v : N' ⟶ N'') (M) : (h.liftedMap 𝓣 (u ≫ v)).app M = (h.liftedMap 𝓣 u).app M ≫ (h.liftedMap 𝓣 v).app M :=
  (𝓣.T.congr_map ((isBoxed M N).ext (by simp))).trans (𝓣.T.map_comp ((boxNat 𝒜 _ u).app M) ((boxNat 𝒜 _ v).app M))

theorem liftedMap_add (u v : N ⟶ N') (M) : (h.liftedMap 𝓣 (u + v)).app M = (h.liftedMap 𝓣 u).app M + (h.liftedMap 𝓣 v).app M :=
  (𝓣.T.congr_map ((isBoxed M N).ext (by simp))).trans (𝓣.T.map_add (f := (boxNat 𝒜 _ u).app M) (g := (boxNat 𝒜 _ v).app M))

theorem liftedMap_smul (x : k) (M) : (h.liftedMap 𝓣 (x • 𝟙 N)).app M = (h.lifted N 𝓣).T.map (scal M x) :=
  𝓣.T.congr_map ((isBoxed M N).ext fun a v => (ι_boxNat ..).trans (.trans (by simp) ((((isBoxed M N).at' a).ι_smul x v).trans (iota_comp_externalProductFunctor_map (scal M x) a v).symm)))

theorem mono (i : Sheaf.InjOn (.Iic b) u) (l : ∀ N, (h.small N).sections.lattice M) : Mono ((h.liftedMap 𝓣 u).app M) :=
  let Y : ℕ → _ := fun | 0 => boxed M N | _ + 1 => boxed M N'
  (𝓣.resolves ⟨0, Y, fun | 0 => (boxNat 𝒜 _ u).app M | _ + 1 => 0⟩ (fun | 0 | _ + 1 => h.lattice (l _)) (fun _ => comp_zero) (Set.forall_mem_image.2 fun n le =>
    ⟨by rw [c.nsmul_deg]; exact Copies.mono' _ _ (i.part le) (ι_boxNat M u (_, (n : ℤ))), nofun⟩)).1

theorem exact (s : Sheaf.LeftExact (.Iic b) u v) (l : ∀ N, (h.small N).sections.lattice M) : Lift.Exact ((h.liftedMap 𝓣 u).app M) ((h.liftedMap 𝓣 v).app M) := by
  let Y : ℕ → _ := fun | 0 => boxed M N | 1 => boxed M N' | _ + 2 => boxed M N''
  refine (𝓣.resolves ⟨1, Y, fun | 0 => (boxNat 𝒜 _ u).app M | 1 => (boxNat 𝒜 _ v).app M | _ + 2 => 0⟩ (fun | 0 | 1 | _ + 2 => h.lattice (l _))
    (fun | 0 => zero_boxNat s.zero M | _ + 1 => comp_zero) (Set.forall_mem_image.2 fun n le => ?_)).2 0 one_pos
  rw [c.nsmul_deg]
  exact ⟨Copies.mono' _ _ (s.inj.part le) (ι_boxNat M u (_, (n : ℤ))), fun | 0, _ => Copies.exact' _ _ _ (s.part le) (ι_boxNat M u (_, (n : ℤ))) (ι_boxNat M v (_, (n : ℤ)))⟩

theorem epi (s : Sheaf.Short (.Iic b) u v) (l : ∀ N, (h.small N).sections.lattice M) : Epi ((h.liftedMap 𝓣 v).app M) := by
  let Y : ℕ → _ := fun | 0 => boxed M N | 1 => boxed M N' | _ + 2 => boxed M N''
  refine ((𝓣.resolves ⟨2, Y, fun | 0 => (boxNat 𝒜 _ u).app M | 1 => (boxNat 𝒜 _ v).app M | _ + 2 => 0⟩ (fun | 0 | 1 | _ + 2 => h.lattice (l _))
    (fun | 0 => zero_boxNat s.zero M | _ + 1 => comp_zero) (Set.forall_mem_image.2 fun n le => ?_)).2 1 one_lt_two).2.epi_f (𝓣.T.map_zero ..)
  rw [c.nsmul_deg]
  exact ⟨Copies.mono' _ _ (s.inj.part le) (ι_boxNat M u (_, (n : ℤ))), fun
    | 0, _ => Copies.exact' _ _ _ (s.1.part le) (ι_boxNat M u (_, (n : ℤ))) (ι_boxNat M v (_, (n : ℤ)))
    | 1, _ => ⟨comp_zero, (ShortComplex.exact_iff_epi _ rfl).2 (Copies.epi (f := 𝟙 _) _ _ (s.part le) fun x => (ι_boxNat M v (_, (n : ℤ)) x).trans (Category.id_comp _).symm)⟩⟩

end HasFunctor

end

end ArthurParameters.Tower
