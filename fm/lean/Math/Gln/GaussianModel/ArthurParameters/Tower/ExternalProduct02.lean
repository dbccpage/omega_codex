import Gln.GaussianModel.ArthurParameters.Tower.TensorVectorSpace
import Gln.GaussianModel.ArthurParameters.Tower.TotalModule

namespace ArthurParameters

open CategoryTheory Limits Module Function RamanujanBound Variety Spectator Tower

noncomputable section

set_option linter.unusedSectionVars false

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] {q : ℕ} {X : Variety k} {𝔏 : (base k q).Alg} {𝒜 : X.Alg} {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
  {M M' : GrMod 𝒜.deg C} {N N' N'' : Spectator.Sheaf 𝔏}

namespace Spectator

variable (𝔏) in
class Nonneg : Prop where
  out : ∀ j < (0 : ℤ), 𝔏.deg j = ⊥

namespace Sheaf

def part (f : N ⟶ N') (j : ℤ) : N.mod.deg j →ₗ[k] N'.mod.deg j := (f.hom.restrictScalars k).restrict fun _ => hom_mem f

@[simp] theorem part_id (j v) : part (𝟙 N) j v = v := rfl

@[simp] theorem part_comp (f : N ⟶ N') (g : N' ⟶ N'') (j v) : part (f ≫ g) j v = part g j (part f j v) := rfl

@[simp] theorem part_add (f g : N ⟶ N') (j v) : part (f + g) j v = part f j v + part g j v := rfl

@[simp] theorem part_smul (c : k) (f : N ⟶ N') (j v) : part (c • f) j v = c • part f j v := rfl

variable (N)

abbrev forget : Sheaf (selfAlg (base k q)) := 
  @Sheaf.mk _ _ _ _ N.mod (inferInstance : Module (base k q).A N.mod) (inferInstance : IsScalarTower (base k q).A (base k q).A N.mod) N.mod.smul_mem N.finite N.good

variable [Nonneg 𝔏]

abbrev second : N.forget.Second 𝔏 := ⟨⟨Module.toModuleEnd (base k q).A (S := 𝔏.B) N.mod, N.smul_mem, Nonneg.out⟩, fun a m => algebraMap_smul 𝔏.B a (m : N.mod)⟩

variable {N}

abbrev forgetMap (f : N ⟶ N') (j : ℕ) : N.forget.twist j ⟶ N'.forget.twist j := Map.twist (M := N.forget) (N := N'.forget) ⟨(under f).hom, f.mem⟩ j j

def familyMap (f : N ⟶ N') : N.second.family ⟶ N'.second.family := GrMod.homMk (fun j : ℤ => match j with | (j : ℕ) => forgetMap f j | .negSucc _ => 0) <| by
  rintro (a | a) b x h
  swap; · exact (isZero_twists (Int.negSucc_lt_zero a)).eq_of_src ..
  obtain b | b := b
  swap; · exact (isZero_twists (Int.negSucc_lt_zero b)).eq_of_tgt ..
  exact (N.second.family_act a b h =≫ _).trans (.trans (hom_ext (g := forgetMap f a ≫ N'.second.hom a b h) (f.hom.map_smul x)) (forgetMap f a ≫= N'.second.family_act a b h).symm)

theorem family_ext {F} {f g : N.second.family ⟶ F} (h : ∀ j : ℕ, f.app (j : ℤ) = g.app (j : ℤ)) : f = g :=
  GrMod.hom_ext fun j : ℤ => match j with | (j : ℕ) => h j | .negSucc j => (isZero_twists (Int.negSucc_lt_zero j)).eq_of_src ..

@[simp] theorem familyMap_id : familyMap (𝟙 N) = 𝟙 _ := family_ext fun _ => rfl

@[simp] theorem familyMap_comp (f : N ⟶ N') (g : N' ⟶ N'') : familyMap (f ≫ g) = familyMap f ≫ familyMap g := family_ext fun _ => rfl

@[simp] theorem familyMap_add (f g : N ⟶ N') : familyMap (f + g) = familyMap f + familyMap g := family_ext fun _ => rfl

@[simp] theorem familyMap_smul (c : k) (f : N ⟶ N') : familyMap (c • f) = c • familyMap f := family_ext fun _ => rfl

variable (N) in
def Part (j : (base k q).G) : Type := (N.second.family.obj j).mod.deg (0 : ℤ)

instance (j) : AddCommGroup (N.Part j) := Submodule.addCommGroup _

instance (j) : Module k (N.Part j) := Submodule.module _

instance (j) : Module.Finite k (N.Part j) := Sheaf.finite ..

variable (N) in
def partAct (a b) (y : 𝔏.B) : N.Part a →ₗ[k] N.Part b := part (N.second.family.act a b y) 0

def partMap (f : N ⟶ N') (j) : N.Part j →ₗ[k] N'.Part j := part ((familyMap f).app j) 0

theorem partMap_act (f : N ⟶ N') (a b y v) : partMap f b (N.partAct a b y v) = N'.partAct a b y (partMap f a v) := congr(part $((familyMap f).comm a b y) 0 v)

@[simp] theorem partMap_id (j v) : partMap (𝟙 N) j v = v := congr(part (($(familyMap_id (N := N))).app j) 0 v)

@[simp] theorem partMap_comp (f : N ⟶ N') (g : N' ⟶ N'') (j v) : partMap (f ≫ g) j v = partMap g j (partMap f j v) := congr(part (($(familyMap_comp f g)).app j) 0 v)

@[simp] theorem partMap_add (f g : N ⟶ N') (j v) : partMap (f + g) j v = partMap f j v + partMap g j v := congr(part (($(familyMap_add f g)).app j) 0 v)

@[simp] theorem partMap_smul (c : k) (f : N ⟶ N') (j v) : partMap (c • f) j v = c • partMap f j v := congr(part (($(familyMap_smul c f)).app j) 0 v)

theorem finrank_part (j : ℕ) : finrank k (N.Part (j : ℤ)) = finrank k (N.mod.deg (j : ℤ)) := congrArg (fun j : ℤ => finrank k (N.mod.deg j)) (zero_add _)

variable {S : Set ℕ} {f : N ⟶ N'} {g : N' ⟶ N''} {j : ℕ}

theorem InjOn.part (h : InjOn S f) (m : j ∈ S) : Injective (partMap f (j : ℤ)) :=
  (injective_iff_map_eq_zero _).2 fun x z => Subtype.ext (h (0 + j) (by simpa) x.1 x.2 (congrArg Subtype.val z))

theorem LeftExact.part (h : LeftExact S f g) (m : j ∈ S) : Function.Exact (partMap f (j : ℤ)) (partMap g (j : ℤ)) := fun y =>
  ⟨fun z => (h.exact (0 + j) (by simpa) y.1 y.2 (congrArg Subtype.val z)).elim fun x e => ⟨⟨x, e.1⟩, Subtype.ext e.2⟩,
    fun ⟨x, e⟩ => e ▸ Subtype.ext congr(($(h.zero)).hom x.1)⟩

theorem Short.part (h : Short S f g) (m : j ∈ S) : Surjective (partMap g (j : ℤ)) := fun y =>
  (h.onto (0 + j) (by simpa) y.1 y.2).elim fun x e => ⟨⟨x, e.1⟩, Subtype.ext e.2⟩

end Sheaf

end Spectator

namespace Tower

variable (M)

def scal (c : k) : M ⟶ M := (Axes.centerF 𝒜.deg C ⟨algebraMap k _ c, Subring.mem_center_iff.2 fun y => (Algebra.commutes c y).symm⟩).app M

def copies (N : Spectator.Sheaf 𝔏) := Copies.sum (N.mod.deg (0 : ℤ)) (s := scal M) (fun a b => GrMod.hom_ext fun g => ((M.act g g).comp (algebraMap k _).toAddMonoidHom).map_add a b)
  (GrMod.hom_ext fun g => (congrArg (M.act g g) (algebraMap k 𝒜.B).map_one).trans (M.act_one g)) fun a b => GrMod.hom_ext fun g =>
    (congrArg (M.act g g) (mul_comm a b ▸ (algebraMap k 𝒜.B).map_mul b a)).trans (M.act_mul g _ (SetLike.algebraMap_mem_graded 𝒜.deg a) (zero_add g))

variable (𝔏) in
abbrev tens : Values 𝔏 𝒜 C where
  Φ.obj N := ⨁ fun _ : Fin (finrank k (N.mod.deg (0 : ℤ))) => M
  Φ.map {N N'} f := (copies M N).hom (copies M N') (𝟙 M) (Sheaf.part f 0)
  Φ.map_id N := (copies M N).ext (by simp [Copies.ι_hom_id])
  Φ.map_comp {N _ _} _ _ := (copies M N).ext (by simp [Copies.ι_hom_id, Copies.ι_hom_id_assoc])
  additive := ⟨fun {N _ _ _} => (copies M N).ext (by simp [Copies.ι_hom_id])⟩
  scalar N c := GrMod.congr_app (g := scal _ c) ((copies M N).ext fun v =>
    (Copies.ι_hom_id ..).trans (((copies M N).ι_smul c v).trans (GrMod.hom_ext fun _ => GrMod.Hom.comm ..)))

section

variable {R : Type} [Ring R] (U : C ⥤ ModuleCat.{0} R) [U.Additive]

abbrev elF : GrMod 𝒜.deg C ⥤ X.Mod where
  obj M := (plain M).mod U
  map f := GrMod.modMap U (plainMap f)
  map_id _ := GrMod.modMap_id U
  map_comp f g := GrMod.modMap_comp U (plainMap f) (plainMap g)

instance : (elF (𝒜 := 𝒜) U).Additive := ⟨fun {_ _ f g} => Mod.hom_injective (GrMod.modMap_add U (plainMap f) (plainMap g))⟩

theorem splits_tens : Splits ((tens 𝔏 M).el U) 1 := ⟨inferInstance, fun {A B D u v} s => by
  obtain ⟨r, t, h⟩ := Copies.exists_homotopy (l := Sheaf.part u 0) (m := Sheaf.part v 0) fun y =>
    ⟨fun z => (s.exact 0 trivial y.1 y.2 (congrArg Subtype.val z)).elim fun x e => ⟨⟨x, e.1⟩, Subtype.ext e.2⟩, fun ⟨x, e⟩ => e ▸ Subtype.ext congr(($(s.zero)).hom x.1)⟩
  have zero x : Sheaf.part v 0 (Sheaf.part u 0 x) = 0 := Subtype.ext congr(($(s.zero)).hom x.1)
  have left x : r (Sheaf.part u 0 x) = x := sub_eq_zero.1 (Subtype.ext (s.inj 0 trivial _ (Subtype.prop _)
    (congrArg Subtype.val (show Sheaf.part u 0 (r (Sheaf.part u 0 x) - x) = 0 by simpa [zero, sub_eq_zero] using h (Sheaf.part u 0 x)))))
  have right y : Sheaf.part v 0 (t y) = y := by
    obtain ⟨x, rfl⟩ : ∃ x, Sheaf.part v 0 x = y := (s.onto 0 trivial y.1 y.2).elim fun x e => ⟨⟨x, e.1⟩, Subtype.ext e.2⟩
    simpa [zero] using congrArg (Sheaf.part v 0) (h x)
  have a : (tens 𝔏 M).Φ.map u ≫ (copies M B).hom (copies M A) (𝟙 M) r = 𝟙 _ := (copies M A).ext (by simp [Copies.ι_hom_id, Copies.ι_hom_id_assoc, left])
  have b : (copies M B).hom (copies M A) (𝟙 M) r ≫ (tens 𝔏 M).Φ.map u + (tens 𝔏 M).Φ.map v ≫ (copies M D).hom (copies M B) (𝟙 M) t = 𝟙 _ :=
    (copies M B).ext fun x => by simpa [Copies.ι_hom_id, Copies.ι_hom_id_assoc] using congrArg (copies M B).ι (h x)
  have c : (copies M D).hom (copies M B) (𝟙 M) t ≫ (tens 𝔏 M).Φ.map v = 𝟙 _ := (copies M D).ext (by simp [Copies.ι_hom_id, Copies.ι_hom_id_assoc, right])
  apply (elF U).congr_map at a; apply (elF U).congr_map at b; apply (elF U).congr_map at c
  rw [(elF U).map_add, (elF U).map_comp] at b
  rw [(elF U).map_comp, (elF U).map_id] at a b c
  have deg {A B : X.Mod} (f : A ⟶ B) : f.hom ∈ A.homDeg B 0 := fun _ _ m => Mod.mem_of_eq B (f.map_mem m) (add_zero _).symm
  exact ⟨LeftInverse.injective fun x => congr(($a).hom x), _, deg ((elF U).map ((copies M B).hom (copies M A) (𝟙 M) r)), _,
    deg ((elF U).map ((copies M D).hom (copies M B) (𝟙 M) t)), fun x => congr(($b).hom x).trans (one_smul X.A x).symm, fun x => congr(($c).hom x).trans (one_smul X.A x).symm⟩⟩

theorem good_tens {g} (h : ((plain M).mod U).Good g) (N : Spectator.Sheaf 𝔏) : (((tens 𝔏 M).el U).obj N).Good g := by
  let c := (copies M N).map (elF U)
  refine (Mod.good_pi (L := fun _ : Fin _ => (plain M).mod U) |>.2 fun _ => h).retract ⟨.pi fun a => (c.π a).hom, fun m a _ => (c.π a).map_mem m⟩
    ⟨∑ a, (c.ι (finBasis k _ a)).hom ∘ₗ LinearMap.proj a, fun m => ?_⟩ fun m => ?_
  · rw [LinearMap.sum_apply]; exact sum_mem fun a _ => (c.ι _).map_mem (m a trivial)
  · have := congr(($(c.total)).hom m)
    rw [Mod.hom_sum, LinearMap.sum_apply] at this
    exact (LinearMap.sum_apply ..).trans this

end

variable [Nonneg 𝔏] (N)

structure Boxed (Z : GrMod (box 𝒜 𝔏).deg C) where
  at' (a : (X.prod (base k q)).G) : Copies (N.Part a.2) (fun c : k => M.act a.1 a.1 (algebraMap k _ c)) (Z.obj a)
  act (a b x y v) : (at' a).ι v ≫ Z.act a b (inl 𝒜 𝔏 x * inr 𝒜 𝔏 y) = M.act a.1 b.1 x ≫ (at' b).ι (N.partAct a.2 b.2 y v)

def boxed : GrMod (box 𝒜 𝔏).deg C := (tens _ M).total N.second

def isBoxed : Boxed M N (boxed M N) where
  at' a := (copies M (N.second.family.obj a.2)).map (GrMod.eval _ _ a.1)
  act a b x y v := (_ ≫= ((tens _ M).balanced N.second).act_mul a b x y).trans ((Category.assoc ..).symm.trans
    ((GrMod.congr_app ((copies M _).ι_hom_id (copies M _) (Sheaf.part (N.second.family.act a.2 b.2 y) 0) v) a.1 =≫ _).trans (GrMod.Hom.comm ..).symm))

variable {M N} {Z Z' : GrMod (box 𝒜 𝔏).deg C}

namespace Boxed

variable (h : Boxed M N Z) (h' : Boxed M' N' Z')

def map (U : C ⥤ D) [U.Additive] : Boxed (M.map U) N (Z.map U) :=
  ⟨fun a => (h.at' a).map U, fun a b x y v => (U.map_comp ..).symm.trans ((U.congr_map (h.act a b x y v)).trans (U.map_comp ..))⟩

theorem exists_hom (f : M ⟶ M') (u : N ⟶ N') : ∃ w : Z ⟶ Z', ∀ a v, (h.at' a).ι v ≫ w.app a = f.app a.1 ≫ (h'.at' a).ι (Sheaf.partMap u a.2 v) := by
  have e a := (h.at' a).ι_hom (h'.at' a) (f := f.app a.1) (fun _ => f.comm ..) (Sheaf.partMap u a.2)
  refine ⟨⟨fun a => (h.at' a).hom (h'.at' a) (f.app a.1) (Sheaf.partMap u a.2), fun a b => box_induction' (fun _ _ x _ y _ => (h.at' a).ext fun v => ?_)
    (by simp +contextual)⟩, e⟩
  rw [reassoc_of% h.act, e, reassoc_of% e, h'.act, f.comm_assoc, Sheaf.partMap_act]

def hom (f : M ⟶ M') (u : N ⟶ N') : Z ⟶ Z' := (h.exists_hom h' f u).choose

@[reassoc (attr := simp)] theorem ι_hom (f : M ⟶ M') (u : N ⟶ N') (a v) :
    (h.at' a).ι v ≫ (h.hom h' f u).app a = f.app a.1 ≫ (h'.at' a).ι (Sheaf.partMap u a.2 v) := (h.exists_hom h' f u).choose_spec a v

theorem ext {f g : Z ⟶ Z'} (e : ∀ a v, (h.at' a).ι v ≫ f.app a = (h.at' a).ι v ≫ g.app a) : f = g := GrMod.hom_ext fun a => (h.at' a).ext (e a)

def iso (h' : Boxed M N Z') : Z ≅ Z' := ⟨h.hom h' (𝟙 M) (𝟙 N), h'.hom h (𝟙 M) (𝟙 N), h.ext (by simp), h'.ext (by simp)⟩

end Boxed

variable (𝒜 C N) in
abbrev externalProductFunctor : GrMod 𝒜.deg C ⥤ GrMod (box 𝒜 𝔏).deg C where
  obj M := boxed M N
  map {M M'} f := (isBoxed M N).hom (isBoxed M' N) f (𝟙 N)
  map_id M := (isBoxed M N).ext (by simp)
  map_comp {M _ _} _ _ := (isBoxed M N).ext (by simp)

instance : (externalProductFunctor 𝒜 C N).Additive := ⟨fun {M _ _ _} => (isBoxed M N).ext (by simp)⟩

variable (𝒜 C) in
abbrev boxNat (u : N ⟶ N') : externalProductFunctor 𝒜 C N ⟶ externalProductFunctor 𝒜 C N' := ⟨fun M => (isBoxed M N).hom (isBoxed M N') (𝟙 M) u, fun M _ _ => (isBoxed M N).ext (by simp)⟩

end Tower

end

end ArthurParameters
