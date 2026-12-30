import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Functoriality
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.DirectImage

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function TensorProduct

variable {k : Type} [CommRing k] (X : Variety k) {Y : Variety k} (Λ : Type) [Ring Λ] [Algebra k Λ]

structure Rep extends X.Mod where
  act : Λ →ₐ[k] Module.End X.A carrier
  act_mem (r : Λ) {g : X.G} {m : carrier} : m ∈ deg g → act r m ∈ deg g

instance : CoeSort (X.Rep Λ) Type := ⟨fun E => E.carrier⟩

namespace Rep
variable {X Λ} (E F : X.Rep Λ) {G : X.Rep Λ} {g h : X.G} {ι : Type}

instance (priority := 100) instModuleCarrier : Module Λ E := .compHom E E.act.toRingHom

theorem smul_def (r : Λ) (m : E) : r • m = E.act r m := rfl

instance (priority := 100) : SMulCommClass Λ X.A E := ⟨fun r => (E.act r).map_smul⟩
instance (priority := 100) : SMulCommClass X.A Λ E := .symm ..
instance (priority := 100) instIsScalarTowerCarrier : IsScalarTower k Λ E := ⟨fun c r m => by simp [smul_def]⟩

@[simps] def op (r : Λ) : E.toMod ⟶ E.toMod := ⟨E.act r, E.act_mem r⟩

structure Hom where
  mod : E.toMod ⟶ F.toMod
  comm (r : Λ) (m : E) : mod (E.act r m) = F.act r (mod m)

attribute [simp] Hom.comm

instance instCategory : Category (X.Rep Λ) where
  Hom := Hom
  id _ := ⟨𝟙 _, fun _ _ => rfl⟩
  comp u v := ⟨u.mod ≫ v.mod, by simp⟩

section
variable {E F}

abbrev Hom.hom (u : Hom E F) : E →ₗ[X.A] F := u.mod.hom

instance : CoeFun (E ⟶ F) fun _ => E → F := ⟨fun u => u.mod.hom⟩

theorem mod_injective : Injective fun u : E ⟶ F => u.mod := by rintro ⟨⟩ ⟨⟩ h; congr

@[ext] theorem hom_ext {u v : E ⟶ F} (h : ∀ m, u m = v m) : u = v := mod_injective (Mod.hom_ext h)
@[simp] theorem mod_id : (𝟙 E : E ⟶ E).mod = 𝟙 _ := rfl
@[simp] theorem mod_comp (u : E ⟶ F) (v : F ⟶ G) : (u ≫ v).mod = u.mod ≫ v.mod := rfl

theorem Hom.op_comp (u : E ⟶ F) (r : Λ) : E.op r ≫ u.mod = u.mod ≫ F.op r := Mod.hom_ext (u.comm r)

instance : Zero (E ⟶ F) := ⟨0, by simp⟩
instance : Add (E ⟶ F) := ⟨fun u v => ⟨u.mod + v.mod, by simp⟩⟩
instance : Neg (E ⟶ F) := ⟨fun u => ⟨-u.mod, by simp⟩⟩
instance : Sub (E ⟶ F) := ⟨fun u v => ⟨u.mod - v.mod, by simp⟩⟩
instance : SMul k (E ⟶ F) := ⟨fun c u => ⟨c • u.mod, by simp⟩⟩
instance : SMul ℕ (E ⟶ F) := ⟨fun c u => ⟨c • u.mod, by simp⟩⟩
instance : SMul ℤ (E ⟶ F) := ⟨fun c u => ⟨c • u.mod, by simp⟩⟩

instance : AddCommGroup (E ⟶ F) :=
  mod_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

@[simp] theorem mod_zero : (0 : E ⟶ F).mod = 0 := rfl
@[simp] theorem mod_add (u v : E ⟶ F) : (u + v).mod = u.mod + v.mod := rfl
@[simp] theorem mod_neg (u : E ⟶ F) : (-u).mod = -u.mod := rfl
@[simp] theorem mod_sub (u v : E ⟶ F) : (u - v).mod = u.mod - v.mod := rfl
@[simp] theorem mod_smul (c : k) (u : E ⟶ F) : (c • u).mod = c • u.mod := rfl
@[simp] theorem mod_sum {ι : Type*} (s : Finset ι) (u : ι → (E ⟶ F)) : (∑ i ∈ s, u i).mod = ∑ i ∈ s, (u i).mod :=
  map_sum (AddMonoidHom.mk' (fun u : E ⟶ F => u.mod) mod_add) u s

instance : Module k (E ⟶ F) := Injective.module k (AddMonoidHom.mk' (fun u : E ⟶ F => u.mod) mod_add) mod_injective mod_smul
instance instPreadditive : Preadditive (X.Rep Λ) where
instance instLinear : Linear k (X.Rep Λ) where

variable (X Λ) in
abbrev forget : X.Rep Λ ⥤ X.Mod where
  obj := toMod
  map u := u.mod

instance : (forget X Λ).Faithful := ⟨fun h => mod_injective h⟩
instance : (forget X Λ).Additive where
instance : (forget X Λ).Linear k where

def isoOfBijective (u : E ⟶ F) (h : Bijective u.hom) : E ≅ F where
  hom := u
  inv := ⟨(Mod.isoOfBijective u.mod h).inv, fun r m => h.1 <| by
    have e (n : F) : u ((Mod.isoOfBijective u.mod h).inv n) = n := Mod.hom_inv_apply (Mod.isoOfBijective u.mod h) n
    simp [e]⟩
  hom_inv_id := mod_injective (Mod.isoOfBijective u.mod h).hom_inv_id
  inv_hom_id := mod_injective (Mod.isoOfBijective u.mod h).inv_hom_id

@[simp] theorem isoOfBijective_hom (u : E ⟶ F) (h) : (isoOfBijective u h).hom = u := rfl

theorem bijective_iso (e : E ≅ F) : Bijective e.hom.hom := (Mod.equiv ((forget X Λ).mapIso e)).bijective

@[simps] def Hom.lin (u : E ⟶ F) : E →ₗ[Λ] F := ⟨⟨u, map_add _⟩, u.comm⟩

end

@[ext] structure Part (g : X.G) : Type where
  val : E
  mem : val ∈ E.deg g

namespace Part
variable {E}

instance instZero : Zero (E.Part g) := ⟨0, zero_mem _⟩
instance instAdd : Add (E.Part g) := ⟨fun m n => ⟨m.1 + n.1, add_mem m.2 n.2⟩⟩
instance instNeg : Neg (E.Part g) := ⟨fun m => ⟨-m.1, neg_mem m.2⟩⟩
instance instSub : Sub (E.Part g) := ⟨fun m n => ⟨m.1 - n.1, sub_mem m.2 n.2⟩⟩
instance instSMulNat : SMul ℕ (E.Part g) := ⟨fun c m => ⟨c • m.1, nsmul_mem m.2 c⟩⟩
instance instSMulInt : SMul ℤ (E.Part g) := ⟨fun c m => ⟨c • m.1, zsmul_mem m.2 c⟩⟩
instance instSMul : SMul k (E.Part g) := ⟨fun c m => ⟨c • m.1, Submodule.smul_mem _ c m.2⟩⟩
instance : SMul Λ (E.Part g) := ⟨fun r m => ⟨E.act r m.1, E.act_mem r m.2⟩⟩

theorem val_injective : Injective (val : E.Part g → E) := fun _ _ => Part.ext

instance instAddCommGroup : AddCommGroup (E.Part g) :=
  val_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

@[simp] theorem val_zero : (0 : E.Part g).val = 0 := rfl
@[simp] theorem val_add (m n : E.Part g) : (m + n).val = m.val + n.val := rfl
@[simp] theorem val_neg (m : E.Part g) : (-m).val = -m.val := rfl
@[simp] theorem val_sub (m n : E.Part g) : (m - n).val = m.val - n.val := rfl
@[simp] theorem val_nsmul (c : ℕ) (m : E.Part g) : (c • m).val = c • m.val := rfl
@[simp] theorem val_zsmul (c : ℤ) (m : E.Part g) : (c • m).val = c • m.val := rfl
@[simp] theorem val_scalar (c : k) (m : E.Part g) : (c • m).val = c • m.val := rfl
@[simp] theorem val_smul (r : Λ) (m : E.Part g) : (r • m).val = E.act r m.val := rfl
@[simp] theorem val_eq_zero {m : E.Part g} : m.val = 0 ↔ m = 0 := val_injective.eq_iff' rfl
@[simp] theorem val_sum {ι : Type*} (s : Finset ι) (m : ι → E.Part g) : (∑ i ∈ s, m i).val = ∑ i ∈ s, (m i).val :=
  map_sum (AddMonoidHom.mk' (val : E.Part g → E) val_add) m s

instance instModule : Module k (E.Part g) := Injective.module k (AddMonoidHom.mk' (val : E.Part g → E) val_add) val_injective val_scalar
instance : Module Λ (E.Part g) := Injective.module Λ (AddMonoidHom.mk' (val : E.Part g → E) val_add) val_injective val_smul
instance instIsScalarTower : IsScalarTower k Λ (E.Part g) := ⟨fun _ _ _ => by ext; simp⟩

theorem subsingleton_iff : Subsingleton (E.Part g) ↔ E.deg g = ⊥ :=
  ⟨fun h => eq_bot_iff.2 fun m hm => congrArg val (h.elim ⟨m, hm⟩ 0), fun h => subsingleton_of_forall_eq 0 fun m => Part.ext (h.le m.2)⟩

end Part

section
variable {E F} {u : E ⟶ F} {v : F ⟶ G}

def Hom.part (u : E ⟶ F) (g : X.G) : E.Part g →ₗ[Λ] F.Part g where
  toFun m := ⟨u m.1, u.mod.map_mem m.2⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem val_part (u : E ⟶ F) (m : E.Part g) : (u.part g m).val = u m.val := rfl

theorem part_injective (h : Injective u.hom) (g : X.G) : Injective (u.part g) := fun _ _ e => Part.ext (h congr(($e).val))

theorem mem_range_part {n : F.Part g} : n ∈ Set.range (u.part g) ↔ n.val ∈ Set.range u.hom :=
  ⟨fun ⟨m, e⟩ => ⟨m.1, congr(($e).val)⟩, fun h => let ⟨m, hm, e⟩ := Mod.exists_preimage u.mod n.2 h; ⟨⟨m, hm⟩, Part.ext e⟩⟩

theorem part_surjective (h : Surjective u.hom) (g : X.G) : Surjective (u.part g) := fun _ => mem_range_part.2 (h _)

theorem part_exact (h : Exact u.hom v.hom) (g : X.G) : Exact (u.part g) (v.part g) := fun n =>
  Part.val_eq_zero.symm.trans ((h n.val).trans mem_range_part.symm)

end

def mulPart (s : X.Form) (g h : X.G) (e : g + s.deg = h := by first | rfl | abel | module) : E.Part g →ₗ[Λ] E.Part h where
  toFun m := ⟨s.val • m.1, E.smul_mem' s.mem m.2 ((add_comm ..).trans e)⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem val_mulPart (s : X.Form) (e : g + s.deg = h) (m : E.Part g) : (E.mulPart s g h e m).val = s.val • m.val := rfl

def partCongr (e : g = h) : E.Part g ≃ₗ[Λ] E.Part h where
  toFun m := ⟨m.1, e ▸ m.2⟩
  invFun m := ⟨m.1, e ▸ m.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem val_partCongr (e : g = h) (m : E.Part g) : (E.partCongr e m).val = m.val := rfl

@[simps] def actOf {M : X.Mod} (a : Λ → M →ₗ[X.A] M) (add : ∀ r s m, a (r + s) m = a r m + a s m) (mul : ∀ r s m, a (r * s) m = a r (a s m))
    (scalar : ∀ (c : k) m, a (algebraMap k Λ c) m = c • m) : Λ →ₐ[k] Module.End X.A M where
  toFun := a
  map_one' := LinearMap.ext (by simpa using scalar 1)
  map_zero' := LinearMap.ext (by simpa using scalar 0)
  map_mul' r s := LinearMap.ext (mul r s)
  map_add' r s := LinearMap.ext (add r s)
  commutes' c := LinearMap.ext (scalar c)

section
variable (T : X.Mod ⥤ Y.Mod) [T.Additive] [T.Linear k]

def actOn : Λ →ₐ[k] Module.End Y.A (T.obj E.toMod) := actOf (fun r => (T.map (E.op r)).hom)
  (fun r s m => by rw [show E.op (r + s) = E.op r + E.op s by ext; simp, T.map_add]; rfl)
  (fun r s m => by rw [show E.op (r * s) = E.op s ≫ E.op r by ext; simp, T.map_comp]; rfl)
  fun c m => by rw [show E.op (algebraMap k Λ c) = c • 𝟙 _ by ext; simp, T.map_smul, T.map_id]; rfl

theorem actOn_apply (r : Λ) : E.actOn T r = (T.map (E.op r)).hom := rfl

abbrev apply : Y.Rep Λ := ⟨T.obj E.toMod, E.actOn T, fun r => (T.map (E.op r)).map_mem⟩

variable {E F} in
abbrev applyMap (u : E ⟶ F) : E.apply T ⟶ F.apply T :=
  ⟨T.map u.mod, fun r m => congr($(show T.map (E.op r) ≫ T.map u.mod = T.map u.mod ≫ T.map (F.op r) by simp only [← T.map_comp, u.op_comp]).hom m)⟩

end

abbrev twist (g : X.G) : X.Rep Λ := ⟨E.toMod.twist g, E.act, fun r _ _ => E.act_mem r⟩

variable {E F} in
abbrev twistMap (u : E ⟶ F) (g : X.G) : E.twist g ⟶ F.twist g := ⟨Mod.twistMap u.mod g, u.comm⟩

def twistPart (g h : X.G) : (E.twist g).Part h ≃ₗ[Λ] E.Part (h + g) where
  toFun m := ⟨m.1, m.2⟩
  invFun m := ⟨m.1, m.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def twistZero : E.twist 0 ≅ E := isoOfBijective ⟨E.toMod.twistZero.hom, fun _ _ => rfl⟩ bijective_id

def twistTwist (g h l : X.G) (e : g + h = l := by first | rfl | abel | module) : (E.twist g).twist h ≅ E.twist l :=
  isoOfBijective ⟨(E.toMod.twistTwist g h l e).hom, fun _ _ => rfl⟩ bijective_id

abbrev mul (s : X.Form) : E ⟶ E.twist s.deg := ⟨E.toMod.mul s, fun r m => ((E.act r).map_smul s.val m).symm⟩

instance (i : ℕ) : (Mod.functorH X i).Additive := ⟨Mod.hom_injective (mapH_add ..)⟩

instance (i : ℕ) : (Mod.functorH X i).Linear k := ⟨fun u c => Mod.hom_injective <|
  (congrArg (X.mapH i) (algebraMap_smul X.A c u.hom).symm).trans (mapH_smul ..)⟩

abbrev H (i : ℕ) : X.Rep Λ := ⟨E.toMod.H i, E.actOn (Mod.functorH X i), (E.apply (Mod.functorH X i)).act_mem⟩

theorem act_H (i : ℕ) (r : Λ) : (E.H i).act r = X.mapH i (E.act r) := rfl

variable {E F} in
abbrev mapH (u : E ⟶ F) (i : ℕ) : E.H i ⟶ F.H i := ⟨Mod.mapH u.mod i, (applyMap (Mod.functorH X i) u).comm⟩

abbrev toH : E ⟶ E.H 0 := ⟨E.toMod.toH, fun _ _ => rfl⟩

instance (f : Map Y X) [f.Linear] : f.pullFunctor.Linear k := ⟨fun u c => f.pull_ext (by simp [f.toPull_smul])⟩

abbrev pull (f : Map Y X) [f.Linear] : Y.Rep Λ := ⟨f.pull E.toMod, E.actOn f.pullFunctor, (E.apply f.pullFunctor).act_mem⟩

theorem act_toPull (f : Map Y X) [f.Linear] (r : Λ) (m : E) : (E.pull f).act r (f.toPull E m) = f.toPull E (E.act r m) := rfl

variable {E F} in
abbrev pullMap (u : E ⟶ F) (f : Map Y X) [f.Linear] : E.pull f ⟶ F.pull f := ⟨f.pullMap u.mod, (applyMap f.pullFunctor u).comm⟩

abbrev push (f : Map X Y) [f.Linear] : Y.Rep Λ := ⟨f.push E.toMod, E.actOn f.pushFunctor, (E.apply f.pushFunctor).act_mem⟩

theorem fromPush_act (f : Map X Y) [f.Linear] (r : Λ) (m : f.push E.toMod) :
    f.fromPush E.toMod ((E.push f).act r m) = E.act r (f.fromPush E.toMod m) := f.fromPush_pushMap (E.op r) m

variable {E F} in
abbrev pushMap (u : E ⟶ F) (f : Map X Y) [f.Linear] : E.push f ⟶ F.push f := ⟨f.pushMap u.mod, (applyMap f.pushFunctor u).comm⟩

def pushPart (f : Map X Y) [f.Linear] (g : Y.G) : (E.push f).Part g ≃ₗ[Λ] E.Part (f.deg g) where
  toFun m := ⟨f.fromPush _ m.1, f.fromPush_mem m.2⟩
  invFun m := ⟨f.toPush _ g ⟨m.1, m.2⟩, f.toPush_mem ..⟩
  left_inv m := Part.ext (f.toPush_fromPush m.2)
  right_inv _ := Part.ext (f.fromPush_toPush ..)
  map_add' m n := Part.ext (map_add _ m.1 n.1)
  map_smul' r m := Part.ext (E.fromPush_act f r m.1)

abbrev tensorFunctor (V : X.Mod) : X.Mod ⥤ X.Mod where
  obj M := M.tensor V
  map u := Mod.tensorMap u (𝟙 V)
  map_id _ := Mod.hom_injective TensorProduct.map_id
  map_comp u v := Mod.hom_injective (LinearMap.rTensor_comp V v.hom u.hom)

instance (V : X.Mod) : (tensorFunctor V).Additive := ⟨Mod.hom_injective (map_add_left ..)⟩
instance (V : X.Mod) : (tensorFunctor V).Linear k := ⟨fun _ _ => Mod.hom_injective (ext' fun _ _ => rfl)⟩

abbrev tensor (V : X.Mod) : X.Rep Λ := ⟨E.toMod.tensor V, E.actOn (tensorFunctor V), (E.apply (tensorFunctor V)).act_mem⟩

theorem act_tmul (V : X.Mod) (r : Λ) (m : E) (v : V) : (E.tensor V).act r (m ⊗ₜ v) = E.act r m ⊗ₜ v := rfl

variable {E F} in
abbrev tensorMap {V W : X.Mod} (u : E ⟶ F) (v : V ⟶ W) : E.tensor V ⟶ F.tensor W := ⟨Mod.tensorMap u.mod v, fun r m =>
  m.inductionOn (fun m n => congrArg (· ⊗ₜ[X.A] v n) (u.comm r m)) fun _ _ a b => by simp only [map_add, a, b]⟩

section
variable (S : Submodule X.A E) [E.Homog S] (hS : ∀ r, ∀ m ∈ S, E.act r m ∈ S)

def actSub : Λ →ₐ[k] Module.End X.A S :=
  actOf (M := E.toMod.sub S) (fun r => (E.act r).restrict (hS r)) (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) fun _ _ => by ext; simp

@[simp] theorem val_actSub (r : Λ) (m : S) : (E.actSub S hS r m).1 = E.act r m := rfl

abbrev sub : X.Rep Λ := ⟨E.toMod.sub S, E.actSub S hS, fun r _ _ => E.act_mem r⟩

abbrev incl : E.sub S hS ⟶ E := ⟨E.toMod.incl S, fun _ _ => rfl⟩

def actQuot : Λ →ₐ[k] Module.End X.A (E ⧸ S) := actOf (M := E.toMod.quot S) (fun r => S.mapQ S (E.act r) (hS r))
  (fun _ _ => S.mkQ_surjective.forall.2 (by simp)) (fun _ _ => S.mkQ_surjective.forall.2 (by simp)) fun _ => S.mkQ_surjective.forall.2 (by simp)

@[simp] theorem actQuot_mk (r : Λ) (m : E) : E.actQuot S hS r (Submodule.Quotient.mk m) = Submodule.Quotient.mk (E.act r m) := rfl

abbrev quot : X.Rep Λ := ⟨E.toMod.quot S, E.actQuot S hS, fun r => (Mod.quotMap (E.op r) S S (hS r)).map_mem⟩

abbrev toQuot : E ⟶ E.quot S hS := ⟨E.toMod.toQuot S, fun _ _ => rfl⟩

variable {E F S hS}

abbrev lift (u : F ⟶ E) (h : ∀ m, u m ∈ S) : F ⟶ E.sub S hS := ⟨Mod.lift u.mod S h, fun r m => Subtype.ext (u.comm r m)⟩

abbrev desc (u : E ⟶ F) (h : S ≤ u.hom.ker) : E.quot S hS ⟶ F := ⟨Mod.desc u.mod S h, fun r => S.mkQ_surjective.forall.2 (u.comm r)⟩

theorem act_ker (u : E ⟶ F) (r : Λ) : ∀ m ∈ u.mod.hom.ker, E.act r m ∈ u.mod.hom.ker := by simp +contextual
theorem act_range (u : E ⟶ F) (r : Λ) : ∀ m ∈ u.mod.hom.range, F.act r m ∈ u.mod.hom.range := fun _ ⟨m, e⟩ => ⟨_, e ▸ u.comm r m⟩

abbrev ker (u : E ⟶ F) : X.Rep Λ := E.sub u.mod.hom.ker (act_ker u)
abbrev image (u : E ⟶ F) : X.Rep Λ := F.sub u.mod.hom.range (act_range u)
abbrev coker (u : E ⟶ F) : X.Rep Λ := F.quot u.mod.hom.range (act_range u)
abbrev fromKer (u : E ⟶ F) : ker u ⟶ E := E.incl ..
abbrev toCoker (u : E ⟶ F) : F ⟶ coker u := F.toQuot ..
abbrev toImage (u : E ⟶ F) : E ⟶ image u := lift u fun m => ⟨m, rfl⟩
abbrev fromImage (u : E ⟶ F) : image u ⟶ F := F.incl ..

end

theorem act_smul_top (I : Ideal X.A) (r : Λ) : ∀ m ∈ I • (⊤ : Submodule X.A E), E.act r m ∈ I • (⊤ : Submodule X.A E) :=
  Submodule.smul_top_le_comap_smul_top I (E.act r)

abbrev modIdeal (I : Ideal X.A) [X.Homog I] : X.Rep Λ := E.quot (I • ⊤) (E.act_smul_top I)

def actProd : Λ →ₐ[k] Module.End X.A (E × F) :=
  actOf (M := E.toMod.prod F.toMod) (fun r => (E.act r).prodMap (F.act r)) (by simp) (by simp) (by simp)

@[simp] theorem actProd_apply (r : Λ) (m : E × F) : E.actProd F r m = (E.act r m.1, F.act r m.2) := rfl

abbrev prod : X.Rep Λ := ⟨E.toMod.prod F.toMod, E.actProd F, fun r => (Mod.prodMap (E.op r) (F.op r)).map_mem⟩
abbrev fst : E.prod F ⟶ E := ⟨Mod.fst .., fun _ _ => rfl⟩
abbrev snd : E.prod F ⟶ F := ⟨Mod.snd .., fun _ _ => rfl⟩
abbrev inl : E ⟶ E.prod F := ⟨Mod.inl .., by simp⟩
abbrev inr : F ⟶ E.prod F := ⟨Mod.inr .., by simp⟩

variable {E F}

abbrev pair (u : G ⟶ E) (v : G ⟶ F) : G ⟶ E.prod F := ⟨Mod.pair u.mod v.mod, by simp⟩
abbrev copair (u : E ⟶ G) (v : F ⟶ G) : E.prod F ⟶ G := ⟨Mod.copair u.mod v.mod, by simp⟩

variable [Finite ι] (L : ι → X.Rep Λ)

def actPi : Λ →ₐ[k] Module.End X.A (∀ i, L i) := actOf (M := .pi fun i => (L i).toMod) (fun r => .pi fun i => (L i).act r ∘ₗ .proj i)
  (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) fun _ _ => by ext; simp

@[simp] theorem actPi_apply (r : Λ) (m : ∀ i, L i) (i : ι) : actPi L r m i = (L i).act r (m i) := rfl

abbrev pi : X.Rep Λ := ⟨.pi fun i => (L i).toMod, actPi L, fun r => (Mod.piMap fun i => (L i).op r).map_mem⟩
abbrev piProj (i : ι) : pi L ⟶ L i := ⟨Mod.piProj (fun i => (L i).toMod) i, fun _ _ => rfl⟩

variable {L} in
abbrev piLift (u : ∀ i, E ⟶ L i) : E ⟶ pi L := ⟨Mod.piLift fun i => (u i).mod, fun r m => funext fun i => (u i).comm r m⟩

end Rep
end RamanujanBound.Variety
