import Gln.GaussianModel.Cohomology.Classes.GradedModules
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.AbelianCategory
import Gln.GaussianModel.Ramanujan.Module.Large.Sums
import Gln.GaussianModel.Ramanujan.Sheaf.Elements

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Function RamanujanBound RamanujanBound.Variety RamanujanBound.Variety.Rep

variable {k : Type} [CommRing k] {X Y : Variety k} {Λ : Type} [Ring Λ] [Algebra k Λ] {E F G : X.Rep Λ} {u : E ⟶ F} {v : F ⟶ G} {a b : X.G}

theorem isZero_rep : IsZero E ↔ Subsingleton E := by
  rw [IsZero.iff_id_eq_zero, subsingleton_iff_forall_eq 0]
  exact ⟨fun e m => congr($e m), fun e => Variety.Rep.hom_ext e⟩

theorem comp_eq_zero (e : Exact u.hom v.hom) : u ≫ v = 0 := Variety.Rep.hom_ext e.apply_apply_eq_zero

theorem mono_rep (u : E ⟶ F) : Mono u ↔ Function.Injective u.hom := by
  refine ⟨fun _ => (injective_iff_map_eq_zero _).2 fun m hm => ?_, fun i => ⟨fun _ _ e => Variety.Rep.hom_ext fun m => i congr($e m)⟩⟩
  exact congr($(zero_of_comp_mono u (comp_eq_zero (u := fromKer u) (Mod.exact_incl u.mod))) ⟨m, hm⟩)

theorem epi_rep (u : E ⟶ F) : Epi u ↔ Surjective u.hom := by
  refine ⟨fun _ n => (Mod.exact_toQuot u.mod n).1 ?_, fun s => ⟨fun _ _ e => Variety.Rep.hom_ext (s.forall.2 fun m => congr($e m))⟩⟩
  exact congr($(zero_of_epi_comp u (comp_eq_zero (v := toCoker u) (Mod.exact_toQuot u.mod))) n)

def isKernel (e : Exact u.hom v.hom) (i : Function.Injective u.hom) : IsLimit (KernelFork.ofι u (comp_eq_zero e)) :=
  have := (mono_rep u).2 i
  KernelFork.IsLimit.ofι' _ _ fun w h => Classical.indefiniteDescription _ <| by
    obtain ⟨l, z⟩ := Mod.exists_lift w.mod i fun m => (e _).1 congr($h m)
    have z m : u (l m) = w m := congr($z m)
    exact ⟨⟨l, fun r m => i (by simp [z])⟩, Variety.Rep.hom_ext z⟩

def isCokernel (e : Exact u.hom v.hom) (s : Surjective v.hom) : IsColimit (CokernelCofork.ofπ v (comp_eq_zero e)) :=
  have := (epi_rep v).2 s
  CokernelCofork.IsColimit.ofπ' _ _ fun w h => Classical.indefiniteDescription _ <| by
    obtain ⟨l, z⟩ := Mod.exists_desc w.mod s fun n hn => by obtain ⟨m, rfl⟩ := (e n).1 hn; exact congr($h m)
    have z m : l (v m) = w m := congr($z m)
    exact ⟨⟨l, fun r => s.forall.2 fun m => by rw [← v.comm, z, z, w.comm]⟩, Variety.Rep.hom_ext z⟩

abbrev toGr (E : X.Rep Λ) : GrMod X.deg (ModuleCat.{0} Λ) :=
  .mk' (fun a => .of Λ (E.Part a)) (fun a b x h => ModuleCat.ofHom (E.mulPart ⟨_, x, h⟩ a b (add_sub_cancel ..)))
    (by intros; ext; simp [add_smul]) (by intros; ext; simp) (by intros; ext; simp [mul_smul])

theorem toGr_act {x : X.A} (h : x ∈ X.deg (b - a)) (m : E.Part a) : Part.val ((toGr E).act a b x m) = x • m.1 := by
  rw [GrMod.mk'_act h]; rfl

variable (X Λ) in
abbrev parts : X.Rep Λ ⥤ GrMod X.deg (ModuleCat.{0} Λ) where
  obj := toGr
  map u := ⟨fun a => ModuleCat.ofHom (u.part a), fun _ _ _ => ModuleCat.hom_ext <| LinearMap.ext fun m => Rep.Part.ext (u.hom.map_smul _ m.1)⟩

instance : (parts X Λ).Additive where

instance : (parts X Λ).Faithful := ⟨fun e => mod_injective <| Mod.hom_ext' fun g m h => congr(Part.val (GrMod.Hom.app $e g ⟨m, h⟩))⟩

instance : (parts X Λ).Full := ⟨fun {E F} f => by
  let p (g : X.G) : E.Part g →ₗ[Λ] F.Part g := (f.app g).hom
  let u : E.toMod ⟶ F.toMod := Mod.homOfParts (fun g => .mk' (fun m => ⟨_, (p g ⟨m.1, m.2⟩).2⟩) fun m n =>
    Subtype.ext congr($((p g).map_add ⟨m.1, m.2⟩ ⟨n.1, n.2⟩).1)) fun g h x hx m => by
      have hx' : x ∈ X.deg (g + h - h) := by simpa
      exact congr((p _ $(Rep.Part.ext (toGr_act hx' ⟨m.1, m.2⟩).symm)).1).trans
        (congr(Part.val ($(f.comm h (g + h) x) (⟨m.1, m.2⟩ : E.Part h))).trans (toGr_act hx' _))
  have e {g} (m : E.Part g) : u m.1 = (p g m).1 := Mod.homOfParts_apply _ _ m.2
  refine ⟨⟨u, fun r => E.toMod.induction (fun g m h => ?_) (by simp +contextual)⟩, GrMod.hom_ext fun g => ModuleCat.hom_ext <| LinearMap.ext fun m => Rep.Part.ext (e m)⟩
  exact (e (r • ⟨m, h⟩)).trans (by rw [map_smul, Part.val_smul, ← e])⟩

section
variable {N N' : GrMod X.deg (ModuleCat.{0} Λ)}

def defect (N : GrMod X.deg (ModuleCat.{0} Λ)) (c : k) : N ⟶ N :=
  (show N ⟶ N from (Axes.centerF X.deg _ ⟨algebraMap k X.A c, Subring.mem_center_iff.2 fun _ => mul_comm ..⟩).app N) -
    ⟨fun _ => ModuleCat.ofHom ⟨⟨(algebraMap k Λ c • ·), smul_add _⟩, fun r m => by simp [smul_smul, Algebra.commutes]⟩,
      fun a b x => ModuleCat.hom_ext <| LinearMap.ext fun m => ((N.act a b x).hom.map_smul _ m).symm⟩

theorem defect_comp (f : N ⟶ N') (c : k) : defect N c ≫ f = f ≫ defect N' c := GrMod.hom_ext fun a => ModuleCat.hom_ext <| LinearMap.ext fun m =>
  ((f.app a).hom.map_sub ..).trans congr($(f.comm a a (algebraMap k X.A c)) m - $((f.app a).hom.map_smul (algebraMap k Λ c) m))

def IsLin (N : GrMod X.deg (ModuleCat.{0} Λ)) : Prop := ∀ c, defect N c = 0

theorem isLin_iff : IsLin N ↔ ∀ c a m, N.act a a (algebraMap k X.A c) m = algebraMap k Λ c • m := forall_congr' fun _ =>
  ⟨fun h a m => sub_eq_zero.1 congr(GrMod.Hom.app $h a m), fun h => GrMod.hom_ext fun a => ModuleCat.hom_ext <| LinearMap.ext fun m => sub_eq_zero.2 (h a m)⟩

theorem isLin_toGr (E : X.Rep Λ) : IsLin (toGr E) := isLin_iff.2 fun c a (m : E.Part a) =>
  Rep.Part.ext <| (toGr_act (by simpa using SetLike.algebraMap_mem_graded X.deg c) m).trans (by simp)

theorem IsLin.essImage (h : IsLin N) : (parts X Λ).essImage N := by
  let o a : N.obj a →+ N.mod (𝟭 _) := N.of (𝟭 _) a
  have op (r : Λ) a m : N.op (𝟭 _) r (o a m) = o a (r • m) := N.op_of (𝟭 _) r m
  have act {a b x} (hx : x ∈ X.deg (b - a)) m : o b (N.act a b x m) = x • o a m := N.of_act (𝟭 _) hx m
  have ind {P : N.mod (𝟭 _) → Prop} (of : ∀ a m, P (o a m)) (add : ∀ m n, P m → P n → P (m + n)) : ∀ m, P m := GrMod.mod_induction of add
  let E : X.Rep Λ := ⟨N.mod (𝟭 _), actOf (fun r => (N.op (𝟭 _) r).hom)
    (fun r s => ind (by simp [op, add_smul]) (by simp +contextual [add_add_add_comm])) (fun r s => ind (by simp [op, mul_smul]) (by simp +contextual))
    fun c => ind (fun a m => by rw [op, ← isLin_iff.1 h, act (by simpa using SetLike.algebraMap_mem_graded X.deg c), algebraMap_smul]) (by simp +contextual),
    fun r => (N.op (𝟭 _) r).map_mem⟩
  let f a : N.obj a →ₗ[Λ] E.Part a := ⟨⟨fun m => ⟨o a m, N.of_mem (𝟭 _) m⟩, fun _ _ => Rep.Part.ext (map_add ..)⟩, fun r m => Rep.Part.ext (op ..).symm⟩
  let g : N ⟶ toGr E := GrMod.homMk (fun a => ModuleCat.ofHom (f a)) fun a b x hx => ModuleCat.hom_ext <| LinearMap.ext fun m =>
    Rep.Part.ext ((act hx m).trans (toGr_act hx (f a m)).symm)
  have : IsIso g := (GrMod.isIso_iff _).2 fun a => (ConcreteCategory.isIso_iff_bijective _).2 <| show Bijective (f a) from
    ⟨fun _ _ e => N.of_injective (𝟭 _) a (congrArg Part.val e), fun (m : E.Part a) => ((N.mem_deg (𝟭 _)).1 m.2).imp fun n e => Rep.Part.ext (x := f a n) e⟩
  exact ⟨E, ⟨(asIso g).symm⟩⟩

end

section
variable {J : Type} [SmallCategory J]

instance : CreatesLimitsOfShape J (parts X Λ) := ⟨fun {K} =>
  have h : IsLin (limit (K ⋙ parts X Λ)) := fun c => limit.hom_ext fun j => by
    rw [defect_comp, show defect ((K ⋙ parts X Λ).obj j) c = 0 from isLin_toGr _ c, comp_zero, zero_comp]
  createsLimitOfFullyFaithfulOfIso _ h.essImage.getIso⟩

instance : CreatesColimitsOfShape J (parts X Λ) := ⟨fun {K} =>
  have h : IsLin (colimit (K ⋙ parts X Λ)) := fun c => colimit.hom_ext fun j => by
    rw [← defect_comp, show defect ((K ⋙ parts X Λ).obj j) c = 0 from isLin_toGr _ c, comp_zero, zero_comp]
  createsColimitOfFullyFaithfulOfIso _ h.essImage.getIso⟩

end

instance : HasLimitsOfSize.{0, 0} (X.Rep Λ) := ⟨fun _ _ => hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (parts X Λ)⟩
instance : HasColimitsOfSize.{0, 0} (X.Rep Λ) := ⟨fun _ _ => hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (parts X Λ)⟩

instance : Abelian (X.Rep Λ) where
  normalMonoOfMono u h := ⟨_, _, _, isKernel (v := toCoker u) (Mod.exact_toQuot u.mod) ((mono_rep u).1 h)⟩
  normalEpiOfEpi u h := ⟨_, _, _, isCokernel (u := fromKer u) (Mod.exact_incl u.mod) ((epi_rep u).1 h)⟩

instance : HasFiniteBiproducts (X.Rep Λ) := Abelian.hasFiniteBiproducts
instance : PreservesFiniteLimits (parts X Λ) := ⟨fun _ => inferInstance⟩
instance : PreservesFiniteColimits (parts X Λ) := ⟨fun _ => inferInstance⟩
instance (ι : Type) : HasExactColimitsOfShape (Discrete ι) (X.Rep Λ) := .domain_of_functor _ (parts X Λ)
instance (ι : Type) : HasExactLimitsOfShape (Discrete ι) (X.Rep Λ) := .domain_of_functor _ (parts X Λ)

def kernelIso (u : E ⟶ F) : kernel u ≅ Rep.ker u := limit.isoLimitCone ⟨_, isKernel (u := fromKer u) (Mod.exact_incl u.mod) Subtype.val_injective⟩

def cokernelIso (u : E ⟶ F) : cokernel u ≅ Rep.coker u :=
  colimit.isoColimitCocone ⟨_, isCokernel (v := toCoker u) (Mod.exact_toQuot u.mod) (Submodule.mkQ_surjective _)⟩

theorem exact_rep (S : ShortComplex (X.Rep Λ)) : S.Exact ↔ Exact S.f.hom S.g.hom := by
  rw [S.exact_iff_of_forks (isKernel (u := fromKer S.g) (Mod.exact_incl S.g.mod) Subtype.val_injective)
    (isCokernel (v := toCoker S.f) (Mod.exact_toQuot S.f.mod) (Submodule.mkQ_surjective _))]
  refine ⟨fun e => (Mod.exact_iff _ _).2 ⟨congr($(S.zero).mod), fun _ n _ h => (Mod.exact_toQuot S.f.mod n).1 congr($e ⟨n, h⟩)⟩, fun e => ?_⟩
  exact Variety.Rep.hom_ext fun n => (Mod.exact_toQuot S.f.mod n.1).2 ((e _).1 n.2)

theorem shortExact_rep (S : ShortComplex (X.Rep Λ)) : S.ShortExact ↔ Function.Injective S.f.hom ∧ Exact S.f.hom S.g.hom ∧ Surjective S.g.hom := by
  rw [← mono_rep, ← epi_rep, ← exact_rep]
  exact ⟨fun h => ⟨h.mono_f, h.exact, h.epi_g⟩, fun ⟨_, e, _⟩ => ⟨e⟩⟩

instance : (Rep.forget X Λ).PreservesHomology := Functor.preservesHomology_of_map_exact _ fun S e => (Mod.shortComplex_exact_iff _).2 ((exact_rep S).1 e)

variable (Λ) in
abbrev partF (a : X.G) : X.Rep Λ ⥤ ModuleCat.{0} Λ := parts X Λ ⋙ GrMod.eval _ _ a

variable (Λ) in
abbrev twistF (g : X.G) : X.Rep Λ ⥤ X.Rep Λ where
  obj E := E.twist g
  map u := twistMap u g

instance (g : X.G) : (twistF Λ g).Additive where
instance (g : X.G) : (twistF Λ g).Linear k where
instance (g : X.G) : (twistF Λ g).PreservesHomology := Functor.preservesHomology_of_map_exact _ fun S e => (exact_rep _).2 ((exact_rep S).1 e)

variable (Λ) in
abbrev repPushforwardFunctor (f : Map X Y) [f.Linear] : X.Rep Λ ⥤ Y.Rep Λ where
  obj E := E.push f
  map u := pushMap u f
  map_id _ := mod_injective (f.pushFunctor.map_id _)
  map_comp _ _ := mod_injective (f.pushFunctor.map_comp ..)

instance (f : Map X Y) [f.Linear] : (repPushforwardFunctor Λ f).Additive := ⟨mod_injective f.pushFunctor.map_add⟩
instance (f : Map X Y) [f.Linear] : (repPushforwardFunctor Λ f).Linear k := ⟨fun u c => mod_injective (f.pushFunctor.map_smul c u.mod)⟩
instance (f : Map X Y) [f.Linear] : (repPushforwardFunctor Λ f).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S e => (exact_rep _).2 (f.pushMap_exact ((exact_rep S).1 e))

end GaussianCohomology.Cut
