import Gln.GaussianModel.Cohomology.Complexes.CechComplex
import Gln.GaussianModel.Cohomology.Complexes.NullModules
import Gln.GaussianModel.Cohomology.Classes.ModuleProduct

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Function RamanujanBound RamanujanBound.Variety HomologicalComplex TensorProduct
open Cx (Q of)

variable {k : Type} [Field k] {X : Variety k} {R : Type} [Ring R] [Algebra k R] {r : ℕ} {M N L : X.Rep R} {a b : X.G}
  {V W : Type} [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W]

theorem part_comp (u : M ⟶ N) (v : N ⟶ L) (x) : (u ≫ v).part a x = v.part a (u.part a x) := rfl

variable (R V) in
def gen (a : X.G) : V →ₗ[R] (X.freeOn R V (-a)).Part a where
  toFun v := ⟨(1 : X.A) ⊗ₜ v, Mod.tmul_mem_times (M := X.O) (by simpa using X.one_mem) v⟩
  map_add' _ _ := Variety.Rep.Part.ext (tmul_add ..)
  map_smul' _ _ := rfl

@[simp] theorem fromFree_gen (f : V →ₗ[R] M.Part a) (v : V) : (M.fromFree f).part a (gen R V a v) = f v := Variety.Rep.Part.ext (one_smul X.A _)

theorem free_ext {u v : X.freeOn R V (-a) ⟶ M} (h : ∀ x, u.part a (gen R V a x) = v.part a (gen R V a x)) : u = v :=
  Variety.Rep.mod_injective <| Mod.hom_injective <| AlgebraTensorModule.curry_injective <| LinearMap.ext_ring <| LinearMap.ext fun x => congr($(h x).1)

def toHom (x : M.Part a) : X.freeOn R R (-a) ⟶ M := M.fromFree (.toSpanSingleton R _ x)

@[simp] theorem toHom_gen (x : M.Part a) (c : R) : (toHom x).part a (gen R R a c) = c • x := fromFree_gen ..

theorem toHom_comp (x : M.Part a) (u : M ⟶ N) : toHom x ≫ u = toHom (u.part a x) := free_ext fun c => by rw [part_comp, toHom_gen, toHom_gen, map_smul]

abbrev freeMap (f : V →ₗ[R] W) (a : X.G) : X.freeOn R V (-a) ⟶ X.freeOn R W (-a) := Variety.Rep.twistMap (Mod.timesMap (𝟙 X.O) f) _

theorem freeMap_gen (f : V →ₗ[R] W) (v : V) : (freeMap f a).part a (gen R V a v) = gen R W a (f v) := rfl

instance projective_freeOn [Module.Projective R V] : CategoryTheory.Projective (X.freeOn R V a) := by
  obtain ⟨a, rfl⟩ := neg_surjective a
  refine ⟨fun {M N} u v i => ?_⟩
  obtain ⟨f, e⟩ := Module.projective_lifting_property (v.part a) (u.part a ∘ₗ gen R V a) (Variety.Rep.part_surjective ((epi_rep v).1 i) a)
  exact ⟨M.fromFree f, free_ext fun x => by rw [part_comp, fromFree_gen]; exact congr($e x)⟩

variable [X.Projective] [Norm R] [Neumann R]

theorem nullIso_part (u : M ⟶ N) : NullIso (u.part a) ↔ moduleLength R ((kernel u).Part a) = 0 ∧ moduleLength R ((cokernel u).Part a) = 0 :=
  have := comp_preservesFiniteLimits (parts X R) (GrMod.eval _ _ a)
  have := comp_preservesFiniteColimits (parts X R) (GrMod.eval _ _ a)
  (nullIso_iff ((partF R a).map u)).trans <| and_congr ((BigLength.null R).prop_iff_of_iso (PreservesKernel.iso (partF R a) u).symm)
    ((BigLength.null R).prop_iff_of_iso (PreservesCokernel.iso (partF R a) u).symm)

theorem isoModSerre_of_parts {u : M ⟶ N} (h : ∀ a, NullIso (u.part a)) : (negligible X R).isoModSerre u :=
  ⟨negligible_of_null fun a => ((nullIso_part u).1 (h a)).1, negligible_of_null fun a => ((nullIso_part u).1 (h a)).2⟩

theorem null_tensor (B : Type) [AddCommGroup B] [Module k B] (h : moduleLength R V = 0) : moduleLength R (V ⊗[k] B) = 0 := by
  let f (b : B) : V →ₗ[R] V ⊗[k] B := ⟨⟨(· ⊗ₜ b), fun _ _ => add_tmul ..⟩, fun _ _ => rfl⟩
  rw [← nonpos_iff_eq_zero, ← moduleLength_top]
  refine (moduleLength_mono (B := ⨆ b, (f b).range) fun x _ => ?_).trans ((moduleLength_iSup_le _).trans ((ENNReal.tsum_le_tsum fun b => moduleLength_range_le (f b)).trans (by simp [h])))
  exact x.inductionOn (fun v b => Submodule.mem_iSup_of_mem b ⟨v, rfl⟩) fun _ _ => add_mem

theorem NullIso.tensor (B : Type) [AddCommGroup B] [Module k B] {f : V →ₗ[R] W} (h : NullIso f) : NullIso (AlgebraTensorModule.map f (.id : B →ₗ[k] B)) := by
  constructor <;> rw [← nonpos_iff_eq_zero]
  · exact (moduleLength_mono fun x z => (Module.Flat.rTensor_exact B (f := f.ker.subtype.restrictScalars k) (g := f.restrictScalars k) f.exact_subtype_ker_map x).1 z).trans
      ((moduleLength_range_le (AlgebraTensorModule.map f.ker.subtype (.id : B →ₗ[k] B))).trans (null_tensor B h.1).le)
  · exact (RamanujanBound.Pairing.moduleLength_quotient_le_of_ker (AlgebraTensorModule.map f.range.mkQ (.id : B →ₗ[k] B)) fun x z =>
      (Module.Flat.rTensor_exact B (f := f.restrictScalars k) (g := f.range.mkQ.restrictScalars k) f.exact_map_mkQ_range x).1 z).trans (null_tensor B h.2).le

theorem NullIso.isIso {f : V →ₗ[R] W} (h : NullIso f) (a : X.G) : IsIso ((of X R).map (freeMap f a)) :=
  (Derived.isIso_of_iff _).2 <| isoModSerre_of_parts fun b => by
    let e := X.O.timesPart R V (b + -a) ≪≫ₗ ((X.O.times R V).twistPart (-a) b).symm
    let e' := X.O.timesPart R W (b + -a) ≪≫ₗ ((X.O.times R W).twistPart (-a) b).symm
    convert ((NullIso.of_bijective e'.bijective).comp (h.tensor (k := k) (X.deg (b + -a)))).comp (.of_bijective e.symm.bijective) using 1
    exact (e.eq_comp_toLinearMap_symm ..).2 (AlgebraTensorModule.ext fun _ _ => rfl)

namespace Gen
variable {E F : Cx X R} {K K' : CochainComplex (X.Rep R) ℤ} (S : Polar X r)

def ev (γ : (of X R).obj M ⟶ E) (a : X.G) : M.Part a →+ ((of X R).obj (X.freeOn R R (-a)) ⟶ E) := .mk' (fun x => (of X R).map (toHom x) ≫ γ) fun x y => by
  rw [← Preadditive.add_comp, ← Functor.map_add]; congr 2
  exact free_ext fun c => (toHom_gen ..).trans ((smul_add ..).trans congr($(toHom_gen x c) + $(toHom_gen y c)).symm)

theorem ev_apply (γ : (of X R).obj M ⟶ E) (x) : ev γ a x = (of X R).map (toHom x) ≫ γ := rfl

theorem ev_map (u : M ⟶ N) (γ : (of X R).obj N ⟶ E) (x) : ev ((of X R).map u ≫ γ) a x = ev γ a (u.part a x) := by
  rw [ev_apply, ← Functor.map_comp_assoc, toHom_comp]; rfl

theorem ev_comp (γ : (of X R).obj M ⟶ E) (f : E ⟶ F) (x) : ev (γ ≫ f) a x = ev γ a x ≫ f := by simp [ev_apply]

theorem ev_gen (γ : (of X R).obj (X.freeOn R R (-a)) ⟶ E) : ev γ a (gen R R a 1) = γ := by
  rw [ev_apply, show toHom (gen R R a 1) = 𝟙 _ from free_ext fun c => by rw [toHom_gen, ← map_smul, smul_eq_mul, mul_one]; rfl]; simp

theorem ev_ev (γ : (of X R).obj M ⟶ E) (x) (c : R) : ev (ev γ a x) a (gen R R a c) = ev γ a (c • x) := (ev_map ..).trans (by rw [toHom_gen])

def cycle (K : CochainComplex (X.Rep R) ℤ) : (single _ _ 0).obj (K.cycles 0) ⟶ K := mkHomFromSingle (K.iCycles 0) (by simp)

def cyc (K : CochainComplex (X.Rep R) ℤ) : (of X R).obj (K.cycles 0) ⟶ (Q X R).obj K := (Q X R).map (cycle K)

theorem map_cyc (u : M ⟶ K.cycles 0) : (of X R).map u ≫ cyc K = (Q X R).map ((single _ _ 0).map u ≫ cycle K) := ((Q X R).map_comp ..).symm

theorem eq_cyc (f : (single _ _ 0).obj M ⟶ K) : (of X R).map ((singleObjCyclesSelfIso _ 0 M).inv ≫ cyclesMap f 0) ≫ cyc K = (Q X R).map f :=
  (map_cyc _).trans ((Q X R).congr_map (from_single_hom_ext (by simp [cycle, single_map_f_self])))

theorem cyc_map (f : K ⟶ K') : cyc K ≫ (Q X R).map f = (of X R).map (cyclesMap f 0) ≫ cyc K' :=
  ((Q X R).map_comp ..).symm.trans (.trans ((Q X R).congr_map (from_single_hom_ext (by simp [cycle, single_map_f_self]))) (map_cyc _).symm)

theorem toCycles_cyc (K : CochainComplex (X.Rep R) ℤ) : (of X R).map (K.toCycles (-1) 0) ≫ cyc K = 0 := by
  refine (map_cyc _).trans (((Derived.HomotopyToDerived _).congr_map (Serre.quotient_eq_zero.2 ⟨fun i j h => if e : i = 0 then
    (singleObjXIsoOfEq _ 0 _ i e).hom ≫ (K.XIsoOfEq (by simp at h; omega)).hom else 0, from_single_hom_ext ?_⟩)).trans (Functor.map_zero ..))
  rw [Homotopy.nullHomotopicMap'_f (k₂ := -1) (k₀ := 1) (by simp) (by simp)]
  simp [cycle, single_map_f_self, singleObjXSelf]

omit [X.Projective] [Norm R] [Neumann R] in
theorem exact_π (K : CochainComplex (X.Rep R) ℤ) (a) : Exact ((K.toCycles (-1) 0).part a) ((K.homologyπ 0).part a) :=
  Variety.Rep.part_exact ((exact_rep (.mk _ _ (K.toCycles_comp_homologyπ (-1) 0))).1 (ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel _ _ (by simp)))) a

omit [X.Projective] [Norm R] [Neumann R] in
theorem surjective_π (K : CochainComplex (X.Rep R) ℤ) (a) : Surjective ((K.homologyπ 0).part a) := Variety.Rep.part_surjective ((epi_rep _).1 inferInstance) a

theorem nullIso_homology (s : K ⟶ K') (i : IsIso ((Q X R).map s)) (h : S.Sat K a) (h' : S.Sat K' a) : NullIso ((homologyMap s 0).part a) :=
  (nullIso_iff ((partF R a).map (homologyMap s 0))).2 <| ((BigLength.null R).isoModSerre.arrow_mk_iso_iff
    (Arrow.isoOfNatIso (Functor.isoWhiskerRight (Serre.homologyIso (parts X R) 0) (GrMod.eval _ _ a)) (.mk s))).1 (isoModSerre_HP _ h h' ((S.isIso_Q s).2 i) 0)

theorem exists_cycle (γ : (of X R).obj (X.freeOn R R (-a)) ⟶ (Q X R).obj K) :
    ∃ (L : _) (s : K ⟶ L) (x : _), IsIso ((Q X R).map s) ∧ S.Sat L a ∧ γ ≫ (Q X R).map s = ev (cyc L) a x := by
  obtain ⟨Y, u, s, _, e⟩ := Derived.exists_left_fraction (K := (single _ _ 0).obj _) γ
  obtain ⟨L, t, _, h⟩ := S.exists_sat Y
  refine ⟨L, s ≫ t, _, by rw [Functor.map_comp]; infer_instance, h a, .trans ?_ (((eq_cyc (u ≫ t)).symm.trans (ev_gen _).symm).trans (ev_map ..))⟩
  rw [Functor.map_comp, Functor.map_comp, ← e]; exact (Category.assoc ..).symm

theorem ev_of_null {x} (h : IsNull R ((K.homologyπ 0).part a x)) : ev (cyc K) a x = 0 := by
  let V := LinearMap.eqLocus (LinearMap.toSpanSingleton R _ x ∘ₗ .fst ..) ((K.toCycles (-1) 0).part a ∘ₗ .snd R R _)
  have key (V : Type) [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] (f : V →ₗ[R] R) (g : V →ₗ[R] (K.X (-1)).Part a)
      (e : ∀ v, f v • x = (K.toCycles (-1) 0).part a (g v)) (d : ∀ c : R, c • (K.homologyπ 0).part a x = 0 → c ∈ f.range) : ev (cyc K) a x = 0 := by
    obtain ⟨A, n⟩ := exists_nullIso f (nonpos_iff_eq_zero.1 (h.le.trans' (moduleLength_le_of_surjective _ (Submodule.factor_surjective (p' := f.range) d))))
    have := n.isIso (k := k) a
    rw [← cancel_epi ((of X R).map (freeMap (f ∘ₗ A.subtype) a)), ev_apply, ← Functor.map_comp_assoc,
      show _ ≫ toHom x = (K.X (-1)).fromFree (g ∘ₗ A.subtype) ≫ K.toCycles (-1) 0 from free_ext fun v => by
        rw [part_comp, part_comp, freeMap_gen, toHom_gen, fromFree_gen]; exact e v, Functor.map_comp_assoc, toCycles_cyc, comp_zero, comp_zero]
  exact key V (.fst .. ∘ₗ V.subtype) (.snd .. ∘ₗ V.subtype) (·.2) fun c z => have ⟨y, e⟩ := (exact_π K a (c • x)).1 ((map_smul ..).trans z); ⟨⟨(c, y), e.symm⟩, rfl⟩

theorem null_of_ev {x} (h : S.Sat K a) (z : ev (cyc K) a x = 0) : IsNull R ((K.homologyπ 0).part a x) := by
  obtain ⟨Y, s, _, ⟨o⟩⟩ := Derived.exists_homotopy ((map_cyc (toHom x)).symm.trans z)
  obtain ⟨L, t, _, h'⟩ := S.exists_sat Y
  refine .of_map ?_ (nullIso_homology S (s ≫ t) (by rw [Functor.map_comp]; infer_instance) h (h' a)).1
  have e : toHom x = (singleObjCyclesSelfIso (.up ℤ) 0 _).inv ≫ cyclesMap ((single _ _ 0).map (toHom x) ≫ cycle K) 0 := by
    rw [← cancel_mono (K.iCycles 0)]; simp [cycle, single_map_f_self]
  have : toHom x ≫ K.homologyπ 0 ≫ homologyMap (s ≫ t) 0 = 0 := by
    rw [e, Category.assoc, ← homologyπ_naturality_assoc, ← homologyMap_comp, ← Category.assoc _ s, homologyMap_comp _ t, o.homologyMap_eq]; simp
  replace this := congr(($this).part a (gen R R a 1))
  rw [part_comp, part_comp, toHom_gen, one_smul] at this
  exact this ▸ isNull_zero

def Mostly (p : R → Prop) : Prop := ∃ J : Ideal R, moduleLength R (R ⧸ J) = 0 ∧ ∀ c ∈ J, p c

theorem Mostly.mono {p q : R → Prop} (h : Mostly p) (l : ∀ c, p c → q c) : Mostly q := h.imp fun _ h => ⟨h.1, fun c m => l c (h.2 c m)⟩

theorem _root_.GaussianCohomology.Cut.IsNull.mostly {x : V} (h : IsNull R x) : Mostly fun c : R => c • x = 0 := ⟨_, h, fun _ => id⟩

theorem Mostly.isNull {x : V} : (Mostly fun c : R => IsNull R (c • x)) → IsNull R x := fun ⟨J, z, h⟩ =>
  .of_map (f := (Submodule.map (LinearMap.toSpanSingleton R V x) J).mkQ)
    (nonpos_iff_eq_zero.1 <| z.le.trans' <| moduleLength_le_of_surjective _ <| Submodule.factor_surjective fun c m => by
      exact (Submodule.Quotient.mk_eq_zero (Submodule.map (LinearMap.toSpanSingleton R V x) J)).2 ⟨c, m, rfl⟩)
    (by rw [Submodule.ker_mkQ, null_sub]; rintro _ ⟨c, m, rfl⟩; exact h c m)

theorem eq_zero {γ : (of X R).obj (X.freeOn R R (-a)) ⟶ E} (h : Mostly fun c => ev γ a (gen R R a c) = 0) : γ = 0 := by
  obtain ⟨K, rfl⟩ := Derived.exists_Q E
  obtain ⟨L, s, x, _, l, e⟩ := exists_cycle (polar X) γ
  rw [← cancel_mono ((Q X R).map s), e, zero_comp]
  refine ev_of_null (Mostly.isNull (h.mono fun c z => ?_))
  rw [← map_smul]; exact null_of_ev _ l (by rw [← ev_ev, ← e, ev_comp, z, zero_comp])

theorem dense (h : S.Sat K a) (γ : (of X R).obj (X.freeOn R R (-a)) ⟶ (Q X R).obj K) : Mostly fun c => ∃ x, ev (cyc K) a x = ev γ a (gen R R a c) := by
  obtain ⟨L, s, y, i, l, e⟩ := exists_cycle S γ
  refine ((nullIso_homology S s i h l).isNull ((L.homologyπ 0).part a y)).mostly.mono fun c z => ?_
  obtain ⟨x, z⟩ := (Submodule.Quotient.mk_eq_zero ((homologyMap s 0).part a).range).1 z
  obtain ⟨x, rfl⟩ := surjective_π K a x
  refine ⟨x, ?_⟩
  rw [← cancel_mono ((Q X R).map s), ← ev_comp, ← ev_comp, e, ev_ev, cyc_map, ev_map, ← sub_eq_zero, ← map_sub]
  apply ev_of_null
  rw [map_sub, ← part_comp, ← homologyπ_naturality, part_comp, z, map_smul]
  exact (sub_self (c • (L.homologyπ 0).part a y)).symm ▸ isNull_zero

instance : Small.{0} ((of X R).obj (X.freeOn R R (-a)) ⟶ E) := by
  obtain ⟨K, h, ⟨e⟩⟩ := exists_model E
  refine (small_congr e.homToEquiv).2 (small_of_injective (f := fun γ c x => ev (cyc K) a x = ev γ a (gen R R a c)) fun γ δ w => sub_eq_zero.1 ?_)
  refine eq_zero ((dense _ ((polar X).sat_of_good (h a)) γ).mono fun c ⟨x, z⟩ => ?_)
  rw [ev_apply, Preadditive.comp_sub, sub_eq_zero]; exact z.symm.trans ((congrFun (congrFun w c) x).mp z)

def Sec (E : Cx X R) (a : X.G) : Type := Shrink ((of X R).obj (X.freeOn R R (-a)) ⟶ E)

instance : AddCommGroup (Sec E a) := inferInstanceAs (AddCommGroup (Shrink _))

def Sec.mk : ((of X R).obj (X.freeOn R R (-a)) ⟶ E) ≃+ Sec E a := Shrink.addEquiv.symm

def sec (γ : (of X R).obj M ⟶ E) (a : X.G) : M.Part a →+ Sec E a := Sec.mk.toAddMonoidHom.comp (ev γ a)

def act : (X.freeOn R R (-a)).Part b →+ Sec E a →+ Sec E b := AddMonoidHom.flip <| .mk' (fun s => sec (Sec.mk.symm s) b) fun _ _ => by ext; simp [sec, ev_apply]

theorem act_sec (γ : (of X R).obj M ⟶ E) (x y) : act y (sec γ a x) = sec γ b ((toHom x).part b y) :=
  congrArg Sec.mk ((congrArg (ev · b y) (Sec.mk.symm_apply_apply _)).trans (ev_map ..))

theorem exists_sec (s : Sec E a) : ∃ (M : _) (γ : (of X R).obj M ⟶ E) (x : _), sec γ a x = s :=
  ⟨_, Sec.mk.symm s, gen R R a 1, (congrArg Sec.mk (ev_gen _)).trans (by simp)⟩

instance : SMul R (Sec E a) := ⟨fun c => act (gen R R a c)⟩

theorem smul_sec (c : R) (γ : (of X R).obj M ⟶ E) (x) : c • sec γ a x = sec γ a (c • x) := (act_sec ..).trans (by rw [toHom_gen])

instance : Module R (Sec E a) := .ofMinimalAxioms (fun _ => map_add (act _))
  (fun _ _ s => by obtain ⟨_, _, _, rfl⟩ := exists_sec s; simp [smul_sec, add_smul])
  (fun _ _ s => by obtain ⟨_, _, _, rfl⟩ := exists_sec s; simp [smul_sec, mul_smul]) fun s => by obtain ⟨_, _, _, rfl⟩ := exists_sec s; simp [smul_sec]

theorem form_sec (t : X.A) (γ : (of X R).obj M ⟶ E) (x) :
    act ((toGr (X.freeOn R R (-a))).act a b t (gen R R a 1)) (sec γ a x) = sec γ b ((toGr M).act a b t x) :=
  (act_sec ..).trans (congrArg _ (congr($(((parts X R).map (toHom x)).comm a b t) (gen R R a 1)).trans
    (congrArg ((toGr M).act a b t) ((toHom_gen x 1).trans (one_smul ..)))))

def form (E : Cx X R) (a b : X.G) (t : X.A) : Sec E a →ₗ[R] Sec E b where
  __ := act ((toGr (X.freeOn R R (-a))).act a b t (gen R R a 1))
  map_smul' c s := by
    obtain ⟨_, _, _, rfl⟩ := exists_sec s
    change act _ _ = c • act _ _
    rw [smul_sec, form_sec, form_sec, smul_sec, map_smul]

theorem form_apply (t : X.A) (γ : (of X R).obj M ⟶ E) (x) : form E a b t (sec γ a x) = sec γ b ((toGr M).act a b t x) := form_sec ..

theorem sec_ext {T : ModuleCat.{0} R} {f g : .of R (Sec E a) ⟶ T} (h : ∀ (M : _) (γ : (of X R).obj M ⟶ E) (x), f (sec γ a x) = g (sec γ a x)) : f = g := by
  ext s; obtain ⟨_, _, _, rfl⟩ := exists_sec s; apply h

def module (E : Cx X R) : GrMod X.deg (ModuleCat.{0} R) where
  obj a := .of R (Sec E a)
  act a b := .mk' (fun t => ModuleCat.ofHom (form E a b t)) fun s t => sec_ext fun M γ x => by
    change form E a b _ _ = form E a b _ _ + form E a b _ _
    rw [form_apply, form_apply, form_apply, ← map_add, map_add ((toGr M).act a b)]; rfl
  act_of_ne h n := sec_ext fun M γ x => (form_apply ..).trans (by rw [(toGr M).act_of_ne h n]; exact map_zero _)
  act_one a := sec_ext fun M γ x => (form_apply ..).trans (by rw [(toGr M).act_one]; rfl)
  act_mul {_ a b t} c y h e := sec_ext fun M γ x => by
    change form E a c _ _ = form E b c _ (form E a b _ _)
    rw [form_apply, form_apply, form_apply, (toGr M).act_mul c y h e]; rfl

def post (f : E ⟶ F) (a : X.G) : Sec E a →+ Sec F a := .mk' (fun s => .mk (Sec.mk.symm s ≫ f)) (by simp)

theorem post_sec (f : E ⟶ F) (γ : (of X R).obj M ⟶ E) (x) : post f a (sec γ a x) = sec (γ ≫ f) a x := by simp [post, sec, ev_comp]

variable (X R)

def functor : Cx X R ⥤ GrMod X.deg (ModuleCat.{0} R) where
  obj := module
  map {E F} f := ⟨fun a => ModuleCat.ofHom (⟨post f a, fun c s => by obtain ⟨_, _, _, rfl⟩ := exists_sec s; simp [smul_sec, post_sec]⟩ : Sec E a →ₗ[R] Sec F a),
    fun a b t => sec_ext fun M γ x => by
      change post f b (form E a b t _) = form F a b t (post f a _)
      rw [form_apply, post_sec, post_sec, form_apply]⟩
  map_id _ := GrMod.hom_ext fun a => sec_ext fun M γ x => (post_sec ..).trans (by rw [Category.comp_id]; rfl)
  map_comp f g := GrMod.hom_ext fun a => sec_ext fun M γ x => show post _ a _ = post g a (post f a _) by simp [post_sec]

structure Sections where
  Γ : Cx X R ⥤ X.Rep R
  additive : Γ.Additive
  η : 𝟭 _ ⟶ of X R ⋙ Γ
  bij (a : X.G) (E : Cx X R) : Bijective fun γ : (of X R).obj (X.freeOn R R (-a)) ⟶ E => (Γ.map γ).part a ((η.app (X.freeOn R R (-a))).part a (gen R R a 1))

instance : Nonempty (Sections X R) := by
  have h (E : Cx X R) : (parts X R).essImage ((functor X R).obj E) := IsLin.essImage <| isLin_iff.2 fun c a (s : Sec E a) => by
    obtain ⟨M, γ, x, rfl⟩ := exists_sec s
    exact (form_apply ..).trans ((congrArg _ (isLin_iff.1 (isLin_toGr M) c a x)).trans (smul_sec ..).symm)
  obtain ⟨Γ, ⟨e⟩⟩ : ∃ Γ, Nonempty (Γ ⋙ parts X R ≅ functor X R) := ⟨_, ⟨Functor.essImage.liftFunctorCompIso _ _ h⟩⟩
  have : (functor X R).Additive := ⟨fun {_ _ f g} => GrMod.hom_ext fun a => sec_ext fun M γ x => show post _ a _ = post f a _ + post g a _ by simp [post]⟩
  have := Functor.additive_of_iso e.symm
  let τ : 𝟭 _ ⋙ parts X R ⟶ of X R ⋙ functor X R := ⟨fun M =>
    ⟨fun a => ModuleCat.ofHom (⟨sec (𝟙 ((of X R).obj M)) a, fun c x => (smul_sec ..).symm⟩ : M.Part a →ₗ[R] Sec _ a),
      fun a b t => ModuleCat.hom_ext <| LinearMap.ext fun x => (form_apply ..).symm⟩,
    fun M N u => GrMod.hom_ext fun a => ModuleCat.hom_ext <| LinearMap.ext fun (x : M.Part a) =>
      show sec (𝟙 ((of X R).obj N)) a (u.part a x) = post ((of X R).map u) a (sec (𝟙 _) a x) by rw [post_sec]; simp [sec, ← ev_map]⟩
  obtain ⟨η, w⟩ := ((Functor.whiskeringRight _ _ _).obj (parts X R)).map_surjective (X := 𝟭 _) (Y := of X R ⋙ Γ) (τ ≫ Functor.whiskerLeft _ e.inv)
  refine ⟨⟨Γ, Functor.additive_of_comp_faithful Γ (parts X R), η, fun a E => ?_⟩⟩
  refine (congrArg Bijective (funext fun γ => ?_)).mpr (((ConcreteCategory.isIso_iff_bijective ((e.inv.app E).app a)).1 inferInstance).comp (Sec.mk (E := E) (a := a)).bijective)
  have : (parts X R).map (η.app _) ≫ (parts X R).map (Γ.map γ) = τ.app _ ≫ (functor X R).map γ ≫ e.inv.app E :=
    (congr_app w _ =≫ _).trans ((Category.assoc ..).trans (_ ≫= (e.inv.naturality γ).symm))
  refine congr(GrMod.Hom.app $this a (gen R R a 1)).trans (congrArg ((e.inv.app E).app a) ((post_sec γ (𝟙 _) _).trans ?_))
  rw [Category.id_comp]; exact congrArg Sec.mk (ev_gen γ)

@[irreducible] def sections : Sections X R := Classical.arbitrary _

end Gen
end GaussianCohomology.Cut
