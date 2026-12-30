import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct

namespace ArtinAllFieldsProofs.ChainsTensorComparison
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh Function Filter Topology
open _root_.ArtinAllFields.Ch (IsDifferentialGraded Sys)
variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R]
  (X : Side p K) (S : Set (Pl K)) (A : Set (Pos K))

variable (M M' : Type) [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

abbrev TensorTrivialRep (V : Rep.{0} R (GA K N)) : Rep.{0} R (GA K N) := V ⊗ Rep.trivial R (GA K N) M

def io (V : Rep.{0} R (GA K N)) (m : M) : V ⟶ TensorTrivialRep M V :=
  Rep.ofHom ⟨(TensorProduct.mk R V M).flip m, fun _ => LinearMap.ext fun _ => rfl⟩

variable {M M'}

def wr (V : Rep.{0} R (GA K N)) (g : M →ₗ[R] M') : TensorTrivialRep M V ⟶ TensorTrivialRep M' V :=
  V ◁ (Rep.ofHom ⟨g, fun _ => LinearMap.ext fun _ => rfl⟩ : Rep.trivial R (GA K N) M ⟶ Rep.trivial R (GA K N) M')

theorem tmulRightHom_add (V : Rep.{0} R (GA K N)) (m m' : M) : io M V (m + m') = io M V m + io M V m' := by
  ext v; exact TensorProduct.tmul_add v m m'

theorem tmulRightHom_smul (V : Rep.{0} R (GA K N)) (r : R) (m : M) : io M V (r • m) = r • io M V m := by
  ext v; exact TensorProduct.tmul_smul r v m

theorem io_comp_wr (V : Rep.{0} R (GA K N)) (g : M →ₗ[R] M') (m : M) : io M V m ≫ wr V g = io M' V (g m) := by
  ext v; rfl

theorem io_comp_whiskerRight {V V' : Rep.{0} R (GA K N)} (f : V ⟶ V') (m : M) :
    io M V m ≫ (f ▷ Rep.trivial R (GA K N) M) = f ≫ io M V' m := by
  ext v; rfl

abbrev C : Rep.{0} R (GA K N) ⥤ ArtinAllFields.OperatorCalculus.Cx R := chains X S (idRel N R S) A

variable (M) in
def th (V : Rep.{0} R (GA K N)) (i : ℤ) :
    ((C X S A).obj V).X i ⊗[R] M →ₗ[R] ((C X S A).obj (TensorTrivialRep M V)).X i :=
  TensorProduct.lift (LinearMap.mk₂ R (fun x m => (((C X S A).map (io M V m)).f i).hom x)
    (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _)
    (fun x m m' => by rw [tmulRightHom_add, Functor.map_add]; rfl)
    (fun r x m => by rw [tmulRightHom_smul, Functor.map_smul]; rfl))

theorem th_tmul (V : Rep.{0} R (GA K N)) (i : ℤ) (x : ((C X S A).obj V).X i) (m : M) :
    th X S A M V i (x ⊗ₜ m) = (((C X S A).map (io M V m)).f i).hom x := rfl

theorem comp_apply {U V W : Rep.{0} R (GA K N)} (f : U ⟶ V) (g : V ⟶ W) (i : ℤ) (x : ((C X S A).obj U).X i) :
    (((C X S A).map (f ≫ g)).f i).hom x = (((C X S A).map g).f i).hom ((((C X S A).map f).f i).hom x) := by
  rw [Functor.map_comp]; rfl

theorem chainsTensorComparison_naturality (V : Rep.{0} R (GA K N)) (g : M →ₗ[R] M') (i : ℤ) (z : ((C X S A).obj V).X i ⊗[R] M) :
    (((C X S A).map (wr V g)).f i).hom (th X S A M V i z) = th X S A M' V i (g.lTensor _ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x m => rw [th_tmul, LinearMap.lTensor_tmul, th_tmul, ← comp_apply, io_comp_wr]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem isAt_tensorTrivialRep {V : Rep.{0} R (GA K N)} (h : IsAt S V) : IsAt S (TensorTrivialRep M V) := by
  refine ⟨fun t => ?_, fun g => LinearMap.ext fun t => ?_⟩
  · induction t using TensorProduct.induction_on with
    | zero => exact Eventually.of_forall fun g => map_zero _
    | tmul v m => exact (h.1 v).mono fun g e => (congrArg (fun w => w ⊗ₜ[R] m) e :)
    | add a b ha hb => exact (ha.and hb).mono fun g e => (map_add _ _ _).trans (congrArg₂ (· + ·) e.1 e.2)
  · induction t using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul v m => exact congrArg (fun w => w v ⊗ₜ[R] m) (h.2 g)
    | add a b ha hb => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ _ _).symm)

theorem th_surjective {V : Rep.{0} R (GA K N)} (h : IsAt S V) (i : ℤ) : Surjective (th X S A M V i) := by
  intro y
  obtain ⟨E, hE⟩ := ExactFreeChains.exists_lattices p (TensorTrivialRep M V) (ExactFreeChains.off_id (S := S))
  obtain ⟨E₀, hE₀⟩ := ExactFreeChains.exists_lattices p V (ExactFreeChains.off_id (S := S))
  obtain ⟨e, he⟩ := ExactFreeChains.exists_id (isAt_tensorTrivialRep S h (M := M))
  obtain ⟨e₀, he₀⟩ := ExactFreeChains.exists_id h
  have v (V : Rep.{0} R (GA K N)) : IsDifferentialGraded R (sysOf X S (idRel N R S) V A).Ch := X.valid_sys.isDifferentialGraded₂
  let P : Submodule R (sysOf X S (idRel N R S) (TensorTrivialRep M V) A).Ch :=
    (LinearMap.range ((v (TensorTrivialRep M V)).val i ∘ₗ th X S A M V i)).comap ((v (TensorTrivialRep M V)).part (-i))
  suffices top : ∀ z, z ∈ P by
    obtain ⟨x, hx⟩ := top ((v (TensorTrivialRep M V)).val i y)
    exact ⟨x, (v (TensorTrivialRep M V)).val_injective (hx.trans ((v (TensorTrivialRep M V)).part_self ((v (TensorTrivialRep M V)).val_mem y)))⟩
  intro z
  induction z using Sys.Ch.ind with
  | add a b ha hb => exact add_mem ha hb
  | of s f mf =>
    let G := ((sysOf X S (idRel N R S) (TensorTrivialRep M V) A).isCo_of.lin s).lm
    suffices key : ∀ c, G (E c) ∈ P by
      obtain ⟨c, hc⟩ := E.surjective ⟨f, mf⟩
      have := key c
      rw [hc] at this
      exact this
    intro c
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact (congrArg (· ∈ P) (map_zero G)).mpr P.zero_mem
    | add a b ha hb => rw [map_add]; exact (congrArg (· ∈ P) (map_add G _ _)).mpr (add_mem ha hb)
    | single l u =>
      obtain ⟨t, rfl⟩ := e.surjective u
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, Finsupp.single_zero, map_zero]; exact (congrArg (· ∈ P) (map_zero G)).mpr P.zero_mem
      | add a b ha hb => rw [map_add, Finsupp.single_add, map_add]; exact (congrArg (· ∈ P) (map_add G _ _)).mpr (add_mem ha hb)
      | tmul w m =>
        let g := E₀ (Finsupp.single l (e₀ w))
        have eq : (E (Finsupp.single l (e (w ⊗ₜ m)))).1 = (io M V m).hom ∘ g.1 := by
          funext a
          rw [Function.comp_apply, hE, hE₀, Finsupp.single_apply, Finsupp.single_apply]
          split_ifs with hl
          · rw [he, he₀]; rfl
          · exact (map_zero (io M V m).hom).symm
        have hm := isMap_sysOf X S (idRel N R S) (io M V m) (le_refl A)
        have k := hm.map_of (s := s) g.2
        rw [List.map_id, ← eq] at k
        refine (congrArg (· ∈ P) (show G (E (Finsupp.single l (e (w ⊗ₜ m)))) = _ from k.symm)).mpr ?_
        refine ⟨(⟨_, (v V).part_mem (-i) ((sysOf X S (idRel N R S) V A).of s g.1)⟩ : ((C X S A).obj V).X i) ⊗ₜ m, ?_⟩
        refine (ExactFreeChains.val_chMap X (io M V m) i _).trans ?_
        refine ((isHom_sysOf X S (idRel N R S) (io M V m) (le_refl A)).deg.map_part (v V) (v (TensorTrivialRep M V)) _ _).trans ?_
        rw [add_zero]

theorem th_injective_free (I : Type) (V : Rep.{0} R (GA K N)) (i : ℤ) : Injective (th X S A (I →₀ R) V i) := by
  intro z z' e
  refine (TensorProduct.finsuppScalarRight R R _ I).injective (Finsupp.ext fun j => ?_)
  let π : TensorTrivialRep (I →₀ R) V ⟶ V := Rep.ofHom ⟨(TensorProduct.rid R V).toLinearMap ∘ₗ (Finsupp.lapply j : (I →₀ R) →ₗ[R] R).lTensor V,
    fun g => TensorProduct.ext' fun v φ => ((V.ρ g).map_smul (φ j) v).symm⟩
  have hπ (φ : I →₀ R) : io (I →₀ R) V φ ≫ π = φ j • 𝟙 V := by ext v; rfl
  have key (z : ((C X S A).obj V).X i ⊗[R] (I →₀ R)) : TensorProduct.finsuppScalarRight R R _ I z j =
      (((C X S A).map π).f i).hom (th X S A (I →₀ R) V i z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
    | tmul x φ =>
      rw [th_tmul, ← comp_apply, hπ, Functor.map_smul, CategoryTheory.Functor.map_id, TensorProduct.finsuppScalarRight_apply_tmul_apply]
      rfl
  rw [key, key, e]

theorem th_bijective [IsSt p R] {V : Rep.{0} R (GA K N)} (h : IsAt S V) (i : ℤ) : Bijective (th X S A M V i) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, th_surjective X S A h i⟩
  let q : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  have hq : Surjective q := Finsupp.linearCombination_id_surjective R M
  obtain ⟨z₀, rfl⟩ := LinearMap.lTensor_surjective (((C X S A).obj V).X i) hq z
  have ex : Exact (wr V (LinearMap.ker q).subtype).hom (wr V q).hom :=
    lTensor_exact V (LinearMap.exact_subtype_ker_map q) hq
  have ex' := (ExactFreeChains.isEx_id (R := R) (S := S) (A := A) X).exact (wr V (LinearMap.ker q).subtype) (wr V q)
    (isAt_tensorTrivialRep S h) (isAt_tensorTrivialRep S h) (isAt_tensorTrivialRep S h) ex i
  obtain ⟨y, hy⟩ := (ex' (th X S A _ V i z₀)).1 ((chainsTensorComparison_naturality X S A V q i z₀).trans hz)
  obtain ⟨w, rfl⟩ := th_surjective X S A h i y
  have : (LinearMap.ker q).subtype.lTensor _ w = z₀ :=
    th_injective_free X S A M V i ((chainsTensorComparison_naturality X S A V _ i w).symm.trans hy)
  rw [← this, ← LinearMap.lTensor_comp_apply, LinearMap.comp_ker_subtype, LinearMap.lTensor_zero]
  rfl

abbrev TM (M : ModuleCat.{0} R) : ArtinAllFields.OperatorCalculus.Cx R ⥤ ArtinAllFields.OperatorCalculus.Cx R := (tensorRight M).mapHomologicalComplex _

def thHom (M : ModuleCat.{0} R) (V : Rep.{0} R (GA K N)) :
    (TM M).obj ((C X S A).obj V) ⟶ (C X S A).obj (TensorTrivialRep M V) where
  f i := ModuleCat.ofHom (th X S A M V i)
  comm' i j _ := ModuleCat.hom_ext (TensorProduct.ext' fun x m =>
    congrArg (fun f => f.hom x) (((C X S A).map (io M V m)).comm i j))

def thIso [IsSt p R] (M : ModuleCat.{0} R) {V : Rep.{0} R (GA K N)} (h : IsAt S V) :
    (TM M).obj ((C X S A).obj V) ≅ (C X S A).obj (TensorTrivialRep M V) :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (LinearEquiv.ofBijective _ (th_bijective X S A (M := M) h i)).toModuleIso)
    fun i j _ => (thHom X S A M V).comm i j

theorem thIso_hom [IsSt p R] (M : ModuleCat.{0} R) {V : Rep.{0} R (GA K N)} (h : IsAt S V) :
    (thIso X S A M h).hom = thHom X S A M V := by ext i; rfl

theorem thHom_nat (M : ModuleCat.{0} R) {V V' : Rep.{0} R (GA K N)} (f : V ⟶ V') :
    thHom X S A M V ≫ (C X S A).map (f ▷ Rep.trivial R (GA K N) M) = (TM M).map ((C X S A).map f) ≫ thHom X S A M V' := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (TensorProduct.ext' fun x m => ?_)
  exact (comp_apply X S A _ _ i x).symm.trans (.trans (congrArg (fun g => (((C X S A).map g).f i).hom x) (io_comp_whiskerRight f m)) (comp_apply X S A _ _ i x))

theorem thHom_carries (M : ModuleCat.{0} R) (V : Rep.{0} R (GA K N)) (Z : Oper N R X S) :
    thHom X S A M V ≫ (Z.nat (idRel N R S) A).app (TensorTrivialRep M V) = (TM M).map ((Z.nat (idRel N R S) A).app V) ≫ thHom X S A M V := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (TensorProduct.ext' fun x m => ?_)
  exact congrArg (fun f => (f.f i).hom x) ((Z.nat (idRel N R S) A).naturality (io M V m))

theorem inv_square {𝒟 : Type*} [Category 𝒟] {a b a' b' : 𝒟} (i : a ≅ b) (i' : a' ≅ b') {f : a ⟶ a'} {g : b ⟶ b'}
    (e : i.hom ≫ g = f ≫ i'.hom) : g ≫ i'.symm.hom = i.symm.hom ≫ f := by
  rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, ← e, Iso.inv_hom_id_assoc]

end ArtinAllFieldsProofs.ChainsTensorComparison
