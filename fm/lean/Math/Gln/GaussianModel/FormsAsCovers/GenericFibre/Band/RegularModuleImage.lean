import Gln.GaussianModel.FormsAsCovers.GenericFibre.Band.OrdinaryCohomology
import Gln.GaussianModel.FormsAsCovers.GenericFibre.Band.UltrapowerLimit
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.Main

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Bands
open CategoryTheory Limits Filter Topology RamanujanBound RamanujanBound.Axes Rational Functor
open NullSerreQuotient (Q)
open GrMod (mapCoefficientsFunctor)
open scoped NNReal


variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {C : Type*} [Category C] [Abelian C] {Up : Set G} {V : Ordinary 𝒜}

def Keeps (Up : Set G) (V : Ordinary 𝒜) : Prop := ∀ x ∈ V, ∀ a ∈ Up, (∀ i, a + (x.left.X i).g ∈ Up) ∧ ∀ i, a + (x.right.X i).g ∈ Up

variable (𝒜) in
def IsUpper (Up : Set G) : Prop := ∀ a ∈ Up, ∀ g, ∀ x ∈ 𝒜 g, x ≠ 0 → g + a ∈ Up

theorem isIso_app_sum {X Y : Type*} [Category X] [Category Y] [Preadditive X] [Preadditive Y] [HasFiniteBiproducts X] {F H : X ⥤ Y} [F.Additive]
    [H.Additive] (α : F ⟶ H) {ι : Type} [Fintype ι] (f : ι → X) (h : ∀ i, IsIso (α.app (f i))) : IsIso (α.app (⨁ f)) := by
  refine ⟨∑ i, H.map (biproduct.π f i) ≫ CategoryTheory.inv (α.app _) ≫ F.map (biproduct.ι f i), ?_, ?_⟩
  · simp only [Preadditive.comp_sum, ← α.naturality_assoc, IsIso.hom_inv_id_assoc, ← F.map_comp, ← F.map_sum, biproduct.total, F.map_id]
  · simp only [Preadditive.sum_comp, Category.assoc, α.naturality, IsIso.inv_hom_id_assoc, ← H.map_comp, ← H.map_sum, biproduct.total, H.map_id]

omit [BigLength R] in
theorem saturated_product (h : Keeps Up V) {K : GradedComplex 𝒜 R} (k : ∀ a ∈ Up, 𝔸.Saturated K a) : ∀ a ∈ Up, 𝔸.Saturated ((product _ V).obj K) a := by
  induction V generalizing K with
  | nil => exact k
  | cons x V ih =>
    refine ih (fun y m => h y (.tail _ m)) fun a m => ?_
    have := Abelian.hasFiniteBiproducts (C := GradedComplex 𝒜 R)
    let := HasDerivedCategory.standard (GrMod 𝒜 (ModuleCat.{0} R))
    have sum {A : Mat_ (Deg 𝒜)} (h : ∀ i, a + (A.X i).g ∈ Up) : 𝔸.Saturated ((onComplex K).obj A) a :=
      Saturated.of_iso (fun j => isIso_app_sum _ _ fun i => (saturated_twist.2 (k _ (h i))).of_iso (onComplexIso K (A.X i)).symm j) (matSum (onComplex K) A).symm
    exact (saturated_three (Serre.isTri_cone ((onComplex K).map x.hom))).2.2 (sum (h x (.head _) a m).1) (sum (h x (.head _) a m).2)

def QuasiAt {K L : GradedComplex 𝒜 R} (f : K ⟶ L) (a : G) : Prop := ∀ j, IsIso ((HomologicalComplex.homologyFunctor _ _ j ⋙ GrMod.eval 𝒜 _ a ⋙ toQuot R).map f)

theorem quasiAt_product (h : Keeps Up V) {K L : GradedComplex 𝒜 R} {f : K ⟶ L} (k : ∀ a ∈ Up, QuasiAt f a) : ∀ a ∈ Up, QuasiAt ((product _ V).map f) a := by
  let := HasDerivedCategory.standard (Serre.Quot (BigLength.null R))
  let Ψ (a : G) := (GrMod.eval 𝒜 _ a ⋙ toQuot R).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
  have iff {K L : GradedComplex 𝒜 R} {f : K ⟶ L} {a} : QuasiAt f a ↔ IsIso ((HomotopyCategory.quotient _ _ ⋙ Ψ a).map f) :=
    .symm <| (DerivedCategory.isIso_Q_map_iff_quasiIso _ (((GrMod.eval 𝒜 _ a ⋙ toQuot R).mapHomologicalComplex _).map f)).trans <| (quasiIso_iff _).trans <|
      forall_congr' fun j => (quasiIsoAt_iff_isIso_homologyMap ..).trans (NatIso.isIso_map_iff (Serre.homologyIso (GrMod.eval 𝒜 _ a ⋙ toQuot R) j) f)
  induction V generalizing K L with
  | nil => exact k
  | cons x V ih =>
    refine ih (fun y m => h y (.tail _ m)) fun a m => iff.2 ?_
    let α : onComplex K ⟶ onComplex L := ⟨fun A => (((onModules 𝒜 R).obj A).mapHomologicalComplex _).map f,
      fun _ _ y => ((((onModules 𝒜 R).map y).mapHomologicalComplex _).naturality f).symm⟩
    have sum {A : Mat_ (Deg 𝒜)} (h : ∀ i, a + (A.X i).g ∈ Up) : IsIso ((whiskerRight α (HomotopyCategory.quotient _ _ ⋙ Ψ a)).app A) :=
      (NatTrans.isIso_app_iff_of_iso _ A.isoBiproductEmbedding).2 <| isIso_app_sum _ _ fun i => (NatIso.isIso_map_iff (isoWhiskerRight
        (NatIso.mapHomologicalComplex (F := (onModules 𝒜 R).obj ((Mat_.embedding _).obj (A.X i))) ((onModulesIso 𝒜 R).app (A.X i)) _)
        (HomotopyCategory.quotient _ _ ⋙ Ψ a)) f).2 (iff.1 (k _ (h i)))
    exact Pretriangulated.isIso₃_of_isIso₁₂ ((Ψ a).mapTriangle.map ((HomotopyCategory.quotient _ _).mapTriangle.map
      (CochainComplex.mappingCone.triangleMap _ _ _ _ (α.naturality x.hom))))
      ((Ψ a).map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished _))
      ((Ψ a).map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished _)) (sum (h x (.head _) a m).1) (sum (h x (.head _) a m).2)

variable (𝔸) in
def NullGood (M : GrMod 𝒜 (ModuleCat.{0} R)) (a : G) : Prop :=
  ∀ j, IsIso ((toQuot R).map ((𝔸.toH R a j).app ((HomologicalComplex.single _ (.up ℤ) 0).obj M)))

theorem quasiAt_toCech {K : GradedComplex 𝒜 R} {a} (h : ∀ j, IsIso ((toQuot R).map ((𝔸.toH R a j).app K))) : QuasiAt ((𝔸.toCech R).app K) a := fun j => by
  have := 𝔸.isIso_HC (𝔸.isoMod_toCech K) a j
  have e := (toQuot R).congr_map ((𝔸.toH R a j).naturality ((𝔸.toCech R).app K))
  rw [map_comp, map_comp] at e
  exact (NatIso.isIso_map_iff (isoWhiskerRight (Serre.homologyIso (GrMod.eval 𝒜 (ModuleCat.{0} R) a) j) (toQuot R)) _).1
    (@IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ inferInstance (IsIso.comp_isIso' (h j) inferInstance) e)

theorem exists_toRows (h : Keeps Up V) (j : ℤ) : ∃ φ : plain _ V j ⋙ extend 𝒜 (toQuot R) ⟶ 𝔸.of R ⋙ (V.operation 𝔸 R).rows j,
    ∀ N, (∀ a ∈ Up, NullGood 𝔸 N a) → ∀ a ∈ Up, IsIso ((φ.app N).app a) := by
  have e : product (ModuleCat.{0} R) V = (V.operation 𝔸 R).F := V.rec rfl fun _ _ => congrArg (_ ⋙ ·)
  have s (K : GradedComplex 𝒜 R) := saturated_product h fun a _ => 𝔸.saturated_cech K a
  have q (K : GradedComplex 𝒜 R) := quasiAt_product (f := (𝔸.toCech R).app K) h
  unfold plain; rw [e] at s q ⊢
  generalize V.operation 𝔸 R = T at s q
  let i := Localization.fac (W := weak 𝔸 R) (T.F ⋙ Rational.sections 𝔸 R j) (fun _ _ f h => isIso_sections j _ (T.weak f h)) (𝔸.Q R)
  refine ⟨whiskerLeft (HomologicalComplex.single _ (.up ℤ) 0) (whiskerLeft T.F (whiskerRight (𝔸.toCech R)
    (HomologicalComplex.homologyFunctor _ _ j ⋙ mapCoefficientsFunctor 𝒜 (toQuot R))) ≫ i.inv), fun N g a m => ?_⟩
  refine IsIso.comp_isIso' ?_ ((GrMod.eval 𝒜 _ a).mapIso (i.app _)).isIso_inv
  let K := (HomologicalComplex.single _ (.up ℤ) 0).obj N
  have w := isIso_sections j _ (T.weak ((𝔸.toCech R).app K) (inferInstanceAs (IsIso ((𝔸.Q R).map _))))
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ ((GrMod.isIso_iff _).1 w a)
    (IsIso.comp_isIso' (q K (fun b m => quasiAt_toCech (g b m)) a m j) (quasiAt_toCech (fun j => @Functor.map_isIso _ _ _ _ _ _ _ _ (s K a m j)) j))
    ((whiskerRight (𝔸.toCech R) (HomologicalComplex.homologyFunctor _ _ j ⋙ GrMod.eval 𝒜 _ a ⋙ toQuot R)).naturality (T.F.map ((𝔸.toCech R).app K))).symm

theorem IsUpper.act (h : IsUpper 𝒜 Up) (M : GrMod 𝒜 C) {a b} (m : a ∈ Up) (n : b ∉ Up) (x : B) : M.act a b x = 0 := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous x => exact (eq_or_ne x.1 0).elim (by simp +contextual) fun z => M.act_of_ne x.2 fun e => n (e ▸ h a m _ _ x.2 z)
  | add _ _ p q => simp [p, q]

open Classical in
theorem IsUpper.exists_trunc (h : IsUpper 𝒜 Up) (M : GrMod 𝒜 C) :
    ∃ (N : GrMod 𝒜 C) (i : N ⟶ M), (∀ a ∈ Up, IsIso (i.app a)) ∧ ∀ a ∉ Up, IsZero (N.obj a) := by
  let p (a) : M.obj a ⟶ M.obj a := if a ∈ Up then 0 else 𝟙 _
  have z {a} (n : a ∉ Up) : kernel.ι (p a) = 0 := by simpa using (kernel.ι (p a) ≫= ite_eq_right n).symm.trans (kernel.condition (p a))
  have w (a b x) : (kernel.ι (p a) ≫ M.act a b x) ≫ p b = 0 := by
    by_cases n : b ∈ Up; · exact (_ ≫= ite_eq_left n).trans comp_zero
    by_cases m : a ∈ Up; exacts [by simp [h.act M m n], by simp [z m]]
  exact ⟨{ obj a := kernel (p a), act a b := .mk' (fun x => kernel.lift _ _ (w a b x)) fun _ _ => by ext; simp
           act_of_ne m n := by ext; simp [M.act_of_ne m n]
           act_one _ := by ext; simp
           act_mul c y m n := by ext; simp [M.act_mul c y m n] }, ⟨fun a => kernel.ι (p a), by simp⟩,
    fun a m => kernel.ι_of_zero (f := p a) (ite_eq_left m), fun a n => .of_mono_eq_zero _ (z n)⟩

variable (U : C ⥤ Spaces R) [U.Additive] (N : GrMod 𝒜 C) (F : 𝔸.Mod R)

variable (Up) in
structure Realises where
  M : GrMod 𝒜 (ModuleCat.{0} R)
  e : (extend 𝒜 (U ⋙ (isFinite R).ι)).obj N ≅ (extend 𝒜 (toQuot R)).obj M
  i : (𝔸.of R).obj M ≅ F.obj
  good : ∀ a ∈ Up, NullGood 𝔸 M a

variable {U N F}

def Realises.Acts (h : Realises Up U N F) (ν : U ⟶ U) (f : F ⟶ F) : Prop := ∃ m : h.M ⟶ h.M,
  (extendNat (whiskerRight ν (isFinite R).ι)).app N ≫ h.e.hom = h.e.hom ≫ (extend 𝒜 (toQuot R)).map m ∧ (𝔸.of R).map m ≫ h.i.hom = h.i.hom ≫ f.hom

variable [PreservesFiniteLimits U] [PreservesFiniteColimits U]

theorem Realises.exists_term (h : Realises Up U N F) (k : Keeps Up V) (j : ℤ) : ∃ φ : ((plain C V j).obj N).map U ⟶ (V.spaces 𝔸 R j).obj F,
    (∀ a ∈ Up, IsIso (φ.app a)) ∧ ∀ ν f, h.Acts ν f → ∀ a, ν.app _ ≫ φ.app a = φ.app a ≫ ((V.spaces 𝔸 R j).map f).app a := by
  have := comp_preservesFiniteLimits U (isFinite R).ι; have := comp_preservesFiniteColimits U (isFinite R).ι
  obtain ⟨φ, iso⟩ := exists_toRows (𝔸 := 𝔸) (R := R) k j
  let e := (plainIso (U ⋙ (isFinite R).ι) V j N).symm ≪≫ (plain _ V j).mapIso h.e ≪≫ plainIso (toQuot R) V j h.M
  let ψ := e.hom ≫ φ.app h.M ≫ ((V.operation 𝔸 R).rows j).map h.i.hom
  refine ⟨⟨fun a => ObjectProperty.homMk (ψ.app a), fun a b x => ObjectProperty.hom_ext _ (ψ.comm a b x)⟩, fun a m => (ObjectProperty.isIso_hom_iff _).1 ?_,
    fun ν f ⟨m, p, q⟩ a => ObjectProperty.hom_ext _ ?_⟩
  · have := iso _ h.good a m
    exact (inferInstance : IsIso (e.hom.app a ≫ (φ.app h.M).app a ≫ (((V.operation 𝔸 R).rows j).map h.i.hom).app a))
  suffices (extendNat (whiskerRight ν (isFinite R).ι)).app _ ≫ ψ = ψ ≫ ((V.operation 𝔸 R).rows j).map f.hom from GrMod.congr_app this a
  have n : (extend 𝒜 (toQuot R)).map ((plain _ V j).map m) ≫ φ.app h.M = φ.app h.M ≫ ((V.operation 𝔸 R).rows j).map ((𝔸.of R).map m) := φ.naturality m
  refine (cancel_epi (plainIso (U ⋙ (isFinite R).ι) V j N).hom).1 (((reassoc_of% plainIso_nat (N := N) V j (whiskerRight ν (isFinite R).ι)) ψ).symm.trans ?_)
  change (plain _ V j).map _ ≫ _ = _
  have c {Z} (z : _ ⟶ Z) := (Category.assoc ..).symm.trans ((plainIso_map (T := toQuot R) V j m =≫ z).trans (Category.assoc ..))
  simp only [ψ, e, Iso.trans_hom, Iso.symm_hom, mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← map_comp_assoc, p, map_comp_assoc, c, ← Category.assoc _ (φ.app _), n, Category.assoc, ← map_comp, q, map_comp]

variable [SemiLength C] {τ : Stability (𝔸.Mod R)} (E : Explicit τ)

variable (Up N) in
structure Ordinarily where
  B : GrMod 𝒜 (Family C E.w)
  ι (i : ℕ) : B.map (BddFamily.eval _ _ i ⋙ ofScaled C (E.w i)) ⟶ (plain C (E.V i) E.j).obj N
  iso (i) : ∀ a ∈ Up, IsIso ((ι i).app a)

abbrev bundle {w : ℕ → ℝ≥0} (M : ℕ → GrMod 𝒜 C) (h : ∀ a, isBdd (hyperfilter ℕ) (fun i => Scaled (w i) C) fun i => (M i).obj a) : GrMod 𝒜 (Family C w) where
  obj a := ⟨_, h a⟩
  act a b := .mk' (fun x => BddFamily.homMk fun i => (M i).act a b x) fun _ _ => BddFamily.hom_ext fun i => ((M i).act a b).map_add ..
  act_of_ne m n := BddFamily.hom_ext fun i => (M i).act_of_ne m n
  act_one a := BddFamily.hom_ext fun i => (M i).act_one a
  act_mul c y m n := BddFamily.hom_ext fun i => (M i).act_mul c y m n

theorem Realises.exists_family [Scales U 1] (h : Realises Up U N F) (up : IsUpper 𝒜 Up) (k : ∀ i, Keeps Up (E.V i)) :
    ∃ (o : Ordinarily Up N E) (φ : o.B.map (terms U _ E.w) ⟶ E.family.obj F), (∀ a ∈ Up, IsIso (φ.app a)) ∧
      ∀ ν f, h.Acts ν f → o.B.mapNat (seqNat fun _ => ν) ≫ φ = φ ≫ E.family.map f := by
  choose φ iso comm using fun i => h.exists_term (k i) E.j
  choose M ι one zero using fun i => up.exists_trunc ((plain C (E.V i) E.j).obj N)
  let ψ (i) := (mapCoefficientsFunctor 𝒜 U).map (ι i) ≫ φ i
  have both {a} (m : a ∈ Up) (i) : IsIso ((ψ i).app a) := IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ U _ (one i a m)) (iso i a m)
  have le (i a) : len ((M i).obj a) ≤ len ((((E.V i).spaces 𝔸 R E.j).obj F).obj a) := by
    by_cases m : a ∈ Up
    · exact ((one_mul _).symm.trans ((len_obj U ((M i).obj a)).symm.trans (len_congr (@asIso _ _ _ _ ((ψ i).app a) (both m i))))).le
    · exact (len_of_isZero (zero i a m)).trans_le (len_nonneg _)
  refine ⟨⟨bundle M fun a => ((E.family.obj F).obj a).2.imp fun _ b => b.mono fun i => (mul_le_mul_of_nonneg_left (le i a) (E.w i).2).trans, ι, one⟩,
    ⟨fun a => BddFamily.homMk fun i => (ψ i).app a, fun a b x => BddFamily.hom_ext fun i => (ψ i).comm a b x⟩, fun a m => ?_,
    fun ν f c => GrMod.hom_ext fun a => BddFamily.hom_ext fun i => ?_⟩
  · have := both m
    exact ⟨BddFamily.homMk fun i => CategoryTheory.inv ((ψ i).app a), BddFamily.hom_ext fun i => IsIso.hom_inv_id ((ψ i).app a),
      BddFamily.hom_ext fun i => IsIso.inv_hom_id ((ψ i).app a)⟩
  exact (ν.naturality_assoc ((ι i).app a) _).symm.trans ((_ ≫= comm i ν f c a).trans (Category.assoc ..).symm)

end FormsAsCovers.GenericFibreTheory.Bands
